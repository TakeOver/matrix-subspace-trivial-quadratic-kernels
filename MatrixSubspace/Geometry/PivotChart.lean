import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

   
                                         

                                                                                          
                                                                                         
                                         
  

open scoped BigOperators

namespace MatrixSubspace.Geometry.PivotChart

universe u

variable {R : Type u} [CommRing R]

                                                 
noncomputable def rowLinearForm {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    MvPolynomial (Fin m) R :=
  ∑ j : Fin m, MvPolynomial.C (M i j) * MvPolynomial.X j

                                                          
noncomputable def rowIdeal {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Ideal (MvPolynomial (Fin m) R) :=
  Ideal.span (Set.range (rowLinearForm M))

                                                                          
noncomputable def pivotInverse {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hp : IsUnit (M 0 0)) : R :=
  ↑hp.unit⁻¹

@[simp]
theorem pivot_mul_inverse {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hp : IsUnit (M 0 0)) :
    M 0 0 * pivotInverse M hp = 1 := by
  simpa only [pivotInverse] using hp.mul_val_inv

@[simp]
theorem inverse_mul_pivot {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hp : IsUnit (M 0 0)) :
    pivotInverse M hp * M 0 0 = 1 := by
  rw [mul_comm]
  exact pivot_mul_inverse M hp

                                                                                                  
theorem pivotInverse_eq_of_pivot_eq {n : ℕ}
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : M 0 0 = N 0 0) (hp : IsUnit (M 0 0)) (hq : IsUnit (N 0 0)) :
    pivotInverse M hp = pivotInverse N hq := by
  calc
    pivotInverse M hp = pivotInverse M hp * 1 := (mul_one _).symm
    _ = pivotInverse M hp * (N 0 0 * pivotInverse N hq) := by
      rw [pivot_mul_inverse N hq]
    _ = pivotInverse M hp * (M 0 0 * pivotInverse N hq) :=
      congrArg (fun a => pivotInverse M hp * (a * pivotInverse N hq)) h.symm
    _ = (pivotInverse M hp * M 0 0) * pivotInverse N hq := by rw [mul_assoc]
    _ = pivotInverse N hq := by rw [inverse_mul_pivot M hp, one_mul]

                                                                        
noncomputable def schurComplement {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    Matrix (Fin n) (Fin n) R := fun i j =>
  M i.succ j.succ - M i.succ 0 * pivotInverse M hp * M 0 j.succ

                                                                        
noncomputable def eliminatedMatrix {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j =>
  Fin.cases (M 0 j)
    (fun k => M k.succ j - M k.succ 0 * pivotInverse M hp * M 0 j) i

@[simp]
theorem eliminatedMatrix_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (j : Fin (n + 1)) :
    eliminatedMatrix M hp 0 j = M 0 j := by
  simp [eliminatedMatrix]

@[simp]
theorem eliminatedMatrix_succ_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (i : Fin n) :
    eliminatedMatrix M hp i.succ 0 = 0 := by
  simp only [eliminatedMatrix, Fin.cases_succ]
  have hinv : pivotInverse M hp * M 0 0 = 1 := inverse_mul_pivot M hp
  rw [mul_assoc, hinv, mul_one, sub_self]

@[simp]
theorem eliminatedMatrix_succ_succ {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (i j : Fin n) :
    eliminatedMatrix M hp i.succ j.succ = schurComplement M hp i j := by
  rfl

                                                                                  
theorem det_eq_det_eliminatedMatrix {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    M.det = (eliminatedMatrix M hp).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (c := Fin.cases 0 (fun i => M i.succ 0 * pivotInverse M hp)) (k := 0)
  · simp
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp only [eliminatedMatrix, Fin.cases_succ, Fin.cases_zero]
      ring

                                                            
theorem det_eq_pivot_mul_det_schurComplement {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    M.det = M 0 0 * (schurComplement M hp).det := by
  have hsub : (eliminatedMatrix M hp).submatrix Fin.succ Fin.succ =
      schurComplement M hp := by
    ext i j
    rfl
  rw [det_eq_det_eliminatedMatrix M hp, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hsub]

                                                                                    
theorem det_schurComplement_eq_zero_of_det_eq_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (hdet : M.det = 0) :
    (schurComplement M hp).det = 0 := by
  apply hp.mul_left_cancel
  rw [← det_eq_pivot_mul_det_schurComplement M hp, hdet, mul_zero]

                                                                                             
noncomputable def tailRename {n : ℕ} :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.rename Fin.succ

@[simp]
theorem tailRename_X {n : ℕ} (i : Fin n) :
    tailRename (R := R) (MvPolynomial.X i) = MvPolynomial.X i.succ := by
  simp [tailRename]

@[simp]
theorem tailRename_C {n : ℕ} (r : R) :
    tailRename (n := n) (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [tailRename]

                                                                                  
noncomputable def eliminatedRowIdeal {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span
    ({rowLinearForm M 0} ∪
      Set.range (fun i : Fin n =>
        tailRename (R := R) (rowLinearForm (schurComplement M hp) i)))

                                                                                        
theorem reduced_row_identity {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) (i : Fin n) :
    rowLinearForm M i.succ -
        MvPolynomial.C (M i.succ 0 * pivotInverse M hp) * rowLinearForm M 0 =
      tailRename (R := R) (rowLinearForm (schurComplement M hp) i) := by
  classical
  simp only [rowLinearForm, Fin.sum_univ_succ, tailRename, map_sum, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X, schurComplement]
  rw [mul_add, Finset.mul_sum]
  have hinv : pivotInverse M hp * M 0 0 = 1 := inverse_mul_pivot M hp
  have hzero :
      MvPolynomial.C (M i.succ 0) * MvPolynomial.X (0 : Fin (n + 1)) -
          (MvPolynomial.C (M i.succ 0) * MvPolynomial.C (pivotInverse M hp) *
            (MvPolynomial.C (M 0 0) * MvPolynomial.X (0 : Fin (n + 1)))) = 0 := by
    calc
      _ = MvPolynomial.C
            (M i.succ 0 - M i.succ 0 * pivotInverse M hp * M 0 0) *
              MvPolynomial.X (0 : Fin (n + 1)) := by
            simp only [MvPolynomial.C_sub, MvPolynomial.C_mul]
            ring
      _ = 0 := by simp only [mul_assoc, hinv, mul_one, sub_self, MvPolynomial.C_0, zero_mul]
  have hsum :
      (∑ j : Fin n, MvPolynomial.C (M i.succ j.succ) * MvPolynomial.X j.succ) -
          ∑ j : Fin n,
            MvPolynomial.C (M i.succ 0) * MvPolynomial.C (pivotInverse M hp) *
              (MvPolynomial.C (M 0 j.succ) * MvPolynomial.X j.succ) =
        ∑ j : Fin n,
          MvPolynomial.C
              (M i.succ j.succ - M i.succ 0 * pivotInverse M hp * M 0 j.succ) *
            MvPolynomial.X j.succ := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [MvPolynomial.C_sub, MvPolynomial.C_mul]
    ring
  calc
    _ = (MvPolynomial.C (M i.succ 0) * MvPolynomial.X (0 : Fin (n + 1)) -
          (MvPolynomial.C (M i.succ 0) * MvPolynomial.C (pivotInverse M hp) *
            (MvPolynomial.C (M 0 0) * MvPolynomial.X (0 : Fin (n + 1))))) +
        ((∑ j : Fin n, MvPolynomial.C (M i.succ j.succ) * MvPolynomial.X j.succ) -
          ∑ j : Fin n,
            MvPolynomial.C (M i.succ 0) * MvPolynomial.C (pivotInverse M hp) *
              (MvPolynomial.C (M 0 j.succ) * MvPolynomial.X j.succ)) := by ring
    _ = 0 +
        ((∑ j : Fin n, MvPolynomial.C (M i.succ j.succ) * MvPolynomial.X j.succ) -
          ∑ j : Fin n,
            MvPolynomial.C (M i.succ 0) * MvPolynomial.C (pivotInverse M hp) *
              (MvPolynomial.C (M 0 j.succ) * MvPolynomial.X j.succ)) := by
          exact congrArg (fun z => z +
            ((∑ j : Fin n, MvPolynomial.C (M i.succ j.succ) * MvPolynomial.X j.succ) -
              ∑ j : Fin n,
                MvPolynomial.C (M i.succ 0) * MvPolynomial.C (pivotInverse M hp) *
                  (MvPolynomial.C (M 0 j.succ) * MvPolynomial.X j.succ))) hzero
    _ = _ := by rw [zero_add, hsum]

                                                                
theorem rowIdeal_eq_eliminatedRowIdeal {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    rowIdeal M = eliminatedRowIdeal M hp := by
  apply le_antisymm
  · rw [rowIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · exact Ideal.subset_span (Set.mem_union_left _ (Set.mem_singleton _))
    · rw [show rowLinearForm M k.succ =
          (rowLinearForm M k.succ -
            MvPolynomial.C (M k.succ 0 * pivotInverse M hp) * rowLinearForm M 0) +
            MvPolynomial.C (M k.succ 0 * pivotInverse M hp) * rowLinearForm M 0 by ring]
      exact add_mem
        (by
          rw [reduced_row_identity M hp k]
          exact Ideal.subset_span (Set.mem_union_right _ (Set.mem_range_self k)))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_union_left _ (Set.mem_singleton _))))
  · rw [eliminatedRowIdeal, Ideal.span_le]
    intro p hpgen
    rcases hpgen with hpgen | hpgen
    · rw [Set.mem_singleton_iff.mp hpgen]
      exact Ideal.subset_span (Set.mem_range_self 0)
    · obtain ⟨i, rfl⟩ := hpgen
      change tailRename (R := R) (rowLinearForm (schurComplement M hp) i) ∈ rowIdeal M
      rw [← reduced_row_identity M hp i]
      exact sub_mem (Ideal.subset_span (Set.mem_range_self i.succ))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 0)))

                                                                    
noncomputable def pivotTail {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  ∑ j : Fin n, MvPolynomial.C (M 0 j.succ) * MvPolynomial.X j

                                                                 
theorem rowLinearForm_zero_eq {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    rowLinearForm M 0 =
      MvPolynomial.C (M 0 0) * MvPolynomial.X (0 : Fin (n + 1)) +
        tailRename (R := R) (pivotTail M) := by
  classical
  simp [rowLinearForm, pivotTail, tailRename, Fin.sum_univ_succ]

                                                                            
noncomputable def pivotSolution {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    MvPolynomial (Fin n) R :=
  -MvPolynomial.C (pivotInverse M hp) * pivotTail M

                                                                                
noncomputable def ambientToTail {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Fin.cases (pivotSolution M hp) MvPolynomial.X)

@[simp]
theorem ambientToTail_X_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    ambientToTail M hp (MvPolynomial.X (0 : Fin (n + 1))) = pivotSolution M hp := by
  simp [ambientToTail]

@[simp]
theorem ambientToTail_X_succ {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) (i : Fin n) :
    ambientToTail M hp (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [ambientToTail]

@[simp]
theorem ambientToTail_C {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) (r : R) :
    ambientToTail M hp (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [ambientToTail]

@[simp]
theorem ambientToTail_tailRename {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (p : MvPolynomial (Fin n) R) :
    ambientToTail M hp (tailRename (R := R) p) = p := by
  change ((ambientToTail M hp).comp (tailRename (R := R))) p = (AlgHom.id R _) p
  congr 1
  ext i
  simp

@[simp]
theorem ambientToTail_row_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    ambientToTail M hp (rowLinearForm M 0) = 0 := by
  rw [rowLinearForm_zero_eq]
  simp only [map_add, map_mul, ambientToTail_C, ambientToTail_X_zero,
    ambientToTail_tailRename, pivotSolution]
  rw [← mul_assoc, mul_neg, ← MvPolynomial.C_mul, pivot_mul_inverse]
  simp

@[simp]
theorem ambientToTail_row_succ {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) (i : Fin n) :
    ambientToTail M hp (rowLinearForm M i.succ) =
      rowLinearForm (schurComplement M hp) i := by
  have h := congrArg (ambientToTail M hp) (reduced_row_identity M hp i)
  simpa only [map_sub, map_mul, ambientToTail_C, ambientToTail_row_zero, mul_zero, sub_zero,
    ambientToTail_tailRename] using h

                                                               
abbrev RowQuotient {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :=
  MvPolynomial (Fin m) R ⧸ rowIdeal M

                                                                                
abbrev SchurQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :=
  RowQuotient (schurComplement M hp)

                                                                              
noncomputable def ambientToSchurQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] SchurQuotient M hp :=
  (Ideal.Quotient.mkₐ R (rowIdeal (schurComplement M hp))).comp (ambientToTail M hp)

theorem rowIdeal_le_ambientToSchurQuotient_ker {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    rowIdeal M ≤ RingHom.ker (ambientToSchurQuotient M hp).toRingHom := by
  rw [rowIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [RingHom.mem_ker, ambientToSchurQuotient]
  · change Ideal.Quotient.mk (rowIdeal (schurComplement M hp))
        (ambientToTail M hp (rowLinearForm M k.succ)) = 0
    rw [ambientToTail_row_succ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_range_self k)

                                                                                         
noncomputable def toSchurQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    RowQuotient M →ₐ[R] SchurQuotient M hp :=
  Ideal.Quotient.liftₐ (rowIdeal M) (ambientToSchurQuotient M hp)
    (fun _p hpI => rowIdeal_le_ambientToSchurQuotient_ker M hp hpI)

@[simp]
theorem toSchurQuotient_mk {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (p : MvPolynomial (Fin (n + 1)) R) :
    toSchurQuotient M hp (Ideal.Quotient.mk (rowIdeal M) p) =
      Ideal.Quotient.mk (rowIdeal (schurComplement M hp)) (ambientToTail M hp p) := by
  rfl

                                                        
noncomputable def tailToRowQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    MvPolynomial (Fin n) R →ₐ[R] RowQuotient M :=
  (Ideal.Quotient.mkₐ R (rowIdeal M)).comp (tailRename (R := R))

theorem renamed_schur_row_mem_rowIdeal {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) (i : Fin n) :
    tailRename (R := R) (rowLinearForm (schurComplement M hp) i) ∈ rowIdeal M := by
  rw [rowIdeal_eq_eliminatedRowIdeal M hp]
  exact Ideal.subset_span (Set.mem_union_right _ (Set.mem_range_self i))

theorem schurRowIdeal_le_tailToRowQuotient_ker {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    rowIdeal (schurComplement M hp) ≤ RingHom.ker (tailToRowQuotient M).toRingHom := by
  rw [rowIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change Ideal.Quotient.mk (rowIdeal M)
      (tailRename (R := R) (rowLinearForm (schurComplement M hp) i)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact renamed_schur_row_mem_rowIdeal M hp i

                                                                                          
noncomputable def fromSchurQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    SchurQuotient M hp →ₐ[R] RowQuotient M :=
  Ideal.Quotient.liftₐ (rowIdeal (schurComplement M hp)) (tailToRowQuotient M)
    (fun _p hpI => schurRowIdeal_le_tailToRowQuotient_ker M hp hpI)

@[simp]
theorem fromSchurQuotient_mk {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (p : MvPolynomial (Fin n) R) :
    fromSchurQuotient M hp
        (Ideal.Quotient.mk (rowIdeal (schurComplement M hp)) p) =
      Ideal.Quotient.mk (rowIdeal M) (tailRename (R := R) p) := by
  rfl

                                                                                    
theorem quotient_tailRename_pivotSolution_eq_X_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    Ideal.Quotient.mk (rowIdeal M) (tailRename (R := R) (pivotSolution M hp)) =
      Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.X (0 : Fin (n + 1))) := by
  let q : MvPolynomial (Fin (n + 1)) R →+* RowQuotient M :=
    Ideal.Quotient.mk (rowIdeal M)
  have hrow : q (rowLinearForm M 0) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_range_self 0)
  rw [rowLinearForm_zero_eq] at hrow
  simp only [map_add, map_mul] at hrow
  have hinv : pivotInverse M hp * M 0 0 = 1 := inverse_mul_pivot M hp
  have hpq : q (MvPolynomial.C (pivotInverse M hp)) * q (MvPolynomial.C (M 0 0)) = 1 := by
    rw [← map_mul, ← MvPolynomial.C_mul, hinv, MvPolynomial.C_1, map_one]
  have htail : q (tailRename (R := R) (pivotTail M)) =
      -(q (MvPolynomial.C (M 0 0)) *
        q (MvPolynomial.X (0 : Fin (n + 1)))) :=
    eq_neg_of_add_eq_zero_right hrow
  change q (tailRename (R := R) (pivotSolution M hp)) =
    q (MvPolynomial.X (0 : Fin (n + 1)))
  calc
    q (tailRename (R := R) (pivotSolution M hp)) =
        -q (MvPolynomial.C (pivotInverse M hp)) *
          q (tailRename (R := R) (pivotTail M)) := by
      simp only [pivotSolution, map_mul, map_neg, tailRename_C]
    _ = -q (MvPolynomial.C (pivotInverse M hp)) *
          -(q (MvPolynomial.C (M 0 0)) *
            q (MvPolynomial.X (0 : Fin (n + 1)))) := by rw [htail]
    _ = q (MvPolynomial.C (pivotInverse M hp)) *
          (q (MvPolynomial.C (M 0 0)) *
            q (MvPolynomial.X (0 : Fin (n + 1)))) := by ring
    _ = (q (MvPolynomial.C (pivotInverse M hp)) * q (MvPolynomial.C (M 0 0))) *
          q (MvPolynomial.X (0 : Fin (n + 1))) := by rw [mul_assoc]
    _ = q (MvPolynomial.X (0 : Fin (n + 1))) := by rw [hpq, one_mul]

theorem toSchurQuotient_comp_fromSchurQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    (toSchurQuotient M hp).comp (fromSchurQuotient M hp) =
      AlgHom.id R (SchurQuotient M hp) := by
  rw [← AlgHom.cancel_right
    (Ideal.Quotient.mkₐ_surjective R (rowIdeal (schurComplement M hp)))]
  ext i
  simp

theorem fromSchurQuotient_comp_toSchurQuotient {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    (fromSchurQuotient M hp).comp (toSchurQuotient M hp) =
      AlgHom.id R (RowQuotient M) := by
  rw [← AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R (rowIdeal M))]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using
      quotient_tailRename_pivotSolution_eq_X_zero M hp
  · simp

                                                                                   
noncomputable def quotientEquivSchurComplement {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    RowQuotient M ≃ₐ[R] SchurQuotient M hp :=
  AlgEquiv.ofAlgHom (toSchurQuotient M hp) (fromSchurQuotient M hp)
    (toSchurQuotient_comp_fromSchurQuotient M hp)
    (fromSchurQuotient_comp_toSchurQuotient M hp)

@[simp]
theorem quotientEquivSchurComplement_mk {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0))
    (p : MvPolynomial (Fin (n + 1)) R) :
    quotientEquivSchurComplement M hp (Ideal.Quotient.mk (rowIdeal M) p) =
      Ideal.Quotient.mk (rowIdeal (schurComplement M hp)) (ambientToTail M hp p) := by
  rfl

                                                                                  
theorem schurRowIdeal_zero_eq_bot
    (M : Matrix (Fin 1) (Fin 1) R) (hp : IsUnit (M 0 0)) :
    rowIdeal (schurComplement M hp) = ⊥ := by
  rw [rowIdeal]
  simp

                                                                                      
noncomputable def quotientEquivSchurComplement_zero
    (M : Matrix (Fin 1) (Fin 1) R) (hp : IsUnit (M 0 0)) :
    RowQuotient M ≃ₐ[R] R :=
  (quotientEquivSchurComplement M hp).trans
    ((Ideal.quotientEquivAlgOfEq R (schurRowIdeal_zero_eq_bot M hp)).trans
      ((AlgEquiv.quotientBot R (MvPolynomial (Fin 0) R)).trans
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0))))

                                                          

                                                                                               
theorem rowLinearForm_reindex {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (er ec : Fin m ≃ Fin m) (i : Fin m) :
    rowLinearForm (Matrix.reindex er ec M) i =
      MvPolynomial.rename ec (rowLinearForm M (er.symm i)) := by
  classical
  simp only [rowLinearForm, Matrix.reindex_apply, Matrix.submatrix_apply, map_sum, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X]
  exact (Fintype.sum_equiv ec
    (fun j => MvPolynomial.C (M (er.symm i) j) * MvPolynomial.X (ec j))
    (fun j => MvPolynomial.C (M (er.symm i) (ec.symm j)) * MvPolynomial.X j)
    (fun j => by simp)).symm

                                                                                              
theorem rowIdeal_reindex {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (er ec : Fin m ≃ Fin m) :
    rowIdeal (Matrix.reindex er ec M) =
      Ideal.map (MvPolynomial.rename ec) (rowIdeal M) := by
  rw [rowIdeal, rowIdeal, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨rowLinearForm M (er.symm i), Set.mem_range_self _, ?_⟩
    exact (rowLinearForm_reindex M er ec i).symm
  · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
    refine ⟨er i, ?_⟩
    simpa using rowLinearForm_reindex M er ec (er i)

                                                                               
theorem rowIdeal_reindex_rows {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (er : Fin m ≃ Fin m) :
    rowIdeal (Matrix.reindex er (Equiv.refl _) M) = rowIdeal M := by
  simpa using rowIdeal_reindex M er (Equiv.refl _)

                                                                             
theorem rowIdeal_reindex_columns {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (ec : Fin m ≃ Fin m) :
    rowIdeal (Matrix.reindex (Equiv.refl _) ec M) =
      Ideal.map (MvPolynomial.rename ec) (rowIdeal M) :=
  rowIdeal_reindex M (Equiv.refl _) ec

                                                                                            
noncomputable def reindexRowQuotientEquiv {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (er ec : Fin m ≃ Fin m) :
    RowQuotient M ≃ₐ[R] RowQuotient (Matrix.reindex er ec M) :=
  Ideal.quotientEquivAlg (rowIdeal M) (rowIdeal (Matrix.reindex er ec M))
    (MvPolynomial.renameEquiv R ec) (rowIdeal_reindex M er ec)

@[simp]
theorem reindexRowQuotientEquiv_mk {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (er ec : Fin m ≃ Fin m) (p : MvPolynomial (Fin m) R) :
    reindexRowQuotientEquiv M er ec (Ideal.Quotient.mk (rowIdeal M) p) =
      Ideal.Quotient.mk (rowIdeal (Matrix.reindex er ec M)) (MvPolynomial.rename ec p) := by
  rfl

                                                                                     
noncomputable def quotientEquivSchurComplementReindex {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (er ec : Fin (n + 1) ≃ Fin (n + 1))
    (hp : IsUnit ((Matrix.reindex er ec M) 0 0)) :
    RowQuotient M ≃ₐ[R] SchurQuotient (Matrix.reindex er ec M) hp :=
  (reindexRowQuotientEquiv M er ec).trans
    (quotientEquivSchurComplement (Matrix.reindex er ec M) hp)

                                                              
def movePivotToZero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r c : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.reindex (Equiv.swap r 0) (Equiv.swap c 0) M

omit [CommRing R] in
@[simp]
theorem movePivotToZero_zero_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r c : Fin (n + 1)) :
    movePivotToZero M r c 0 0 = M r c := by
  simp [movePivotToZero, Matrix.reindex_apply, Matrix.submatrix_apply]

                                                                     
theorem det_movePivotToZero_eq_zero_of_det_eq_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r c : Fin (n + 1))
    (hdet : M.det = 0) :
    (movePivotToZero M r c).det = 0 := by
  rw [movePivotToZero, Matrix.det_reindex, hdet, mul_zero]

                                                                                                 
theorem det_schurComplementAt_eq_zero_of_det_eq_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r c : Fin (n + 1))
    (hp : IsUnit (M r c)) (hdet : M.det = 0) :
    (schurComplement (movePivotToZero M r c) (by simpa using hp)).det = 0 :=
  det_schurComplement_eq_zero_of_det_eq_zero (movePivotToZero M r c) (by simpa using hp)
    (det_movePivotToZero_eq_zero_of_det_eq_zero M r c hdet)

                                                                           
noncomputable def quotientEquivSchurComplementAt {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r c : Fin (n + 1))
    (hp : IsUnit (M r c)) :
    RowQuotient M ≃ₐ[R]
      SchurQuotient (movePivotToZero M r c)
        (by simpa using hp) :=
  quotientEquivSchurComplementReindex M (Equiv.swap r 0) (Equiv.swap c 0)
    (by simpa [movePivotToZero] using hp)

                                                                             
theorem schurComplement_transpose {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hp : IsUnit (M 0 0)) :
    schurComplement M.transpose hp = (schurComplement M hp).transpose := by
  ext i j
  simp only [schurComplement, Matrix.transpose_apply]
  have hinv : pivotInverse M.transpose hp = pivotInverse M hp := rfl
  rw [hinv]
  ring

omit [CommRing R] in
                                                                            
theorem reindex_transpose_swap {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (er ec : Fin (n + 1) ≃ Fin (n + 1)) :
    Matrix.reindex ec er M.transpose = (Matrix.reindex er ec M).transpose := by
  ext i j
  rfl

                                                                                                
theorem schurComplement_reindex_transpose {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (er ec : Fin (n + 1) ≃ Fin (n + 1))
    (hp : IsUnit ((Matrix.reindex er ec M) 0 0)) :
    schurComplement (Matrix.reindex ec er M.transpose) (by simpa [reindex_transpose_swap] using hp) =
      (schurComplement (Matrix.reindex er ec M) hp).transpose := by
  have hinv :
      pivotInverse (Matrix.reindex ec er M.transpose)
          (by simpa [reindex_transpose_swap] using hp) =
        pivotInverse (Matrix.reindex er ec M) hp :=
    pivotInverse_eq_of_pivot_eq _ _ (by rfl) _ _
  ext i j
  simp only [schurComplement, Matrix.transpose_apply]
  rw [hinv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  ring

omit [CommRing R] in
                                                                                              
theorem movePivotToZero_transpose {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r c : Fin (n + 1)) :
    movePivotToZero M.transpose c r = (movePivotToZero M r c).transpose :=
  reindex_transpose_swap M (Equiv.swap r 0) (Equiv.swap c 0)

                                                                         
theorem schurComplementAt_transpose {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r c : Fin (n + 1))
    (hp : IsUnit (M r c)) :
    schurComplement (movePivotToZero M.transpose c r) (by simpa using hp) =
      (schurComplement (movePivotToZero M r c) (by simpa using hp)).transpose := by
  have hinv :
      pivotInverse (movePivotToZero M.transpose c r) (by simpa using hp) =
        pivotInverse (movePivotToZero M r c) (by simpa using hp) :=
    pivotInverse_eq_of_pivot_eq _ _ (by simp) _ _
  ext i j
  simp only [schurComplement, Matrix.transpose_apply]
  rw [hinv]
  simp only [movePivotToZero, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply]
  ring

end MatrixSubspace.Geometry.PivotChart
