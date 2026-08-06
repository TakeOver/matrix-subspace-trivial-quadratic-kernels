import MatrixSubspace.Geometry.RowQuotientTransposeDimension
import Mathlib.RingTheory.KrullDimension.Polynomial

set_option autoImplicit false

   
                                                             

                                                                                                 
                                                                                                
                                                                                             
            
  

namespace MatrixSubspace.Geometry.RectangularIncidenceExchange

open MatrixSubspace.Geometry.PivotChart
open MatrixSubspace.Geometry.RowQuotientTransposeDimension

universe u v

variable {B : Type u} [CommRing B]

                                                                  
noncomputable def rowLinearFormRect {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (i : Fin p) :
    MvPolynomial (Fin q) B :=
  ∑ j : Fin q, MvPolynomial.C (M i j) * MvPolynomial.X j

                                                               
noncomputable def rowIdealRect {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    Ideal (MvPolynomial (Fin q) B) :=
  Ideal.span (Set.range (rowLinearFormRect M))

                                                               
abbrev RectRowQuotient {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :=
  MvPolynomial (Fin q) B ⧸ rowIdealRect M

                                                                                                
def zeroBlockPad {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    Matrix (Fin (p + q)) (Fin (p + q)) B := fun r c =>
  Fin.addCases
    (fun i => Fin.addCases (fun _ => 0) (fun j => M i j) c)
    (fun _ => 0) r

@[simp]
theorem zeroBlockPad_castAdd_castAdd {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (i k : Fin p) : zeroBlockPad M (Fin.castAdd q i) (Fin.castAdd q k) = 0 := by
  simp [zeroBlockPad]

@[simp]
theorem zeroBlockPad_castAdd_natAdd {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (i : Fin p) (j : Fin q) : zeroBlockPad M (Fin.castAdd q i) (Fin.natAdd p j) = M i j := by
  simp [zeroBlockPad]

@[simp]
theorem zeroBlockPad_natAdd {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (j : Fin q) (c : Fin (p + q)) : zeroBlockPad M (Fin.natAdd p j) c = 0 := by
  simp [zeroBlockPad]

                                                                                              
noncomputable def padSplitEquiv (p q : ℕ) :
    MvPolynomial (Fin (p + q)) B ≃ₐ[B]
      MvPolynomial (Fin p) (MvPolynomial (Fin q) B) :=
  (MvPolynomial.renameEquiv B finSumFinEquiv.symm).trans
    (MvPolynomial.sumAlgEquiv B (Fin p) (Fin q))

                                                                                                
noncomputable def transposePadSplitEquiv (p q : ℕ) :
    MvPolynomial (Fin (p + q)) B ≃ₐ[B]
      MvPolynomial (Fin q) (MvPolynomial (Fin p) B) :=
  (MvPolynomial.renameEquiv B
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin p) (Fin q)))).trans
    (MvPolynomial.sumAlgEquiv B (Fin q) (Fin p))

@[simp]
theorem padSplitEquiv_row_castAdd {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (i : Fin p) :
    padSplitEquiv (B := B) p q
        (rowLinearForm (zeroBlockPad M) (Fin.castAdd q i)) =
      MvPolynomial.C (rowLinearFormRect M i) := by
  classical
  simp [rowLinearForm, rowLinearFormRect, Fin.sum_univ_add, padSplitEquiv]

@[simp]
theorem padSplitEquiv_row_natAdd {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (j : Fin q) :
    padSplitEquiv (B := B) p q
        (rowLinearForm (zeroBlockPad M) (Fin.natAdd p j)) = 0 := by
  classical
  simp [rowLinearForm]

@[simp]
theorem transposePadSplitEquiv_row_castAdd {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (i : Fin p) :
    transposePadSplitEquiv (B := B) p q
        (rowLinearForm (zeroBlockPad M).transpose (Fin.castAdd q i)) = 0 := by
  classical
  simp [rowLinearForm, Matrix.transpose_apply, Fin.sum_univ_add]

@[simp]
theorem transposePadSplitEquiv_row_natAdd {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (j : Fin q) :
    transposePadSplitEquiv (B := B) p q
        (rowLinearForm (zeroBlockPad M).transpose (Fin.natAdd p j)) =
      MvPolynomial.C (rowLinearFormRect M.transpose j) := by
  classical
  simp [rowLinearForm, rowLinearFormRect, Matrix.transpose_apply, Fin.sum_univ_add,
    transposePadSplitEquiv]

                                                                                      
                         
theorem map_rowIdeal_zeroBlockPad {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    (rowIdeal (zeroBlockPad M)).map (padSplitEquiv (B := B) p q) =
      Ideal.map MvPolynomial.C (rowIdealRect M) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, rowIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    change padSplitEquiv (B := B) p q (rowLinearForm (zeroBlockPad M) r) ∈
      Ideal.map MvPolynomial.C (rowIdealRect M)
    refine Fin.addCases ?_ ?_ r
    · intro i
      rw [padSplitEquiv_row_castAdd]
      exact Ideal.mem_map_of_mem MvPolynomial.C
        (Ideal.subset_span (Set.mem_range_self i))
    · intro j
      rw [padSplitEquiv_row_natAdd]
      exact Ideal.zero_mem _
  · rw [rowIdealRect, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, ⟨i, rfl⟩, rfl⟩
    rw [← padSplitEquiv_row_castAdd M i]
    exact Ideal.mem_map_of_mem (padSplitEquiv (B := B) p q)
      (Ideal.subset_span (Set.mem_range_self (Fin.castAdd q i)))

                                                                                             
             
theorem map_rowIdeal_zeroBlockPad_transpose {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    (rowIdeal (zeroBlockPad M).transpose).map (transposePadSplitEquiv (B := B) p q) =
      Ideal.map MvPolynomial.C (rowIdealRect M.transpose) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, rowIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    change transposePadSplitEquiv (B := B) p q
        (rowLinearForm (zeroBlockPad M).transpose r) ∈
      Ideal.map MvPolynomial.C (rowIdealRect M.transpose)
    refine Fin.addCases ?_ ?_ r
    · intro i
      rw [transposePadSplitEquiv_row_castAdd]
      exact Ideal.zero_mem _
    · intro j
      rw [transposePadSplitEquiv_row_natAdd]
      exact Ideal.mem_map_of_mem MvPolynomial.C
        (Ideal.subset_span (Set.mem_range_self j))
  · rw [rowIdealRect, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, ⟨j, rfl⟩, rfl⟩
    rw [← transposePadSplitEquiv_row_natAdd M j]
    exact Ideal.mem_map_of_mem (transposePadSplitEquiv (B := B) p q)
      (Ideal.subset_span (Set.mem_range_self (Fin.natAdd p j)))

                                                                                              
                                                 
noncomputable def mvPolynomialQuotientEquiv (p : ℕ) {A : Type v}
    [CommRing A] [Algebra B A] (I : Ideal A) :
    (MvPolynomial (Fin p) A ⧸ Ideal.map MvPolynomial.C I) ≃ₐ[B]
      MvPolynomial (Fin p) (A ⧸ I) := by
  let f : A →ₐ[B] A ⧸ I := Ideal.Quotient.mkₐ B I
  let F : MvPolynomial (Fin p) A →ₐ[B] MvPolynomial (Fin p) (A ⧸ I) :=
    MvPolynomial.mapAlgHom f
  have hsurj : Function.Surjective F := by
    change Function.Surjective (MvPolynomial.map (Ideal.Quotient.mk I))
    exact MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hker : RingHom.ker F = Ideal.map MvPolynomial.C I := by
    rw [MvPolynomial.ker_mapAlgHom]
    change Ideal.map MvPolynomial.C (RingHom.ker (Ideal.Quotient.mk I)) = _
    rw [Ideal.mk_ker]
  exact (Ideal.quotientEquivAlgOfEq B hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

                                                                                             
                            
noncomputable def zeroBlockPadQuotientEquiv {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    RowQuotient (zeroBlockPad M) ≃ₐ[B]
      MvPolynomial (Fin p) (RectRowQuotient M) :=
  (Ideal.quotientEquivAlg (rowIdeal (zeroBlockPad M))
      (Ideal.map MvPolynomial.C (rowIdealRect M)) (padSplitEquiv (B := B) p q)
      (map_rowIdeal_zeroBlockPad M).symm).trans
    (mvPolynomialQuotientEquiv p (rowIdealRect M))

                                                                                                 
                                       
noncomputable def zeroBlockPadTransposeQuotientEquiv {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    RowQuotient (zeroBlockPad M).transpose ≃ₐ[B]
      MvPolynomial (Fin q) (RectRowQuotient M.transpose) :=
  (Ideal.quotientEquivAlg (rowIdeal (zeroBlockPad M).transpose)
      (Ideal.map MvPolynomial.C (rowIdealRect M.transpose))
      (transposePadSplitEquiv (B := B) p q)
      (map_rowIdeal_zeroBlockPad_transpose M).symm).trans
    (mvPolynomialQuotientEquiv q (rowIdealRect M.transpose))

                                                                                             
                                                                                            
                                                                     
theorem ringKrullDim_rectRowQuotient_add_eq_transpose
    {K : Type v} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (RectRowQuotient M) + p =
      ringKrullDim (RectRowQuotient M.transpose) + q := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  letI : IsNoetherianRing (MvPolynomial (Fin q) B) := inferInstance
  letI : IsNoetherianRing (RectRowQuotient M) := inferInstance
  letI : IsNoetherianRing (MvPolynomial (Fin p) B) := inferInstance
  letI : IsNoetherianRing (RectRowQuotient M.transpose) := inferInstance
  calc
    ringKrullDim (RectRowQuotient M) + p =
        ringKrullDim (MvPolynomial (Fin p) (RectRowQuotient M)) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp
    _ = ringKrullDim (RowQuotient (zeroBlockPad M)) :=
      (ringKrullDim_eq_of_ringEquiv (zeroBlockPadQuotientEquiv M).toRingEquiv).symm
    _ = ringKrullDim (RowQuotient (zeroBlockPad M).transpose) :=
      ringKrullDim_rowQuotient_eq_transpose (K := K) (p + q) (zeroBlockPad M)
    _ = ringKrullDim (MvPolynomial (Fin q) (RectRowQuotient M.transpose)) :=
      ringKrullDim_eq_of_ringEquiv (zeroBlockPadTransposeQuotientEquiv M).toRingEquiv
    _ = ringKrullDim (RectRowQuotient M.transpose) + q := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp

end MatrixSubspace.Geometry.RectangularIncidenceExchange

namespace MatrixSubspace.Geometry

open RectangularIncidenceExchange

universe u v

                                                                                          

                                                                                          
                                                                                           
                                                                                               
                                                  
theorem codim_incidence_swap_by_padding
    {K : Type v} {B : Type u}
    [Field K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (RectRowQuotient M) + p =
      ringKrullDim (RectRowQuotient M.transpose) + q :=
  ringKrullDim_rectRowQuotient_add_eq_transpose (K := K) M

end MatrixSubspace.Geometry
