import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import MatrixSubspace.Geometry.RectangularIncidenceExchange

set_option autoImplicit false

   
                                                                

                                                                                        
                                                                                               
                                     
  

open scoped BigOperators Matrix

namespace MatrixSubspace.Geometry.RankChartBlockElimination

noncomputable section

universe u

variable {R : Type u} [CommRing R]

                                
def blockA {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R) : Matrix (Fin r) (Fin r) R :=
  M.submatrix Sum.inl Sum.inl

                             
def blockB {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R) : Matrix (Fin r) (Fin t) R :=
  M.submatrix Sum.inl Sum.inr

                            
def blockC {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R) : Matrix (Fin s) (Fin r) R :=
  M.submatrix Sum.inr Sum.inl

                             
def blockD {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R) : Matrix (Fin s) (Fin t) R :=
  M.submatrix Sum.inr Sum.inr

                                                                         
def rowsWithExtra {r s : ℕ} (i : Fin s) : Fin (r + 1) → Fin r ⊕ Fin s :=
  Sum.elim Sum.inl (fun _ : Fin 1 ↦ Sum.inr i) ∘ finSumFinEquiv.symm

                                                                                    
def colsWithExtra {r t : ℕ} (k : Fin t) : Fin (r + 1) → Fin r ⊕ Fin t :=
  Sum.elim Sum.inl (fun _ : Fin 1 ↦ Sum.inr k) ∘ finSumFinEquiv.symm

                                                            
def blockRowLinearForm {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R)
    (i : Fin r ⊕ Fin s) : MvPolynomial (Fin r ⊕ Fin t) R :=
  ∑ j : Fin r ⊕ Fin t, MvPolynomial.C (M i j) * MvPolynomial.X j

                                                                                   
                      
theorem sum_C_mul_matrixLinearCombination
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β R) (B : Matrix β γ R)
    (x : γ → MvPolynomial δ R) (i : α) :
    (∑ j : β, MvPolynomial.C (A i j) *
      (∑ k : γ, MvPolynomial.C (B j k) * x k)) =
      ∑ k : γ, MvPolynomial.C ((A * B) i k) * x k := by
  classical
  simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    ∑ j : β, MvPolynomial.C (A i j) *
        (MvPolynomial.C (B j k) * x k) =
        ∑ j : β, (MvPolynomial.C (A i j) * MvPolynomial.C (B j k)) * x k := by
          simp only [mul_assoc]
    _ = (∑ j : β, MvPolynomial.C (A i j) * MvPolynomial.C (B j k)) * x k := by
          rw [Finset.sum_mul]

                                     
def blockRowIdeal {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R) :
    Ideal (MvPolynomial (Fin r ⊕ Fin t) R) :=
  Ideal.span (Set.range (blockRowLinearForm M))

                                                  
abbrev BlockRowQuotient {r s t : ℕ}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R) :=
  MvPolynomial (Fin r ⊕ Fin t) R ⧸ blockRowIdeal M

section InvertibleLeadingBlock

variable {r s t : ℕ}
variable (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R)
variable [Invertible (blockA M)]

                                                                                                   
def solutionMatrix : Matrix (Fin r) (Fin t) R :=
  -(⅟(blockA M) * blockB M)

                                                          
def headSolution (i : Fin r) : MvPolynomial (Fin t) R :=
  ∑ k : Fin t, MvPolynomial.C (solutionMatrix M i k) * MvPolynomial.X k

                                                                          
def ambientToTail : MvPolynomial (Fin r ⊕ Fin t) R →ₐ[R] MvPolynomial (Fin t) R :=
  MvPolynomial.aeval (Sum.elim (headSolution M) MvPolynomial.X)

@[simp]
theorem ambientToTail_X_inl (i : Fin r) :
    ambientToTail M (MvPolynomial.X (Sum.inl i)) = headSolution M i := by
  simp [ambientToTail]

@[simp]
theorem ambientToTail_X_inr (k : Fin t) :
    ambientToTail M (MvPolynomial.X (Sum.inr k)) = MvPolynomial.X k := by
  simp [ambientToTail]

@[simp]
theorem ambientToTail_C (a : R) :
    ambientToTail M (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [ambientToTail]

                                                                           
def tailRename : MvPolynomial (Fin t) R →ₐ[R] MvPolynomial (Fin r ⊕ Fin t) R :=
  MvPolynomial.rename Sum.inr

@[simp]
theorem tailRename_X (k : Fin t) :
    tailRename (R := R) (r := r) (MvPolynomial.X k) = MvPolynomial.X (Sum.inr k) := by
  simp [tailRename]

@[simp]
theorem ambientToTail_tailRename (p : MvPolynomial (Fin t) R) :
    ambientToTail M (tailRename (R := R) (r := r) p) = p := by
  change ((ambientToTail M).comp (tailRename (R := R) (r := r))) p =
    (AlgHom.id R _) p
  congr 1
  ext k
  simp

theorem blockA_mul_solutionMatrix_add_blockB :
    blockA M * solutionMatrix M + blockB M = 0 := by
  rw [solutionMatrix, Matrix.mul_neg, ← Matrix.mul_assoc, mul_invOf_self,
    Matrix.one_mul, neg_add_cancel]

theorem blockRowLinearForm_inl (i : Fin r) :
    blockRowLinearForm M (Sum.inl i) =
      (∑ j : Fin r, MvPolynomial.C (blockA M i j) *
        MvPolynomial.X (Sum.inl j)) +
      ∑ k : Fin t, MvPolynomial.C (blockB M i k) *
        MvPolynomial.X (Sum.inr k) := by
  classical
  simp [blockRowLinearForm, blockA, blockB, Fintype.sum_sum_type]

theorem blockRowLinearForm_inr (i : Fin s) :
    blockRowLinearForm M (Sum.inr i) =
      (∑ j : Fin r, MvPolynomial.C (blockC M i j) *
        MvPolynomial.X (Sum.inl j)) +
      ∑ k : Fin t, MvPolynomial.C (blockD M i k) *
        MvPolynomial.X (Sum.inr k) := by
  classical
  simp [blockRowLinearForm, blockC, blockD, Fintype.sum_sum_type]

theorem sum_blockA_mul_headSolution (i : Fin r) :
    (∑ j : Fin r, MvPolynomial.C (blockA M i j) * headSolution M j) =
      ∑ k : Fin t,
        MvPolynomial.C ((blockA M * solutionMatrix M) i k) * MvPolynomial.X k := by
  classical
  simp only [headSolution, Finset.mul_sum, Matrix.mul_apply, map_sum,
    MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    ∑ j : Fin r, MvPolynomial.C (blockA M i j) *
        (MvPolynomial.C (solutionMatrix M j k) * MvPolynomial.X k) =
        ∑ j : Fin r, (MvPolynomial.C (blockA M i j) *
          MvPolynomial.C (solutionMatrix M j k)) * MvPolynomial.X k := by
            simp only [mul_assoc]
    _ = (∑ j : Fin r, MvPolynomial.C (blockA M i j) *
          MvPolynomial.C (solutionMatrix M j k)) * MvPolynomial.X k := by
            rw [Finset.sum_mul]

                                                                     
theorem ambientToTail_topRow (i : Fin r) :
    ambientToTail M (blockRowLinearForm M (Sum.inl i)) = 0 := by
  classical
  rw [blockRowLinearForm_inl]
  simp only [map_add, map_sum, map_mul, ambientToTail_C,
    ambientToTail_X_inl, ambientToTail_X_inr]
  rw [sum_blockA_mul_headSolution]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hmatrix :
      (blockA M * solutionMatrix M) i k + blockB M i k = 0 := by
    exact congr_fun (congr_fun (blockA_mul_solutionMatrix_add_blockB M) i) k
  rw [← add_mul, ← MvPolynomial.C_add, hmatrix, map_zero, zero_mul]

theorem blockC_mul_solutionMatrix_add_blockD
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) :
    blockC M * solutionMatrix M + blockD M = 0 := by
  simpa [solutionMatrix, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    using hS

                                                                                            
theorem schur_eq_zero_of_leading_succ_minors
    (hmin : ∀ (i : Fin s) (k : Fin t),
      (M.submatrix (rowsWithExtra i) (colsWithExtra k)).det = 0) :
    blockD M - blockC M * ⅟(blockA M) * blockB M = 0 := by
  classical
  ext i k
  let B₁ : Matrix (Fin r) (Fin 1) R := fun a _ ↦ blockB M a k
  let C₁ : Matrix (Fin 1) (Fin r) R := fun _ a ↦ blockC M i a
  let D₁ : Matrix (Fin 1) (Fin 1) R := fun _ _ ↦ blockD M i k
  let Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    M.submatrix (rowsWithExtra i) (colsWithExtra k)
  have hblock : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Q =
      Matrix.fromBlocks (blockA M) B₁ C₁ D₁ := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    <;> simp [Q, B₁, C₁, D₁, rowsWithExtra, colsWithExtra,
      Matrix.reindex_apply, blockA, blockB, blockC, blockD]
  have hdetBlock : (Matrix.fromBlocks (blockA M) B₁ C₁ D₁).det = 0 := by
    rw [← hblock, Matrix.det_reindex_self]
    exact hmin i k
  rw [Matrix.det_fromBlocks₁₁] at hdetBlock
  have hdetSchur : (D₁ - C₁ * ⅟(blockA M) * B₁).det = 0 := by
    apply (Matrix.isUnit_det_of_invertible (blockA M)).mul_left_cancel
    simpa using hdetBlock
  have hentry : (D₁ - C₁ * ⅟(blockA M) * B₁) 0 0 = 0 := by
    simpa only [Matrix.det_fin_one] using hdetSchur
  simpa [B₁, C₁, D₁, Matrix.mul_apply, blockA, blockB, blockC, blockD]
    using hentry

                                                                                      
theorem ambientToTail_bottomRow
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) (i : Fin s) :
    ambientToTail M (blockRowLinearForm M (Sum.inr i)) = 0 := by
  classical
  rw [blockRowLinearForm_inr]
  simp only [map_add, map_sum, map_mul, ambientToTail_C,
    ambientToTail_X_inl, ambientToTail_X_inr]
  change
    (∑ j : Fin r, MvPolynomial.C (blockC M i j) *
      (∑ k : Fin t, MvPolynomial.C (solutionMatrix M j k) * MvPolynomial.X k)) +
      ∑ k : Fin t, MvPolynomial.C (blockD M i k) * MvPolynomial.X k = 0
  rw [sum_C_mul_matrixLinearCombination]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hmatrix :
      (blockC M * solutionMatrix M) i k + blockD M i k = 0 := by
    exact congr_fun (congr_fun (blockC_mul_solutionMatrix_add_blockD M hS) i) k
  rw [← add_mul, ← MvPolynomial.C_add, hmatrix, map_zero, zero_mul]

theorem blockRowIdeal_le_ambientToTail_ker
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) :
    blockRowIdeal M ≤ RingHom.ker (ambientToTail M).toRingHom := by
  rw [blockRowIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  cases i with
  | inl i => simpa [RingHom.mem_ker] using ambientToTail_topRow M i
  | inr i => simpa [RingHom.mem_ker] using ambientToTail_bottomRow M hS i

                                                                                 
def quotientToTail
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) :
    BlockRowQuotient M →ₐ[R] MvPolynomial (Fin t) R :=
  Ideal.Quotient.liftₐ (blockRowIdeal M) (ambientToTail M)
    (fun _p hp ↦ blockRowIdeal_le_ambientToTail_ker M hS hp)

@[simp]
theorem quotientToTail_mk
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0)
    (p : MvPolynomial (Fin r ⊕ Fin t) R) :
    quotientToTail M hS (Ideal.Quotient.mk (blockRowIdeal M) p) = ambientToTail M p := by
  rfl

                                                                     
def tailToQuotient : MvPolynomial (Fin t) R →ₐ[R] BlockRowQuotient M :=
  (Ideal.Quotient.mkₐ R (blockRowIdeal M)).comp (tailRename (R := R) (r := r))

@[simp]
theorem tailToQuotient_X (k : Fin t) :
    tailToQuotient M (MvPolynomial.X k) =
      Ideal.Quotient.mk (blockRowIdeal M) (MvPolynomial.X (Sum.inr k)) := by
  simp [tailToQuotient]

theorem quotientToTail_comp_tailToQuotient
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) :
    (quotientToTail M hS).comp (tailToQuotient M) =
      AlgHom.id R (MvPolynomial (Fin t) R) := by
  ext k
  simp [tailToQuotient]

theorem invA_linearCombination_topRows (h : Fin r) :
    (∑ i : Fin r, MvPolynomial.C (⅟(blockA M) h i) *
      blockRowLinearForm M (Sum.inl i)) =
      MvPolynomial.X (Sum.inl h) +
        ∑ k : Fin t,
          MvPolynomial.C ((⅟(blockA M) * blockB M) h k) *
            MvPolynomial.X (Sum.inr k) := by
  classical
  simp only [blockRowLinearForm_inl, mul_add]
  rw [Finset.sum_add_distrib]
  rw [sum_C_mul_matrixLinearCombination, sum_C_mul_matrixLinearCombination]
  rw [invOf_mul_self]
  simp [Matrix.one_apply]

theorem headRelation_eq_invA_linearCombination_topRows (h : Fin r) :
    MvPolynomial.X (Sum.inl h) -
        tailRename (R := R) (r := r) (headSolution M h) =
      ∑ i : Fin r, MvPolynomial.C (⅟(blockA M) h i) *
        blockRowLinearForm M (Sum.inl i) := by
  rw [invA_linearCombination_topRows]
  simp [tailRename, headSolution, solutionMatrix, sub_eq_add_neg]

theorem headRelation_mem_blockRowIdeal (h : Fin r) :
    MvPolynomial.X (Sum.inl h) -
        tailRename (R := R) (r := r) (headSolution M h) ∈ blockRowIdeal M := by
  rw [headRelation_eq_invA_linearCombination_topRows]
  apply Submodule.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _
    (Ideal.subset_span (Set.mem_range_self (Sum.inl i)))

                                                                                         
theorem quotient_tailRename_headSolution_eq_X (h : Fin r) :
    tailToQuotient M (headSolution M h) =
      Ideal.Quotient.mk (blockRowIdeal M) (MvPolynomial.X (Sum.inl h)) := by
  change Ideal.Quotient.mk (blockRowIdeal M)
      (tailRename (R := R) (r := r) (headSolution M h)) =
    Ideal.Quotient.mk (blockRowIdeal M) (MvPolynomial.X (Sum.inl h))
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  simpa only [neg_sub] using
    (blockRowIdeal M).neg_mem (headRelation_mem_blockRowIdeal M h)

theorem tailToQuotient_comp_quotientToTail
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) :
    (tailToQuotient M).comp (quotientToTail M hS) =
      AlgHom.id R (BlockRowQuotient M) := by
  rw [← AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R (blockRowIdeal M))]
  ext i
  cases i with
  | inl i => simpa using quotient_tailRename_headSolution_eq_X M i
  | inr i => simp [tailToQuotient]

                                                                                           
                                   
def blockRowQuotientEquivTail
    (hS : blockD M - blockC M * ⅟(blockA M) * blockB M = 0) :
    BlockRowQuotient M ≃ₐ[R] MvPolynomial (Fin t) R :=
  AlgEquiv.ofAlgHom (quotientToTail M hS) (tailToQuotient M)
    (quotientToTail_comp_tailToQuotient M hS)
    (tailToQuotient_comp_quotientToTail M hS)

end InvertibleLeadingBlock

section RectangularReindex

open MatrixSubspace.Geometry.RectangularIncidenceExchange

variable {p q r s t : ℕ}

                                                                                         
                   
def blockReindexMatrix (N : Matrix (Fin p) (Fin q) R)
    (er : (Fin r ⊕ Fin s) ≃ Fin p) (ec : (Fin r ⊕ Fin t) ≃ Fin q) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin t) R :=
  N.submatrix er ec

                                                                                             
                          
theorem blockRowLinearForm_blockReindexMatrix
    (N : Matrix (Fin p) (Fin q) R)
    (er : (Fin r ⊕ Fin s) ≃ Fin p) (ec : (Fin r ⊕ Fin t) ≃ Fin q)
    (i : Fin r ⊕ Fin s) :
    blockRowLinearForm (blockReindexMatrix N er ec) i =
      MvPolynomial.rename ec.symm (rowLinearFormRect N (er i)) := by
  classical
  simp only [blockRowLinearForm, blockReindexMatrix, Matrix.submatrix_apply,
    rowLinearFormRect, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  exact (Fintype.sum_equiv ec.symm
    (fun j ↦ MvPolynomial.C (N (er i) j) * MvPolynomial.X (ec.symm j))
    (fun j ↦ MvPolynomial.C (N (er i) (ec j)) * MvPolynomial.X j)
    (fun j ↦ by simp)).symm

                                                                                            
theorem map_rowIdealRect_eq_blockRowIdeal_blockReindexMatrix
    (N : Matrix (Fin p) (Fin q) R)
    (er : (Fin r ⊕ Fin s) ≃ Fin p) (ec : (Fin r ⊕ Fin t) ≃ Fin q) :
    (rowIdealRect N).map (MvPolynomial.renameEquiv R ec.symm) =
      blockRowIdeal (blockReindexMatrix N er ec) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, rowIdealRect, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.rename ec.symm (rowLinearFormRect N i) ∈
      blockRowIdeal (blockReindexMatrix N er ec)
    have hrow : MvPolynomial.rename ec.symm (rowLinearFormRect N i) =
        blockRowLinearForm (blockReindexMatrix N er ec) (er.symm i) := by
      simpa using (blockRowLinearForm_blockReindexMatrix N er ec (er.symm i)).symm
    rw [hrow]
    exact Ideal.subset_span (Set.mem_range_self (er.symm i))
  · rw [blockRowIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [blockRowLinearForm_blockReindexMatrix]
    exact Ideal.mem_map_of_mem (MvPolynomial.renameEquiv R ec.symm)
      (Ideal.subset_span (Set.mem_range_self (er i)))

                                                                               
def rectRowQuotientEquivBlockReindex
    (N : Matrix (Fin p) (Fin q) R)
    (er : (Fin r ⊕ Fin s) ≃ Fin p) (ec : (Fin r ⊕ Fin t) ≃ Fin q) :
    RectRowQuotient N ≃+* BlockRowQuotient (blockReindexMatrix N er ec) :=
  (Ideal.quotientEquivAlg (rowIdealRect N)
    (blockRowIdeal (blockReindexMatrix N er ec))
    (MvPolynomial.renameEquiv R ec.symm)
    (map_rowIdealRect_eq_blockRowIdeal_blockReindexMatrix N er ec).symm).toRingEquiv

end RectangularReindex

end

end MatrixSubspace.Geometry.RankChartBlockElimination
