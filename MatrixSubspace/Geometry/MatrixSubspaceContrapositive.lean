import MatrixSubspace.Geometry.ProjectiveDiagonalIntersection
import MatrixSubspace.Geometry.SelectedMatrixFamily
import MatrixSubspace.Geometry.SquareIncidenceUnconditional

set_option autoImplicit false

   
                                          

                                                                                            
                                                                                                 
                                                                                            
                                                                                            
                                                                                             
        
  

namespace MatrixSubspace.Geometry.MatrixSubspaceContrapositive

open MatrixSubspace.Geometry.SelectedMatrixFamily
open MatrixSubspace.Geometry.SquareIncidenceApplication
open MatrixSubspace.Geometry.SquareIncidenceUnconditional

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

attribute [local instance] MvPolynomial.gradedAlgebra

                                                                                       
                                                                           
theorem exists_common_quadratic_zero_of_all_singular_matrixSubspace
    {m : ℕ} (N : Submodule K (Matrix (Fin m) (Fin m) K))
    (hsing : ∀ B : Matrix (Fin m) (Fin m) K, B ∈ N → Matrix.det B = 0) :
    ∃ x : Fin m → K, x ≠ 0 ∧
      ∀ B : Matrix (Fin m) (Fin m) K, B ∈ N →
        dotProduct x (Matrix.mulVec B x) = 0 := by
  cases m with
  | zero =>
      exfalso
      simpa using hsing (0 : Matrix (Fin 0) (Fin 0) K) N.zero_mem
  | succ n =>
      by_cases hn : n = 0
      · subst n
        let x : Fin 1 → K := fun _ ↦ 1
        have hx : x ≠ 0 := by
          intro hx0
          have hcoord := congrFun hx0 (0 : Fin 1)
          simp [x] at hcoord
        refine ⟨x, hx, ?_⟩
        intro B hB
        have hdet := hsing B hB
        simpa [x, dotProduct, Matrix.mulVec, Matrix.det_fin_one] using hdet
      · by_contra hnone
        have hbase : ∀ x : Fin (n + 1) → K,
            (∀ B : Matrix (Fin (n + 1)) (Fin (n + 1)) K, B ∈ N →
              dotProduct x (Matrix.mulVec B x) = 0) → x = 0 := by
          intro x hx
          by_contra hx0
          exact hnone ⟨x, hx0, hx⟩
        obtain ⟨A, hAN, _hrad, hA_base⟩ :=
          exists_selected_matrix_family_of_basepoint_free N hbase
        have hsingular : ∀ t : Fin (n + 1) → K,
            Matrix.det (∑ i : Fin (n + 1), t i • A i) = 0 := by
          intro t
          apply hsing
          apply Submodule.sum_mem
          intro i _
          exact Submodule.smul_mem N _ (hAN i)
        have hdim : (n + 1 + 1 : WithBot ENat) ≤
            ringKrullDim
              (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) := by
          exact card_succ_le_familyAffineVertexLocal_of_all_singular A hsingular
        have hhom : (familyAffineIdealAtVertex A).ideal.IsHomogeneous
            (MvPolynomial.homogeneousSubmodule
              (BiconeIndex (Fin (n + 1))) K) := by
          simpa [familyAffineIdealAtVertex] using
            family_affineIncidenceIdeal_isHomogeneous A
        have hglobal : ((n + 2 : ℕ) : WithBot ℕ∞) ≤
            ringKrullDim
              (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸
                affineIncidenceIdeal A) := by
          change ((n + 2 : ℕ) : WithBot ℕ∞) ≤
            ringKrullDim
              (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸
                (familyAffineIdealAtVertex A).ideal)
          rw [← affineIdealVertexLocal_ringKrullDim_eq_global
            (familyAffineIdealAtVertex A) hhom]
          have hcast : ((n + 2 : ℕ) : WithBot ENat) =
              (n + 1 + 1 : WithBot ENat) := by
            exact_mod_cast (by omega : n + 2 = n + 1 + 1)
          rw [hcast]
          exact hdim
        obtain ⟨q, hq⟩ :=
          ProjectiveDiagonalIntersection.CoxClosedSubvariety.exists_projective_common_quadratic_zero_of_dimension_ge
            n A hglobal
        exact q.rep_nonzero (hA_base q.rep hq)

end MatrixSubspace.Geometry.MatrixSubspaceContrapositive
