import MatrixSubspace.Main
import MatrixSubspace.MatrixFamily
import MatrixSubspace.PolynomialMatrix

set_option autoImplicit false

   
                                            

                                                                                             
                                                                     
                                                                                   
  

open scoped BigOperators

namespace MatrixSubspace

open MatrixSubspace.Geometry.MatrixSubspaceContrapositive

universe u v w

variable {K : Type u} [Field K] [IsAlgClosed K]
variable {σ : Type v} [Fintype σ]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

                                                                                             
                                
theorem exists_common_quadratic_zero_of_all_singular_matrixFamily
    (A : σ → Matrix ι ι K)
    (hsing : ∀ t : σ → K, Matrix.det (∑ i : σ, t i • A i) = 0) :
    ∃ z : ι → K, z ≠ 0 ∧
      ∀ i : σ, dotProduct z (Matrix.mulVec (A i) z) = 0 := by
  let M := matrixFamilySubspace A
  have hsingM : ∀ B : (ι → K) →ₗ[K] Module.Dual K (ι → K),
      B ∈ M → ¬ Function.Bijective B := by
    intro B hB hbij
    let C : Matrix ι ι K := operatorMatrix (Pi.basisFun K ι) B
    have hBC : matrixOperator C = B := by
      apply (operatorMatrix (Pi.basisFun K ι)).injective
      simp [C]
    have hCmem : matrixOperator C ∈ matrixFamilySubspace A := by
      rw [hBC]
      exact hB
    obtain ⟨t, ht⟩ :=
      (matrixOperator_mem_matrixFamilySubspace_iff A C).1 hCmem
    have hdetC : Matrix.det C ≠ 0 :=
      (matrixOperator_bijective_iff_det_ne_zero C).1 (by simpa [hBC] using hbij)
    rw [← ht] at hdetC
    exact hdetC (hsing t)
  obtain ⟨z, hz, hzN⟩ :=
    exists_common_quadratic_zero_of_all_singular M hsingM
  refine ⟨z, hz, ?_⟩
  intro i
  have hi := hzN (matrixOperator (A i))
    (Submodule.subset_span (Set.mem_range_self i))
  simpa [matrixOperator_apply_apply] using hi

                                                                                               
                                     
theorem exists_coefficients_det_ne_zero_of_no_common_nonzero_quadratic_zero
    (A : σ → Matrix ι ι K)
    (hbase : ∀ z : ι → K,
      (∀ i : σ, dotProduct z (Matrix.mulVec (A i) z) = 0) → z = 0) :
    ∃ t : σ → K, Matrix.det (∑ i : σ, t i • A i) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨z, hz, hzA⟩ :=
    exists_common_quadratic_zero_of_all_singular_matrixFamily A hnone
  exact hz (hbase z hzA)

                                                
theorem universalDeterminant_ne_zero_of_no_common_nonzero_quadratic_zero
    (A : σ → Matrix ι ι K)
    (hbase : ∀ z : ι → K,
      (∀ i : σ, dotProduct z (Matrix.mulVec (A i) z) = 0) → z = 0) :
    universalDeterminant A ≠ 0 := by
  apply (universalDeterminant_ne_zero_iff A).2
  exact exists_coefficients_det_ne_zero_of_no_common_nonzero_quadratic_zero A hbase

end MatrixSubspace
