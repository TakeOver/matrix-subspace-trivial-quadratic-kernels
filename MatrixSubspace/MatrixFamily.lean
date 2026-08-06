import MatrixSubspace.PolynomialMatrix
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false

   
                                                               

                                                                                               
                                                                                            
                                                                                              
  

open scoped BigOperators

namespace MatrixSubspace

universe u v w

variable {K : Type u} [Field K]
variable {σ : Type v}
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

                                                                                              
                                                                                  
noncomputable def matrixOperator :
    Matrix ι ι K ≃ₗ[K] ((ι → K) →ₗ[K] Module.Dual K (ι → K)) :=
  (operatorMatrix (Pi.basisFun K ι)).symm

@[simp]
theorem operatorMatrix_matrixOperator (A : Matrix ι ι K) :
    operatorMatrix (Pi.basisFun K ι) (matrixOperator A) = A :=
  (operatorMatrix (Pi.basisFun K ι)).apply_symm_apply A

                                                                      
                                     
theorem matrixOperator_apply_apply (A : Matrix ι ι K) (x y : ι → K) :
    (matrixOperator A y) x = dotProduct x (Matrix.mulVec A y) := by
  simpa [Pi.basisFun_equivFun] using
    operatorMatrix_bilinear (Pi.basisFun K ι) (matrixOperator A) x y

                                                                        
noncomputable def matrixFamilySubspace (A : σ → Matrix ι ι K) :
    Submodule K ((ι → K) →ₗ[K] Module.Dual K (ι → K)) :=
  Submodule.span K (Set.range fun i : σ => matrixOperator (A i))

                                                                                          
            
theorem matrixOperator_mem_matrixFamilySubspace_iff (A : σ → Matrix ι ι K)
    [Fintype σ] (B : Matrix ι ι K) :
    matrixOperator B ∈ matrixFamilySubspace A ↔
      ∃ t : σ → K, ∑ i : σ, t i • A i = B := by
  rw [matrixFamilySubspace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply matrixOperator.injective
    simpa using ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [map_sum, map_smul] using
      congrArg (matrixOperator (K := K) (ι := ι)) ht

                                                                                               
theorem matrixOperator_sum_mem_matrixFamilySubspace (A : σ → Matrix ι ι K)
    [Fintype σ] (t : σ → K) :
    matrixOperator (∑ i : σ, t i • A i) ∈ matrixFamilySubspace A :=
  (matrixOperator_mem_matrixFamilySubspace_iff A _).2 ⟨t, rfl⟩

                                                                                             
                                   
theorem mem_quadraticKernel_matrixFamilySubspace_iff (A : σ → Matrix ι ι K)
    (z : ι → K) :
    z ∈ quadraticKernel (matrixFamilySubspace A) ↔
      ∀ i : σ, dotProduct z (Matrix.mulVec (A i) z) = 0 := by
  rw [mem_quadraticKernel_iff, matrixFamilySubspace,
    forall_span_iff_forall_generators]
  constructor
  · intro h i
    rw [← matrixOperator_apply_apply]
    exact h (matrixOperator (A i)) (Set.mem_range_self i)
  · intro h B hB
    obtain ⟨i, rfl⟩ := hB
    rw [matrixOperator_apply_apply]
    exact h i

                                                                                        
                                                
theorem quadraticKernel_matrixFamilySubspace_eq_singleton_iff
    (A : σ → Matrix ι ι K) :
    quadraticKernel (matrixFamilySubspace A) = ({0} : Set (ι → K)) ↔
      ∀ z : ι → K,
        (∀ i : σ, dotProduct z (Matrix.mulVec (A i) z) = 0) → z = 0 := by
  rw [quadraticKernel_eq_singleton_iff]
  constructor
  · intro h z hz
    exact h z ((mem_quadraticKernel_matrixFamilySubspace_iff A z).2 hz)
  · intro h z hz
    exact h z ((mem_quadraticKernel_matrixFamilySubspace_iff A z).1 hz)

                                                                                           
               
theorem matrixOperator_bijective_iff_det_ne_zero (A : Matrix ι ι K) :
    Function.Bijective (matrixOperator A) ↔ Matrix.det A ≠ 0 := by
  rw [← operatorMatrix_det_ne_zero_iff_bijective (Pi.basisFun K ι)]
  simp

                                                                                         
                          
theorem matrixOperator_sum_bijective_iff_det_ne_zero (A : σ → Matrix ι ι K)
    [Fintype σ] (t : σ → K) :
    Function.Bijective (matrixOperator (∑ i : σ, t i • A i)) ↔
      Matrix.det (∑ i : σ, t i • A i) ≠ 0 :=
  matrixOperator_bijective_iff_det_ne_zero _

                                                                                           
             
theorem universalDeterminant_ne_zero_iff_exists_matrixOperator_bijective
    [Fintype σ] [Infinite K] (A : σ → Matrix ι ι K) :
    universalDeterminant A ≠ 0 ↔
      ∃ t : σ → K, Function.Bijective (matrixOperator (∑ i : σ, t i • A i)) := by
  rw [universalDeterminant_ne_zero_iff]
  apply exists_congr
  intro t
  exact (matrixOperator_sum_bijective_iff_det_ne_zero A t).symm

end MatrixSubspace
