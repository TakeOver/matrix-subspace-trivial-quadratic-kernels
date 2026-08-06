import MatrixSubspace.CoordinateBridge
import MatrixSubspace.Geometry.MatrixSubspaceContrapositive

set_option autoImplicit false

   
                                                      

                                                                                                  
                                                                                       
           
  

namespace MatrixSubspace

open MatrixSubspace.Geometry.MatrixSubspaceContrapositive

universe u v

                                                                                       
                                                                             
theorem exists_common_quadratic_zero_of_all_singular
    {K V : Type*}
    [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (hsing : ∀ A : V →ₗ[K] Module.Dual K V,
      A ∈ M → ¬ Function.Bijective A) :
    ∃ h : V, h ≠ 0 ∧
      ∀ A : V →ₗ[K] Module.Dual K V, A ∈ M → (A h) h = 0 := by
  let d : ℕ := Module.finrank K V
  let b : Module.Basis (Fin d) K V := Module.finBasis K V
  let N : Submodule K (Matrix (Fin d) (Fin d) K) := coordinateSubspace b M
  have hsingN : ∀ B : Matrix (Fin d) (Fin d) K, B ∈ N → Matrix.det B = 0 := by
    rintro B ⟨A, hA, rfl⟩
    by_contra hdet
    exact hsing A hA ((operatorMatrix_det_ne_zero_iff_bijective b A).mp hdet)
  obtain ⟨z, hz, hzN⟩ :=
    exists_common_quadratic_zero_of_all_singular_matrixSubspace N hsingN
  let h : V := b.equivFun.symm z
  have hhcoord : b.equivFun h = z := b.equivFun.apply_symm_apply z
  have hh : h ≠ 0 := by
    intro hzero
    apply hz
    rw [← hhcoord, hzero]
    exact map_zero b.equivFun
  refine ⟨h, hh, ?_⟩
  intro A hA
  rw [operatorMatrix_quadratic b A h, hhcoord]
  exact hzN (operatorMatrix b A)
    ((operatorMatrix_mem_coordinateSubspace_iff b M A).2 hA)

                                     
theorem exists_bijective_mem_of_quadraticKernel_eq_singleton
    {K V : Type*}
    [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (hq : quadraticKernel M = ({0} : Set V)) :
    ∃ A : V →ₗ[K] Module.Dual K V,
      A ∈ M ∧ Function.Bijective A := by
  by_contra hnone
  have hsing : ∀ A : V →ₗ[K] Module.Dual K V,
      A ∈ M → ¬ Function.Bijective A := by
    intro A hA hbij
    exact hnone ⟨A, hA, hbij⟩
  obtain ⟨h, hh, hquad⟩ :=
    exists_common_quadratic_zero_of_all_singular M hsing
  exact hh ((quadraticKernel_eq_singleton_iff M).mp hq h hquad)

end MatrixSubspace
