import MatrixSubspace.Basic

set_option autoImplicit false

   
                                   

                                                                         
                                         
  

namespace MatrixSubspace

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

                                                                         
                                
def quadraticKernel
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) : Set V :=
  {x | ∀ A : V →ₗ[K] Module.Dual K V, A ∈ M → (A x) x = 0}

@[simp]
theorem mem_quadraticKernel_iff
    {M : Submodule K (V →ₗ[K] Module.Dual K V)} {x : V} :
    x ∈ quadraticKernel M ↔
      ∀ A : V →ₗ[K] Module.Dual K V, A ∈ M → (A x) x = 0 :=
  Iff.rfl

@[simp]
theorem zero_mem_quadraticKernel
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) :
    (0 : V) ∈ quadraticKernel M := by
  simp

                                                                         
                           
theorem quadraticKernel_eq_singleton_iff
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) :
    quadraticKernel M = ({0} : Set V) ↔
      ∀ x : V,
        (∀ A : V →ₗ[K] Module.Dual K V, A ∈ M → (A x) x = 0) →
          x = 0 := by
  constructor
  · intro hM x hx
    have hx' : x ∈ quadraticKernel M := hx
    rw [hM] at hx'
    exact Set.mem_singleton_iff.mp hx'
  · intro hM
    apply Set.Subset.antisymm
    · intro x hx
      exact Set.mem_singleton_iff.mpr (hM x hx)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact zero_mem_quadraticKernel M

                                                                      
                                                 
theorem forall_span_iff_forall_generators
    (s : Set (V →ₗ[K] Module.Dual K V)) (x : V) :
    (∀ A ∈ Submodule.span K s, (A x) x = 0) ↔
      ∀ A ∈ s, (A x) x = 0 := by
  constructor
  · intro h A hA
    exact h A (Submodule.subset_span hA)
  · intro h A hA
    have hspan : Submodule.span K s ≤ LinearMap.ker (diagonalEvaluation x) := by
      apply Submodule.span_le.mpr
      intro B hB
      exact LinearMap.mem_ker.mpr (h B hB)
    exact LinearMap.mem_ker.mp (hspan hA)

                                                                              
                                                                          
theorem commonRightKernel_subset_quadraticKernel
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) :
    (commonRightKernel M : Set V) ⊆ quadraticKernel M := by
  intro x hx
  rw [mem_quadraticKernel_iff]
  intro A hA
  rw [(mem_commonRightKernel_iff.mp hx) A hA]
  simp

end MatrixSubspace
