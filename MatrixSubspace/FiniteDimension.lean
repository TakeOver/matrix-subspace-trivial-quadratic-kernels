import MatrixSubspace.QuadraticKernel

set_option autoImplicit false

   
                                                    
  

namespace MatrixSubspace

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

@[simp]
theorem finrank_dual_eq [FiniteDimensional K V] :
    Module.finrank K (Module.Dual K V) = Module.finrank K V :=
  Subspace.dual_finrank_eq

theorem infinite_of_isAlgClosed [IsAlgClosed K] : Infinite K :=
  inferInstance

theorem infinite_of_charZero [CharZero K] : Infinite K :=
  inferInstance

                                                                
               
theorem bijective_iff_exists_linearEquiv
    (A : V →ₗ[K] Module.Dual K V) :
    Function.Bijective A ↔
      ∃ e : V ≃ₗ[K] Module.Dual K V, e.toLinearMap = A := by
  constructor
  · intro hA
    exact ⟨LinearEquiv.ofBijective A hA, rfl⟩
  · rintro ⟨e, rfl⟩
    exact e.bijective

section FiniteDimensional

variable [FiniteDimensional K V]

                                                                     
                                                                     
theorem not_bijective_iff_exists_nonzero_mem_ker
    (A : V →ₗ[K] Module.Dual K V) :
    ¬ Function.Bijective A ↔ ∃ x : V, x ≠ 0 ∧ A x = 0 := by
  have hdim : Module.finrank K V = Module.finrank K (Module.Dual K V) :=
    finrank_dual_eq.symm
  have hinj_iff_hsurj : Function.Injective A ↔ Function.Surjective A :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
  constructor
  · intro hA
    have hnotinj : ¬ Function.Injective A := by
      intro hinj
      exact hA ⟨hinj, hinj_iff_hsurj.mp hinj⟩
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnotinj
    refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
    simp [hxy]
  · rintro ⟨x, hx, hAx⟩ hA
    apply hx
    exact hA.1 (by simpa using hAx)

                                                                         
                                        
theorem exists_bijective_mem_of_finrank_zero
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (hV : Module.finrank K V = 0) :
    ∃ A : V →ₗ[K] Module.Dual K V,
      A ∈ M ∧ Function.Bijective A := by
  letI : Subsingleton V := (Module.finrank_zero_iff (R := K) (M := V)).mp hV
  have hdual : Module.finrank K (Module.Dual K V) = 0 := by
    rw [finrank_dual_eq, hV]
  letI : Subsingleton (Module.Dual K V) :=
    (Module.finrank_zero_iff (R := K) (M := Module.Dual K V)).mp hdual
  refine ⟨0, M.zero_mem, ?_⟩
  constructor
  · intro x y _
    exact Subsingleton.elim x y
  · intro f
    exact ⟨0, Subsingleton.elim _ _⟩

                                                                            
            
theorem exists_common_quadratic_zero_of_all_singular_finrank_one
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (hV : Module.finrank K V = 1)
    (hsing : ∀ A : V →ₗ[K] Module.Dual K V,
      A ∈ M → ¬ Function.Bijective A) :
    ∃ h : V, h ≠ 0 ∧
      ∀ A : V →ₗ[K] Module.Dual K V, A ∈ M → (A h) h = 0 := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (R := K) hV
  obtain ⟨h, hh⟩ : ∃ h : V, h ≠ 0 := exists_ne 0
  refine ⟨h, hh, ?_⟩
  intro A hA
  obtain ⟨x, hx, hAx⟩ :=
    (not_bijective_iff_exists_nonzero_mem_ker A).mp (hsing A hA)
  have hkerne : LinearMap.ker A ≠ ⊥ := by
    intro hker
    have hxbot : x ∈ (⊥ : Submodule K V) := by
      rw [← hker]
      exact LinearMap.mem_ker.mpr hAx
    exact hx (by simpa using hxbot)
  have hkerone : Module.finrank K (LinearMap.ker A) = 1 := by
    apply Nat.le_antisymm
    · simpa only [hV] using (LinearMap.ker A).finrank_le
    · exact Submodule.one_le_finrank_iff.mpr hkerne
  have hkertop : LinearMap.ker A = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hkerone.trans hV.symm)
  have hAh : A h = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hkertop]
    exact Submodule.mem_top
  rw [hAh]
  simp

                                                      
theorem exists_bijective_mem_of_quadraticKernel_eq_singleton_finrank_one
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (hV : Module.finrank K V = 1)
    (hq : quadraticKernel M = ({0} : Set V)) :
    ∃ A : V →ₗ[K] Module.Dual K V,
      A ∈ M ∧ Function.Bijective A := by
  by_contra hnone
  have hsing : ∀ A : V →ₗ[K] Module.Dual K V,
      A ∈ M → ¬ Function.Bijective A := by
    intro A hA hbij
    exact hnone ⟨A, hA, hbij⟩
  obtain ⟨h, hh, hz⟩ :=
    exists_common_quadratic_zero_of_all_singular_finrank_one M hV hsing
  exact hh ((quadraticKernel_eq_singleton_iff M).mp hq h hz)

end FiniteDimensional

end MatrixSubspace
