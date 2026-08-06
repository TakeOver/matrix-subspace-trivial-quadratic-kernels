import MatrixSubspace.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false

   
                                               

                                                                     
                                                                          
                                                         
  

namespace MatrixSubspace

universe u v w

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

                                                                          
                            
noncomputable def operatorMatrix (b : Module.Basis ι K V) :
    (V →ₗ[K] Module.Dual K V) ≃ₗ[K] Matrix ι ι K :=
  LinearMap.BilinForm.flipHom.trans (LinearMap.BilinForm.toMatrix b)

@[simp]
theorem operatorMatrix_apply (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) (i j : ι) :
    operatorMatrix b A i j = (A (b j)) (b i) := by
  simp [operatorMatrix]

theorem operatorMatrix_eq_toMatrix_dualBasis (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) :
    operatorMatrix b A = LinearMap.toMatrix b b.dualBasis A := by
  ext i j
  simp [operatorMatrix, LinearMap.toMatrix_apply]

                                                                          
                                               
theorem toLin_operatorMatrix (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) :
    Matrix.toLin b b.dualBasis (operatorMatrix b A) = A := by
  rw [operatorMatrix_eq_toMatrix_dualBasis, Matrix.toLin_toMatrix]

theorem operatorMatrix_mulVec_equivFun (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) (y : V) :
    Matrix.mulVec (operatorMatrix b A) (b.equivFun y) =
      b.dualBasis.equivFun (A y) := by
  rw [b.equivFun_apply, b.dualBasis.equivFun_apply]
  rw [operatorMatrix_eq_toMatrix_dualBasis]
  exact LinearMap.toMatrix_mulVec_repr b b.dualBasis A y

                                                            
theorem operatorMatrix_bilinear (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) (x y : V) :
    (A y) x = dotProduct (b.equivFun x)
      (Matrix.mulVec (operatorMatrix b A) (b.equivFun y)) := by
  rw [b.equivFun_apply, b.equivFun_apply]
  change (LinearMap.BilinForm.flipHom A) x y = _
  exact LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b
    (LinearMap.BilinForm.flipHom A) x y

theorem operatorMatrix_quadratic (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) (x : V) :
    (A x) x = dotProduct (b.equivFun x)
      (Matrix.mulVec (operatorMatrix b A) (b.equivFun x)) :=
  operatorMatrix_bilinear b A x x

                                                                           
                         
theorem operatorMatrix_quadratic_zero_basis_independent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K V)
    (A : V →ₗ[K] Module.Dual K V) (x : V) :
    dotProduct (b.equivFun x)
        (Matrix.mulVec (operatorMatrix b A) (b.equivFun x)) = 0 ↔
      dotProduct (c.equivFun x)
        (Matrix.mulVec (operatorMatrix c A) (c.equivFun x)) = 0 := by
  rw [← operatorMatrix_quadratic, ← operatorMatrix_quadratic]

theorem operatorMatrix_rightKernel_iff (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) (x : V) :
    A x = 0 ↔ Matrix.mulVec (operatorMatrix b A) (b.equivFun x) = 0 := by
  rw [operatorMatrix_mulVec_equivFun]
  constructor
  · intro h
    rw [h]
    exact map_zero b.dualBasis.equivFun
  · intro h
    apply b.dualBasis.equivFun.injective
    simpa using h

                                                                      
         
theorem operatorMatrix_rightKernel_basis_independent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K V)
    (A : V →ₗ[K] Module.Dual K V) (x : V) :
    Matrix.mulVec (operatorMatrix b A) (b.equivFun x) = 0 ↔
      Matrix.mulVec (operatorMatrix c A) (c.equivFun x) = 0 := by
  rw [← operatorMatrix_rightKernel_iff,
    ← operatorMatrix_rightKernel_iff]

theorem operatorMatrix_rank (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) :
    (operatorMatrix b A).rank =
      Module.finrank K (LinearMap.range A) := by
  rw [Matrix.rank_eq_finrank_range_toLin (operatorMatrix b A) b.dualBasis b]
  rw [operatorMatrix_eq_toMatrix_dualBasis, Matrix.toLin_toMatrix]

                                                                   
theorem operatorMatrix_rank_basis_independent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K V)
    (A : V →ₗ[K] Module.Dual K V) :
    (operatorMatrix b A).rank = (operatorMatrix c A).rank := by
  rw [operatorMatrix_rank, operatorMatrix_rank]

theorem operatorMatrix_det_ne_zero_iff_bijective (b : Module.Basis ι K V)
    (A : V →ₗ[K] Module.Dual K V) :
    (operatorMatrix b A).det ≠ 0 ↔ Function.Bijective A := by
  constructor
  · intro hdet
    have hinjM : Function.Injective (operatorMatrix b A).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hdet
    have hsurjM : Function.Surjective (operatorMatrix b A).mulVec := by
      rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hdet
    constructor
    · intro x y hxy
      apply b.equivFun.injective
      exact hinjM (by
        rw [operatorMatrix_mulVec_equivFun, operatorMatrix_mulVec_equivFun, hxy])
    · intro f
      obtain ⟨z, hz⟩ := hsurjM (b.dualBasis.equivFun f)
      refine ⟨b.equivFun.symm z, ?_⟩
      apply b.dualBasis.equivFun.injective
      rw [← operatorMatrix_mulVec_equivFun]
      rw [b.equivFun.apply_symm_apply]
      exact hz
  · intro hbij
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hAx : A (b.equivFun.symm x) = A (b.equivFun.symm y) := by
      apply b.dualBasis.equivFun.injective
      rw [← operatorMatrix_mulVec_equivFun, ← operatorMatrix_mulVec_equivFun]
      rw [b.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply]
      exact hxy
    exact b.equivFun.symm.injective (hbij.1 hAx)

                                                                           
                                                                      
theorem operatorMatrix_det_ne_zero_basis_independent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K V)
    (A : V →ₗ[K] Module.Dual K V) :
    (operatorMatrix b A).det ≠ 0 ↔ (operatorMatrix c A).det ≠ 0 := by
  rw [operatorMatrix_det_ne_zero_iff_bijective,
    operatorMatrix_det_ne_zero_iff_bijective]

                                                    
noncomputable def coordinateSubspace (b : Module.Basis ι K V)
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) :
    Submodule K (Matrix ι ι K) :=
  M.map (operatorMatrix b).toLinearMap

@[simp]
theorem operatorMatrix_mem_coordinateSubspace_iff
    (b : Module.Basis ι K V)
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (A : V →ₗ[K] Module.Dual K V) :
    operatorMatrix b A ∈ coordinateSubspace b M ↔ A ∈ M := by
  constructor
  · rintro ⟨B, hB, hBA⟩
    exact (operatorMatrix b).injective hBA ▸ hB
  · intro hA
    exact ⟨A, hA, rfl⟩

                                                                            
                            
theorem span_coe_basis_eq
    {σ : Type*} [Fintype σ]
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (c : Module.Basis σ K M) :
    Submodule.span K (Set.range fun i : σ =>
      ((c i : M) : V →ₗ[K] Module.Dual K V)) = M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro A ⟨i, rfl⟩
    exact (c i).property
  · intro A hA
    have hrepr := c.sum_repr ⟨A, hA⟩
    have hrepr' :
        (∑ i : σ, (c.repr ⟨A, hA⟩ i) •
          ((c i : M) : V →ₗ[K] Module.Dual K V)) = A := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val hrepr
    rw [← hrepr']
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))

                                                                   
                                                        
theorem forall_mem_iff_forall_basis
    {σ : Type*} [Fintype σ]
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (c : Module.Basis σ K M) (x : V) :
    (∀ A ∈ M, (A x) x = 0) ↔
      ∀ i : σ, (((c i : M) : V →ₗ[K] Module.Dual K V) x) x = 0 := by
  constructor
  · intro h i
    exact h (c i).1 (c i).property
  · intro h A hA
    have hspan : ∀ B ∈ Submodule.span K
        (Set.range fun i : σ => ((c i : M) : V →ₗ[K] Module.Dual K V)),
        (B x) x = 0 :=
      (forall_span_iff_forall_generators
        (Set.range fun i : σ => ((c i : M) : V →ₗ[K] Module.Dual K V)) x).mpr
        (by rintro B ⟨i, rfl⟩; exact h i)
    exact hspan A (by rw [span_coe_basis_eq M c]; exact hA)

                                                            
theorem forall_mem_iff_forall_coordinateBasis
    {σ : Type*} [Fintype σ]
    (b : Module.Basis ι K V)
    (M : Submodule K (V →ₗ[K] Module.Dual K V))
    (c : Module.Basis σ K M) (x : V) :
    (∀ A ∈ M, (A x) x = 0) ↔
      ∀ i : σ, dotProduct (b.equivFun x)
        (Matrix.mulVec (operatorMatrix b (c i).1) (b.equivFun x)) = 0 := by
  constructor
  · intro h i
    rw [← operatorMatrix_quadratic b (c i).1 x]
    exact ((forall_mem_iff_forall_basis M c x).mp h) i
  · intro h
    apply (forall_mem_iff_forall_basis M c x).mpr
    intro i
    rw [operatorMatrix_quadratic b (c i).1 x]
    exact h i

                                                                    
theorem mem_quadraticKernel_iff_coordinate
    (b : Module.Basis ι K V)
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) (x : V) :
    x ∈ quadraticKernel M ↔
      ∀ B : Matrix ι ι K, B ∈ coordinateSubspace b M →
        dotProduct (b.equivFun x) (Matrix.mulVec B (b.equivFun x)) = 0 := by
  constructor
  · intro hx B hB
    obtain ⟨A, hA, rfl⟩ := hB
    exact (operatorMatrix_quadratic b A x).symm.trans (hx A hA)
  · intro hx
    rw [mem_quadraticKernel_iff]
    intro A hA
    exact (operatorMatrix_quadratic b A x).trans
      (hx (operatorMatrix b A)
        ((operatorMatrix_mem_coordinateSubspace_iff b M A).mpr hA))

end MatrixSubspace
