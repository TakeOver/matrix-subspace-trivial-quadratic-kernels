import MatrixSubspace.CoordinateBridge

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w x

theorem basisMatrixFamily_all_singular
    {F : Type u} [Field F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {σ : Type x} [Fintype σ]
    (b : Module.Basis ι F V)
    (M : Submodule F (V →ₗ[F] Module.Dual F V))
    (c : Module.Basis σ F M)
    (hsing : ∀ A : V →ₗ[F] Module.Dual F V,
      A ∈ M → ¬ Function.Bijective A) :
    ∀ t : σ → F,
      Matrix.det (∑ i : σ, t i • operatorMatrix b (c i).1) = 0 := by
  classical
  intro t
  let A : V →ₗ[F] Module.Dual F V :=
    ∑ i : σ, t i • ((c i : M) : V →ₗ[F] Module.Dual F V)
  have hAM : A ∈ M := by
    dsimp [A]
    exact Submodule.sum_mem M fun i _ =>
      Submodule.smul_mem M (t i) (c i).property
  by_contra hdet
  apply hsing A hAM
  apply (operatorMatrix_det_ne_zero_iff_bijective b A).mp
  simpa [A] using hdet

theorem exists_common_quadratic_zero_of_basisMatrixFamily
    {F : Type u} [Field F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {σ : Type x} [Fintype σ]
    (b : Module.Basis ι F V)
    (M : Submodule F (V →ₗ[F] Module.Dual F V))
    (c : Module.Basis σ F M)
    (z : ι → F) (hz : z ≠ 0)
    (hq : ∀ i : σ,
      dotProduct z (Matrix.mulVec (operatorMatrix b (c i).1) z) = 0) :
    ∃ h : V, h ≠ 0 ∧
      ∀ A : V →ₗ[F] Module.Dual F V, A ∈ M → (A h) h = 0 := by
  let h : V := b.equivFun.symm z
  have hhcoord : b.equivFun h = z := b.equivFun.apply_symm_apply z
  have hh : h ≠ 0 := by
    intro hzero
    apply hz
    rw [← hhcoord, hzero]
    exact map_zero b.equivFun
  refine ⟨h, hh, ?_⟩
  exact (forall_mem_iff_forall_coordinateBasis b M c h).mpr (by
    intro i
    simpa [hhcoord] using hq i)

end MatrixSubspace

