import MatrixSubspace.PolynomialMatrix
import MatrixSubspace.RealClosed.HomogeneousScaling
import MatrixSubspace.RealClosed.SegreRankOneExtraction

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem exists_normalized_nonvanishing_anchor
    {F : Type u} [Field F] [Infinite F]
    {σ : Type v} {ι : Type w} [Fintype σ]
    (pivot : σ) (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) (hy0 : y ≠ 0) :
    ∃ a : σ → F, a pivot = 1 ∧
      (fun j => MvPolynomial.eval a (y j)) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
  have hj' : y j ≠ 0 := by simpa using hj
  have hprod : MvPolynomial.X pivot * y j ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero pivot) hj'
  obtain ⟨b, hb⟩ :=
    (exists_eval_ne_zero_iff (MvPolynomial.X pivot * y j)).2 hprod
  have hbprod : b pivot * MvPolynomial.eval b (y j) ≠ 0 := by
    simpa using hb
  have hbp : b pivot ≠ 0 := left_ne_zero_of_mul hbprod
  have hby : MvPolynomial.eval b (y j) ≠ 0 := right_ne_zero_of_mul hbprod
  let a : σ → F := fun i => (b pivot)⁻¹ * b i
  have hap : a pivot = 1 := by simp [a, hbp]
  have hscale := mvPolynomial_eval₂_scale_of_isHomogeneous
    (y j) d (hy j) (RingHom.id F) (b pivot)⁻¹ b
  have hay : MvPolynomial.eval a (y j) ≠ 0 := by
    change MvPolynomial.eval₂ (RingHom.id F) a (y j) ≠ 0
    rw [show a = fun i => (b pivot)⁻¹ * b i by rfl, hscale]
    exact mul_ne_zero (pow_ne_zero d (inv_ne_zero hbp)) (by
      simpa [MvPolynomial.eval₂_id] using hby)
  refine ⟨a, hap, ?_⟩
  intro hzero
  exact hay (by simpa [MvPolynomial.eval₂_id] using congrFun hzero j)

noncomputable def polynomialKernelNorm
    {F : Type u} [Field F] {σ : Type v} {ι : Type w} [Fintype ι]
    (y : ι → MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ j : ι, (y j) ^ 2

theorem polynomialKernelNorm_isHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w} [Fintype ι]
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) :
    (polynomialKernelNorm y).IsHomogeneous (d + d) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa [mul_two] using (hy j).pow 2

theorem eval_polynomialKernelNorm_ne_zero
    {F : Type u} [Field F] [IsSemireal F]
    {σ : Type v} {ι : Type w} [Fintype ι]
    (y : ι → MvPolynomial σ F) (a : σ → F)
    (hy : (fun j => MvPolynomial.eval a (y j)) ≠ 0) :
    MvPolynomial.eval a (polynomialKernelNorm y) ≠ 0 := by
  rw [polynomialKernelNorm, map_sum]
  simp only [map_pow]
  exact sum_sq_ne_zero_of_ne_zero
    (fun j => MvPolynomial.eval a (y j)) hy

theorem exists_normalized_anchor_coordinate
    {F : Type u} [Field F] [Infinite F]
    {σ : Type v} {ι : Type w} [Fintype σ]
    (pivot : σ) (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) (hy0 : y ≠ 0) :
    ∃ a : σ → F, a pivot = 1 ∧
      ∃ j : ι, a pivot * MvPolynomial.eval a (y j) ≠ 0 := by
  obtain ⟨a, hap, hay⟩ :=
    exists_normalized_nonvanishing_anchor pivot d y hy hy0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hay
  refine ⟨a, hap, j, ?_⟩
  simpa [hap] using hj

end MatrixSubspace

