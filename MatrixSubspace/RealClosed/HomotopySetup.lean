import MatrixSubspace.RealClosed.KernelAnchorSelection
import MatrixSubspace.RealClosed.UniversalGraphEuler
import MatrixSubspace.RealClosed

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem exists_realClosed_segre_homotopy_setup
    {F : Type u} [Field F] [IsRealClosed F]
    {σ : Type v} {ι : Type w}
    [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    (B : σ → Matrix ι ι F)
    (hsing : ∀ t : σ → F,
      Matrix.det (∑ i : σ, t i • B i) = 0) :
    ∃ d : ℕ, ∃ y : ι → MvPolynomial σ F,
      ∃ pivot : σ, ∃ a : σ → F,
        y ≠ 0 ∧
        (∀ j, (y j).IsHomogeneous d) ∧
        Matrix.mulVec (universalMatrix B) y = 0 ∧
        a pivot = 1 ∧
        (fun j => MvPolynomial.eval a (y j)) ≠ 0 ∧
        (∃ p : σ × ι,
          a p.1 * MvPolynomial.eval a (y p.2) ≠ 0) ∧
        (∑ i : σ, MvPolynomial.X i * graphMatrixQuadratic (B i) y) = 0 ∧
        (∑ i : σ, MvPolynomial.X i *
          MvPolynomial.aeval (segreGraphCoordinate y)
            (segreGraphHomotopyQuadratic B a i)) = 0 := by
  have hdet : universalDeterminant B = 0 :=
    (universalDeterminant_eq_zero_iff B).2 hsing
  obtain ⟨d, y, hy0, hyhom, hyker⟩ :=
    exists_homogeneous_universal_polynomial_kernel B hdet
  let pivot : σ := Classical.choice inferInstance
  obtain ⟨a, hap, hay⟩ :=
    exists_normalized_nonvanishing_anchor pivot d y hyhom hy0
  have hcoord : ∃ p : σ × ι,
      a p.1 * MvPolynomial.eval a (y p.2) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hay
    refine ⟨(pivot, j), ?_⟩
    change a pivot * MvPolynomial.eval a (y j) ≠ 0
    simpa [hap] using hj
  have hq := universal_polynomial_kernel_graph_relation B y hyker
  have heuler := universal_polynomial_kernel_segre_homotopy_euler
    B y hyker a
  exact ⟨d, y, pivot, a, hy0, hyhom, hyker, hap, hay,
    hcoord, hq, heuler⟩

end MatrixSubspace

