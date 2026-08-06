import MatrixSubspace.RealClosed.UniversalPolynomialKernel
import MatrixSubspace.RealClosed.SegreGraphEvaluation

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem map_matrixQuadratic_eq_graphMatrixQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w} [Fintype ι]
    (B : Matrix ι ι F) (y : ι → MvPolynomial σ F) :
    MvPolynomial.map (algebraMap F (Polynomial F))
        (dotProduct y (Matrix.mulVec (B.map MvPolynomial.C) y)) =
      graphMatrixQuadratic B y := by
  classical
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul,
    Matrix.map_apply, MvPolynomial.map_C, graphMatrixQuadratic,
    graphKernelValue]
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  have hc : algebraMap F (Polynomial F) (B row col) =
      Polynomial.C (B row col) := rfl
  rw [hc]
  ring

theorem universal_polynomial_kernel_graph_relation
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (hy : Matrix.mulVec (universalMatrix B) y = 0) :
    (∑ i : σ, MvPolynomial.X i * graphMatrixQuadratic (B i) y) = 0 := by
  have h := universal_polynomial_kernel_relation B y hy
  have hm := congrArg (MvPolynomial.map (algebraMap F (Polynomial F))) h
  simp only [map_sum, map_mul, map_zero, MvPolynomial.map_X,
    map_matrixQuadratic_eq_graphMatrixQuadratic] at hm
  exact hm

theorem universal_polynomial_kernel_segre_homotopy_euler
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι] [DecidableEq ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (hy : Matrix.mulVec (universalMatrix B) y = 0) (a : σ → F) :
    (∑ i : σ, MvPolynomial.X i *
      MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i)) = 0 := by
  exact aeval_segreGraphHomotopy_euler y B a
    (universal_polynomial_kernel_graph_relation B y hy)

end MatrixSubspace

