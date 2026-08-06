import MatrixSubspace.RealClosed.SegreGraphGradedMap

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

noncomputable def graphParameterNorm
    {F : Type u} [Field F] {σ : Type v} [Fintype σ] :
    MvPolynomial σ (Polynomial F) :=
  ∑ b : σ, MvPolynomial.X b ^ 2

noncomputable def graphParameterDot
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) : MvPolynomial σ (Polynomial F) :=
  ∑ b : σ, MvPolynomial.C (Polynomial.C (a b)) * MvPolynomial.X b

noncomputable def graphParameterResidual
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (i : σ) : MvPolynomial σ (Polynomial F) :=
  MvPolynomial.C (Polynomial.C (a i)) * graphParameterNorm -
    graphParameterDot a * MvPolynomial.X i

noncomputable def graphKernelValue
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (y : ι → MvPolynomial σ F) (j : ι) :
    MvPolynomial σ (Polynomial F) :=
  MvPolynomial.map (algebraMap F (Polynomial F)) (y j)

noncomputable def graphKernelNorm
    {F : Type u} [Field F] {σ : Type v} {ι : Type w} [Fintype ι]
    (y : ι → MvPolynomial σ F) : MvPolynomial σ (Polynomial F) :=
  ∑ j : ι, graphKernelValue y j ^ 2

noncomputable def graphMatrixQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w} [Fintype ι]
    (B : Matrix ι ι F) (y : ι → MvPolynomial σ F) :
    MvPolynomial σ (Polynomial F) :=
  ∑ row : ι, ∑ col : ι,
    MvPolynomial.C (Polynomial.C (B row col)) *
      graphKernelValue y row * graphKernelValue y col

theorem aeval_segreAnchorQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (y : ι → MvPolynomial σ F) (a : σ → F) (i : σ) :
    MvPolynomial.aeval (segreGraphCoordinate y)
        (segreAnchorQuadratic a i) =
      graphKernelNorm y * graphParameterResidual a i := by
  classical
  simp only [segreAnchorQuadratic, map_sub, map_mul, map_sum,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, segreGraphCoordinate]
  have hnorm :
      (∑ b : σ, ∑ j : ι,
        (MvPolynomial.X b * graphKernelValue y j) *
          (MvPolynomial.X b * graphKernelValue y j)) =
        graphParameterNorm * graphKernelNorm y := by
    simp only [graphParameterNorm, graphKernelNorm]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcross :
      (∑ b : σ, ∑ j : ι,
        MvPolynomial.C (Polynomial.C (a b)) *
          ((MvPolynomial.X b * graphKernelValue y j) *
            (MvPolynomial.X i * graphKernelValue y j))) =
        graphKernelNorm y * graphParameterDot a * MvPolynomial.X i := by
    calc
      (∑ b : σ, ∑ j : ι,
          MvPolynomial.C (Polynomial.C (a b)) *
            ((MvPolynomial.X b * graphKernelValue y j) *
              (MvPolynomial.X i * graphKernelValue y j))) =
          ∑ b : σ, graphKernelNorm y *
            (MvPolynomial.C (Polynomial.C (a b)) * MvPolynomial.X b) *
              MvPolynomial.X i := by
        apply Finset.sum_congr rfl
        intro b _
        rw [graphKernelNorm, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = graphKernelNorm y * graphParameterDot a * MvPolynomial.X i := by
        rw [graphParameterDot, Finset.mul_sum, Finset.sum_mul]
  change MvPolynomial.C (Polynomial.C (a i)) *
        (∑ b : σ, ∑ j : ι,
          (MvPolynomial.X b * graphKernelValue y j) *
            (MvPolynomial.X b * graphKernelValue y j)) -
      (∑ b : σ, ∑ j : ι,
        MvPolynomial.C (Polynomial.C (a b)) *
          ((MvPolynomial.X b * graphKernelValue y j) *
            (MvPolynomial.X i * graphKernelValue y j))) =
    graphKernelNorm y * graphParameterResidual a i
  rw [hnorm, hcross]
  simp only [graphParameterResidual]
  ring

theorem aeval_segreTargetQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (y : ι → MvPolynomial σ F) (B : σ → Matrix ι ι F) (i : σ) :
    MvPolynomial.aeval (segreGraphCoordinate y)
        (segreTargetQuadratic B i) =
      graphParameterNorm * graphMatrixQuadratic (B i) y := by
  classical
  simp only [segreTargetQuadratic, map_sum, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, segreGraphCoordinate,
    graphKernelValue, graphParameterNorm, graphMatrixQuadratic]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  ring

theorem aeval_segreGraphHomotopyQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (y : ι → MvPolynomial σ F) (B : σ → Matrix ι ι F)
    (a : σ → F) (i : σ) :
    MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i) =
      MvPolynomial.C Polynomial.X *
          (graphKernelNorm y * graphParameterResidual a i) +
        MvPolynomial.C (1 - Polynomial.X) *
          (graphParameterNorm * graphMatrixQuadratic (B i) y) := by
  rw [segreGraphHomotopyQuadratic, map_add, map_mul, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,
    aeval_segreAnchorQuadratic, aeval_segreTargetQuadratic]

theorem graphParameterResidual_euler
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) :
    (∑ i : σ, MvPolynomial.X i * graphParameterResidual a i) = 0 := by
  classical
  have hleft :
      (∑ i : σ, MvPolynomial.X i *
        (MvPolynomial.C (Polynomial.C (a i)) * graphParameterNorm)) =
        graphParameterDot a * graphParameterNorm := by
    rw [graphParameterDot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright :
      (∑ i : σ, MvPolynomial.X i *
        (graphParameterDot a * MvPolynomial.X i)) =
        graphParameterDot a * graphParameterNorm := by
    rw [graphParameterNorm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [graphParameterResidual, mul_sub, Finset.sum_sub_distrib]
  rw [hleft, hright, sub_self]

theorem aeval_segreGraphHomotopy_euler
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (y : ι → MvPolynomial σ F) (B : σ → Matrix ι ι F)
    (a : σ → F)
    (hq : (∑ i : σ, MvPolynomial.X i *
      graphMatrixQuadratic (B i) y) = 0) :
    (∑ i : σ, MvPolynomial.X i *
      MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i)) = 0 := by
  classical
  simp_rw [aeval_segreGraphHomotopyQuadratic]
  calc
    (∑ i : σ, MvPolynomial.X i *
      (MvPolynomial.C Polynomial.X *
          (graphKernelNorm y * graphParameterResidual a i) +
        MvPolynomial.C (1 - Polynomial.X) *
          (graphParameterNorm * graphMatrixQuadratic (B i) y))) =
        MvPolynomial.C Polynomial.X * graphKernelNorm y *
            (∑ i : σ, MvPolynomial.X i * graphParameterResidual a i) +
          MvPolynomial.C (1 - Polynomial.X) * graphParameterNorm *
            (∑ i : σ, MvPolynomial.X i *
              graphMatrixQuadratic (B i) y) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [graphParameterResidual_euler, hq]; ring

end MatrixSubspace

