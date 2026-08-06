import MatrixSubspace.RealClosed.NormalizedAnchorDominantComponent
import MatrixSubspace.RealClosed.SegreGraphEvaluation
import MatrixSubspace.RealClosed.KernelAnchorSelection

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

noncomputable def normalizedAnchorGraphLift
    {F : Type u} [Field F] {σ : Type v} :
    MvPolynomial σ (Polynomial F) →ₐ[Polynomial F]
      MvPolynomial (NormalizedAnchorIndex σ) F :=
  MvPolynomial.aeval normalizedAnchorCoord

@[simp]
theorem normalizedAnchorGraphLift_X
    {F : Type u} [Field F] {σ : Type v} (i : σ) :
    normalizedAnchorGraphLift (F := F) (σ := σ) (MvPolynomial.X i) =
      normalizedAnchorCoord i := by
  simp [normalizedAnchorGraphLift]

@[simp]
theorem normalizedAnchorGraphLift_C_X
    {F : Type u} [Field F] {σ : Type v} :
    normalizedAnchorGraphLift (F := F) (σ := σ)
        (MvPolynomial.C Polynomial.X) =
      normalizedAnchorParameter := by
  simp [normalizedAnchorGraphLift, normalizedAnchor_algebraMap_X]

@[simp]
theorem normalizedAnchorGraphLift_C_C
    {F : Type u} [Field F] {σ : Type v} (c : F) :
    normalizedAnchorGraphLift (F := F) (σ := σ)
      (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
  simp [normalizedAnchorGraphLift]

theorem normalizedAnchorGraphLift_map
    {F : Type u} [Field F] {σ : Type v} (p : MvPolynomial σ F) :
    normalizedAnchorGraphLift (F := F) (σ := σ)
        (MvPolynomial.map (algebraMap F (Polynomial F)) p) =
      normalizedAnchorLift p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [normalizedAnchorLift]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      change MvPolynomial.rename (fun i => some (some i)) p +
        MvPolynomial.rename (fun i => some (some i)) q =
        MvPolynomial.rename (fun i => some (some i)) (p + q)
      rw [map_add]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X,
        normalizedAnchorGraphLift_X]
      rw [hp]
      change MvPolynomial.rename (fun i => some (some i)) p *
        MvPolynomial.X (some (some i)) =
        MvPolynomial.rename (fun i => some (some i))
          (p * MvPolynomial.X i)
      rw [map_mul, MvPolynomial.rename_X]

theorem normalizedAnchorGraphLift_parameterNorm
    {F : Type u} [Field F] {σ : Type v} [Fintype σ] :
    normalizedAnchorGraphLift (F := F) (σ := σ) graphParameterNorm =
      normalizedAnchorNorm := by
  classical
  simp [graphParameterNorm, normalizedAnchorNorm]

theorem normalizedAnchorGraphLift_parameterDot
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) :
    normalizedAnchorGraphLift (F := F) (σ := σ) (graphParameterDot a) =
      normalizedAnchorDot a := by
  classical
  simp [graphParameterDot, normalizedAnchorDot]

theorem normalizedAnchorGraphLift_parameterResidual
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (i : σ) :
    normalizedAnchorGraphLift (F := F) (σ := σ)
        (graphParameterResidual a i) =
      normalizedAnchorResidual a i := by
  simp [graphParameterResidual, normalizedAnchorResidual,
    normalizedAnchorGraphLift_parameterNorm,
    normalizedAnchorGraphLift_parameterDot]

theorem normalizedAnchorGraphLift_kernelNorm
    {F : Type u} [Field F] {σ : Type v} {ι : Type w} [Fintype ι]
    (y : ι → MvPolynomial σ F) :
    normalizedAnchorGraphLift (F := F) (σ := σ) (graphKernelNorm y) =
      normalizedAnchorLift (polynomialKernelNorm y) := by
  classical
  simp only [graphKernelNorm, graphKernelValue, polynomialKernelNorm,
    map_sum, map_pow]
  change (∑ x, normalizedAnchorGraphLift
      (MvPolynomial.map (algebraMap F (Polynomial F)) (y x)) ^ 2) =
    MvPolynomial.rename (fun i => some (some i)) (∑ j, y j ^ 2)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [normalizedAnchorGraphLift_map]
  change MvPolynomial.rename (fun i => some (some i)) (y j) ^ 2 =
    MvPolynomial.rename (fun i => some (some i)) ((y j) ^ 2)
  rw [map_pow]

noncomputable def normalizedSegreGraphTarget
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F) (i : σ) :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  normalizedAnchorGraphLift
    (graphParameterNorm * graphMatrixQuadratic (B i) y)

theorem normalizedAnchorGraphLift_homotopy
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (a : σ → F) (i : σ) :
    normalizedAnchorGraphLift (F := F) (σ := σ)
        (MvPolynomial.aeval (segreGraphCoordinate y)
          (segreGraphHomotopyQuadratic B a i)) =
      normalizedAnchorHomotopy a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) i := by
  rw [aeval_segreGraphHomotopyQuadratic]
  simp only [map_add, map_mul, normalizedAnchorGraphLift_C_X,
    normalizedAnchorGraphLift_kernelNorm,
    normalizedAnchorGraphLift_parameterResidual]
  have hsub : normalizedAnchorGraphLift (F := F) (σ := σ)
      (MvPolynomial.C (1 - Polynomial.X)) =
      1 - normalizedAnchorParameter := by
    simp [normalizedAnchorGraphLift, normalizedAnchor_algebraMap_X]
  rw [hsub]
  simp [normalizedAnchorHomotopy, normalizedSegreGraphTarget]
  ring

theorem normalizedSegreGraphTarget_euler
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (a : σ → F)
    (heuler : (∑ i : σ, MvPolynomial.X i *
      MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i)) = 0) :
    (∑ i : σ, normalizedAnchorCoord i *
      normalizedAnchorHomotopy a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) i) = 0 := by
  have h := congrArg
    (normalizedAnchorGraphLift (F := F) (σ := σ)) heuler
  simpa only [map_sum, map_mul, map_zero,
    normalizedAnchorGraphLift_X,
    normalizedAnchorGraphLift_homotopy] using h

theorem normalizedAnchorGraphLift_segreMinor
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (y : ι → MvPolynomial σ F) (b c : σ) (j k : ι) :
    normalizedAnchorGraphLift (F := F) (σ := σ)
      (MvPolynomial.aeval (segreGraphCoordinate y)
        (segreMinorQuadratic (F := F) b c j k)) = 0 := by
  rw [segreMinorQuadratic_aeval_coordinate, map_zero]

end MatrixSubspace

