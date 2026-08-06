import MatrixSubspace.RealClosed.SegreGraphGradedMap
import MatrixSubspace.RealClosed.SegreRankOneExtraction

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

attribute [local instance] MvPolynomial.weightedGradedAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

theorem matrixQuadraticValue_eq_dotProduct
    {F : Type u} [Field F] {ι : Type v} [Fintype ι]
    (B : Matrix ι ι F) (z : ι → F) :
    matrixQuadraticValue B z = dotProduct z (Matrix.mulVec B z) := by
  classical
  simp only [matrixQuadraticValue, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem exists_common_quadratic_zero_of_target_specialization
    {F : Type u} [Field F] [IsSemireal F]
    {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d)
    (B : σ → Matrix ι ι F) (a : σ → F)
    (φ : MvPolynomial (σ × ι) (Polynomial F) →+* F)
    (hconstant : ∀ c : F,
      φ (MvPolynomial.C (Polynomial.C c)) = c)
    (hparameter : φ (MvPolynomial.C Polynomial.X) = 0)
    (hkill : (segreGraphHomotopyIdeal d y hy B a).toIdeal ≤
      RingHom.ker φ)
    (hnonzero : ∃ v : σ × ι, φ (MvPolynomial.X v) ≠ 0) :
    ∃ z : ι → F, z ≠ 0 ∧
      ∀ i : σ, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  let Y : σ → ι → F := fun b j => φ (MvPolynomial.X (b, j))
  have hY : Y ≠ 0 := by
    obtain ⟨⟨b, j⟩, hb⟩ := hnonzero
    intro hzero
    exact hb (congrFun (congrFun hzero b) j)
  have hminor : SegreMinorRelations Y := by
    intro b c j k
    have hmem := segreMinorQuadratic_mem_homotopyIdeal
      d y hy B a b c j k
    have hzero := RingHom.mem_ker.mp (hkill hmem)
    simpa only [segreMinorQuadratic, map_sub, map_mul,
      MvPolynomial.aeval_X, Y, sub_eq_zero] using hzero
  have htarget : ∀ i : σ,
      (∑ b : σ, ∑ j : ι, ∑ k : ι,
        B i j k * Y b j * Y b k) = 0 := by
    intro i
    have hmem := segreGraphHomotopyQuadratic_mem_homotopyIdeal
      d y hy B a i
    have hhomotopy := RingHom.mem_ker.mp (hkill hmem)
    have hzero := map_segreTargetQuadratic_eq_zero_of_homotopy
      φ B a i hparameter hhomotopy
    simpa only [segreTargetQuadratic, map_sum, map_mul,
      MvPolynomial.aeval_X, hconstant, Y, mul_assoc] using hzero
  obtain ⟨z, hz, hq⟩ :=
    exists_common_quadratic_zero_of_segre_target B Y hY hminor htarget
  refine ⟨z, hz, ?_⟩
  intro i
  rw [← matrixQuadraticValue_eq_dotProduct]
  exact hq i

end MatrixSubspace

