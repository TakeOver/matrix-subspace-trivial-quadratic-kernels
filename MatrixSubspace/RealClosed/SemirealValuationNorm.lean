import MatrixSubspace.RealClosed.SegreRankOneExtraction
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

set_option autoImplicit false

namespace MatrixSubspace

theorem dotProduct_self_isUnit_of_residue_ne_zero
    (R : Type*) [CommRing R] [IsLocalRing R]
    {iota : Type*} [Fintype iota]
    [IsSemireal (IsLocalRing.ResidueField R)]
    (x : iota → R)
    (hx : (fun i ↦ IsLocalRing.residue R (x i)) ≠ 0) :
    IsUnit (dotProduct x x) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have h : dotProduct
      (fun i ↦ IsLocalRing.residue R (x i))
      (fun i ↦ IsLocalRing.residue R (x i)) ≠ 0 := by
    simpa [dotProduct, pow_two] using
      (sum_sq_ne_zero_of_ne_zero
        (fun i ↦ IsLocalRing.residue R (x i)) hx)
  simpa [dotProduct] using h

noncomputable def divideByUnit
    (R : Type*) [CommRing R] (a b : R) (hb : IsUnit b) : R :=
  a * (↑((hb.unit)⁻¹) : R)

theorem map_divideByUnit
    (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    (a b : R) (hb : IsUnit b) :
    algebraMap R K (divideByUnit R a b hb) =
      algebraMap R K a / algebraMap R K b := by
  have hinvprod : b * (↑((hb.unit)⁻¹) : R) = 1 := by
    exact hb.mul_val_inv
  have hmapprod := congrArg (algebraMap R K) hinvprod
  simp only [map_mul, map_one] at hmapprod
  have hbK : algebraMap R K b ≠ 0 :=
    (hb.map (algebraMap R K)).ne_zero
  have hinvmap : algebraMap R K (↑((hb.unit)⁻¹) : R) =
      (algebraMap R K b)⁻¹ := by
    apply mul_left_cancel₀ hbK
    rw [hmapprod, mul_inv_cancel₀ hbK]
  rw [divideByUnit, map_mul, hinvmap, div_eq_mul_inv]

theorem exists_valuationSubring_element_eq_div_of_isUnit
    (L : Type*) [Field L] (V : ValuationSubring L)
    (a b : V) (hb : IsUnit b) :
    ∃ c : V, (c : L) = (a : L) / (b : L) := by
  refine ⟨divideByUnit V a b hb, ?_⟩
  exact map_divideByUnit V L a b hb

end MatrixSubspace

