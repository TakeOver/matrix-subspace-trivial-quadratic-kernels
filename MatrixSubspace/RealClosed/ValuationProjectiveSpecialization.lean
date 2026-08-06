import MatrixSubspace.RealClosed.HomogeneousScaling
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w x

theorem valuation_rescale_and_specialize_homogeneous_equations
    (L Gamma iota epsilon : Type*) [Field L]
    [LinearOrderedCommGroupWithZero Gamma]
    [Fintype iota] [Nonempty iota]
    (val : Valuation L Gamma)
    (p : epsilon → MvPolynomial iota val.valuationSubring)
    (degree : epsilon → ℕ)
    (hp : ∀ e, (p e).IsHomogeneous (degree e))
    (y : iota → L) (hy : y ≠ 0)
    (heq : ∀ e, MvPolynomial.eval₂
      (algebraMap val.valuationSubring L) y (p e) = 0) :
    ∃ (j : iota) (x : iota → val.valuationSubring)
      (z : iota → IsLocalRing.ResidueField val.valuationSubring),
      y j ≠ 0 ∧
      (∀ i, (x i : L) = y i / y j) ∧
      (∀ i, z i = IsLocalRing.residue val.valuationSubring (x i)) ∧
      z ≠ 0 ∧
      ∀ e, MvPolynomial.eval₂
        (algebraMap val.valuationSubring
          (IsLocalRing.ResidueField val.valuationSubring)) z (p e) = 0 := by
  classical
  obtain ⟨j, -, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset iota)
    (fun i ↦ val (y i)) Finset.univ_nonempty
  have hex : ∃ k : iota, y k ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hy (funext hn)
  obtain ⟨k, hk⟩ := hex
  have hvk : val (y k) ≠ 0 := (Valuation.ne_zero_iff val).2 hk
  have hvkpos : 0 < val (y k) := pos_iff_ne_zero.mpr hvk
  have hvkle : val (y k) ≤ val (y j) := hjmax k (Finset.mem_univ k)
  have hvjpos : 0 < val (y j) := lt_of_lt_of_le hvkpos hvkle
  have hyj : y j ≠ 0 := (Valuation.ne_zero_iff val).1 (ne_of_gt hvjpos)
  have hratio : ∀ i, val (y i / y j) ≤ 1 := by
    intro i
    rw [Valuation.map_div]
    exact (div_le_one₀ hvjpos).2 (hjmax i (Finset.mem_univ i))
  let x : iota → val.valuationSubring := fun i ↦
    ⟨y i / y j, (Valuation.mem_valuationSubring_iff val _).2 (hratio i)⟩
  let z : iota → IsLocalRing.ResidueField val.valuationSubring := fun i ↦
    IsLocalRing.residue val.valuationSubring (x i)
  have hxj : x j = 1 := by
    apply Subtype.ext
    simp [x, hyj]
  have hzj : z j = 1 := by
    simp [z, hxj]
  have hz : z ≠ 0 := by
    intro hzero
    have hjzero : z j = 0 := congrFun hzero j
    exact one_ne_zero (hzj.symm.trans hjzero)
  refine ⟨j, x, z, hyj, ?_, ?_, hz, ?_⟩
  · intro i
    rfl
  · intro i
    rfl
  · intro e
    have hscaledL : MvPolynomial.eval₂
        (algebraMap val.valuationSubring L) (fun i ↦ (x i : L)) (p e) = 0 := by
      have hs := mvPolynomial_eval₂_scale_of_isHomogeneous
        (p e) (degree e) (hp e) (algebraMap val.valuationSubring L)
        (y j)⁻¹ y
      rw [show (fun i ↦ (x i : L)) = fun i ↦ (y j)⁻¹ * y i by
        funext i
        simp [x, div_eq_mul_inv, mul_comm]]
      rw [hs, heq e, mul_zero]
    have hscaledV : MvPolynomial.eval₂ (RingHom.id val.valuationSubring) x (p e) = 0 := by
      have hinjective : Function.Injective
          (algebraMap val.valuationSubring L) := by
        intro a b hab
        exact Subtype.ext hab
      apply hinjective
      rw [map_zero]
      change (algebraMap val.valuationSubring L)
        ((MvPolynomial.eval₂Hom (RingHom.id val.valuationSubring) x) (p e)) = 0
      rw [MvPolynomial.map_eval₂Hom]
      simpa using hscaledL
    calc
      MvPolynomial.eval₂
          (algebraMap val.valuationSubring
            (IsLocalRing.ResidueField val.valuationSubring)) z (p e) =
          IsLocalRing.residue val.valuationSubring
            (MvPolynomial.eval₂ (RingHom.id val.valuationSubring) x (p e)) := by
        rw [IsLocalRing.ResidueField.algebraMap_eq]
        simpa [z] using (MvPolynomial.map_eval₂Hom
          (RingHom.id val.valuationSubring) x
          (IsLocalRing.residue val.valuationSubring) (p e)).symm
      _ = 0 := by rw [hscaledV, map_zero]

theorem valuation_rescale_and_specialize_homogeneous_equations_to_field
    (L Gamma iota epsilon F : Type*) [Field L]
    [LinearOrderedCommGroupWithZero Gamma] [Field F]
    [Fintype iota] [Nonempty iota]
    (val : Valuation L Gamma)
    (specialize : val.valuationSubring →+* F)
    (p : epsilon → MvPolynomial iota val.valuationSubring)
    (degree : epsilon → ℕ)
    (hp : ∀ e, (p e).IsHomogeneous (degree e))
    (y : iota → L) (hy : y ≠ 0)
    (heq : ∀ e, MvPolynomial.eval₂
      (algebraMap val.valuationSubring L) y (p e) = 0) :
    ∃ (j : iota) (x : iota → val.valuationSubring) (z : iota → F),
      y j ≠ 0 ∧
      (∀ i, (x i : L) = y i / y j) ∧
      (∀ i, z i = specialize (x i)) ∧
      z ≠ 0 ∧
      ∀ e, MvPolynomial.eval₂ specialize z (p e) = 0 := by
  classical
  obtain ⟨j, x, -, hyj, hx, -, -, -⟩ :=
    valuation_rescale_and_specialize_homogeneous_equations
      L Gamma iota epsilon val p degree hp y hy heq
  let z : iota → F := fun i ↦ specialize (x i)
  have hxj : x j = 1 := by
    apply Subtype.ext
    rw [hx j]
    simp [hyj]
  have hzj : z j = 1 := by
    simp [z, hxj]
  have hz : z ≠ 0 := by
    intro hzero
    have hjzero : z j = 0 := congrFun hzero j
    exact one_ne_zero (hzj.symm.trans hjzero)
  refine ⟨j, x, z, hyj, hx, fun i ↦ rfl, hz, ?_⟩
  intro e
  have hscaledL : MvPolynomial.eval₂
      (algebraMap val.valuationSubring L) (fun i ↦ (x i : L)) (p e) = 0 := by
    have hs := mvPolynomial_eval₂_scale_of_isHomogeneous
      (p e) (degree e) (hp e) (algebraMap val.valuationSubring L)
      (y j)⁻¹ y
    rw [show (fun i ↦ (x i : L)) = fun i ↦ (y j)⁻¹ * y i by
      funext i
      rw [hx i]
      simp [div_eq_mul_inv, mul_comm]]
    rw [hs, heq e, mul_zero]
  have hscaledV : MvPolynomial.eval₂ (RingHom.id val.valuationSubring) x (p e) = 0 := by
    have hinjective : Function.Injective
        (algebraMap val.valuationSubring L) := by
      intro a b hab
      exact Subtype.ext hab
    apply hinjective
    rw [map_zero]
    change (algebraMap val.valuationSubring L)
      ((MvPolynomial.eval₂Hom (RingHom.id val.valuationSubring) x) (p e)) = 0
    rw [MvPolynomial.map_eval₂Hom]
    simpa using hscaledL
  calc
    MvPolynomial.eval₂ specialize z (p e) =
        specialize (MvPolynomial.eval₂
          (RingHom.id val.valuationSubring) x (p e)) := by
      simpa [z] using (MvPolynomial.map_eval₂Hom
        (RingHom.id val.valuationSubring) x specialize (p e)).symm
    _ = 0 := by rw [hscaledV, map_zero]


end MatrixSubspace
