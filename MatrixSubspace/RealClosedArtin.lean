import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MatrixSubspace.RealClosed

set_option autoImplicit false

open Module

namespace MatrixSubspace

lemma finrank_local_eq_length_mul_finrank_residue
    (F B : Type*) [Field F] [CommRing B] [IsLocalRing B]
    [Algebra F B] [Module.Finite F B] :
    Module.finrank F B =
      (Module.length B B).toNat *
        Module.finrank F (IsLocalRing.ResidueField B) := by
  have h := IsLocalRing.length_restrictScalars F B B
  rw [Module.length_eq_finrank F B,
    Module.length_eq_finrank (IsLocalRing.ResidueField F)
      (IsLocalRing.ResidueField B)] at h
  have hbase : Module.finrank F (IsLocalRing.ResidueField F) = 1 := by
    rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
    constructor
    · rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.ker_residue]
      exact IsLocalRing.maximalIdeal_eq_bot
    · exact IsLocalRing.residue_surjective
  have htower := Module.finrank_mul_finrank F (IsLocalRing.ResidueField F)
    (IsLocalRing.ResidueField B)
  rw [hbase, one_mul] at htower
  rw [← htower]
  simpa using congr_arg ENat.toNat h

theorem exists_common_quadratic_zero_of_odd_extension
    (F L σ ι : Type*) [Field F] [IsRealClosed F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → L) (hy : y ≠ 0)
    (hquad : ∀ i : σ,
      dotProduct y (Matrix.mulVec ((B i).map (algebraMap F L)) y) = 0)
    (hodd : Odd (Module.finrank F L)) :
    ∃ z : ι → F, z ≠ 0 ∧
      ∀ i : σ, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  have hone : Module.finrank F L = 1 :=
    finrank_eq_one_of_odd_of_isRealClosed F L hodd
  have hbij : Function.Bijective (algebraMap F L) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone
  let e : F ≃ₐ[F] L := AlgEquiv.ofBijective (Algebra.ofId F L) hbij
  let z : ι → F := fun k ↦ e.symm (y k)
  have hz : z ≠ 0 := by
    intro hzero
    apply hy
    funext k
    have hk : z k = 0 := congrFun hzero k
    have h := congrArg e hk
    simpa [z] using h
  refine ⟨z, hz, ?_⟩
  intro i
  have h := congrArg e.symm (hquad i)
  simpa [z, dotProduct, Matrix.mulVec, map_sum] using h

theorem exists_algHom_to_realClosed_of_odd_finrank
    (F A : Type*) [Field F] [IsRealClosed F] [CommRing A] [Algebra F A]
    [FiniteDimensional F A] (hodd : Odd (Module.finrank F A)) :
    Nonempty (A →ₐ[F] F) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite F A
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  have hsum := IsArtinianRing.finrank_eq_sum_primeSpectrum A F
  have hex : ∃ p : PrimeSpectrum A,
      Odd (Module.finrank F (Localization.AtPrime p.asIdeal)) := by
    by_contra hn
    push Not at hn
    have heven : Even (∑ p : PrimeSpectrum A,
        Module.finrank F (Localization.AtPrime p.asIdeal)) := by
      exact Finset.even_sum _ fun p _ ↦ Nat.not_odd_iff_even.mp (hn p)
    exact (Nat.not_even_iff_odd.mpr hodd) (hsum.symm ▸ heven)
  obtain ⟨p, hpodd⟩ := hex
  let B := Localization.AtPrime p.asIdeal
  letI : Module.Finite F B :=
    Module.Finite.of_surjective (Algebra.algHom F A B).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl B)
  have hfactor : Module.finrank F B =
      (Module.length B B).toNat * Module.finrank F p.asIdeal.ResidueField := by
    exact finrank_local_eq_length_mul_finrank_residue F B
  have hresodd : Odd (Module.finrank F p.asIdeal.ResidueField) := by
    rw [hfactor, Nat.odd_mul] at hpodd
    exact hpodd.2
  letI : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
  letI : Module.Finite F p.asIdeal.ResidueField :=
    Module.Finite.trans (R := F) A p.asIdeal.ResidueField
  have hresone : Module.finrank F p.asIdeal.ResidueField = 1 :=
    finrank_eq_one_of_odd_of_isRealClosed F p.asIdeal.ResidueField hresodd
  have hbij : Function.Bijective
      (algebraMap F p.asIdeal.ResidueField) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hresone
  let e : F ≃ₐ[F] p.asIdeal.ResidueField :=
    AlgEquiv.ofBijective (Algebra.ofId F p.asIdeal.ResidueField) hbij
  exact ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom F A p.asIdeal.ResidueField)⟩

open scoped BigOperators

theorem exists_common_quadratic_zero_of_odd_unimodular_artin_certificate
    (F A σ ι : Type*) [Field F] [IsRealClosed F] [CommRing A] [Algebra F A]
    [FiniteDimensional F A] [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → A)
    (hnorm : ∃ c : ι → A, dotProduct c y = 1)
    (hquad : ∀ i : σ,
      dotProduct y (Matrix.mulVec ((B i).map (algebraMap F A)) y) = 0)
    (hodd : Odd (Module.finrank F A)) :
    ∃ z : ι → F, z ≠ 0 ∧
      ∀ i : σ, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  obtain ⟨φ⟩ := exists_algHom_to_realClosed_of_odd_finrank F A hodd
  let z : ι → F := fun k ↦ φ (y k)
  have hz : z ≠ 0 := by
    obtain ⟨c, hc⟩ := hnorm
    intro hzero
    have h := congrArg φ hc
    have hzcoord : ∀ k, φ (y k) = 0 := by
      intro k
      exact congrFun hzero k
    simp only [dotProduct, map_sum, map_mul, map_one] at h
    rw [Finset.sum_eq_zero] at h
    · exact one_ne_zero h.symm
    · intro k _
      rw [hzcoord k, mul_zero]
  refine ⟨z, hz, ?_⟩
  intro i
  have h := congrArg φ (hquad i)
  simpa [z, dotProduct, Matrix.mulVec, map_sum] using h

theorem exists_common_quadratic_zero_of_odd_artin_certificate
    (F A σ ι : Type*) [Field F] [IsRealClosed F] [CommRing A] [Algebra F A]
    [FiniteDimensional F A] [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → A) (j : ι)
    (hnorm : y j = 1)
    (hquad : ∀ i : σ,
      dotProduct y (Matrix.mulVec ((B i).map (algebraMap F A)) y) = 0)
    (hodd : Odd (Module.finrank F A)) :
    ∃ z : ι → F, z ≠ 0 ∧
      ∀ i : σ, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  obtain ⟨φ⟩ := exists_algHom_to_realClosed_of_odd_finrank F A hodd
  let z : ι → F := fun k ↦ φ (y k)
  have hzj : z j = 1 := by simp [z, hnorm]
  have hz : z ≠ 0 := by
    intro hzero
    have : z j = 0 := congrFun hzero j
    exact one_ne_zero (hzj.symm.trans this)
  refine ⟨z, hz, ?_⟩
  intro i
  have h := congrArg φ (hquad i)
  simpa [z, dotProduct, Matrix.mulVec, map_sum] using h

end MatrixSubspace
