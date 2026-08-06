import MatrixSubspace.RealClosedArtin
import Mathlib.RingTheory.RamificationInertia.Basic

set_option autoImplicit false

open Module

namespace MatrixSubspace

universe u v

theorem odd_finrank_of_unique_simple_real_point
    (F A : Type*) [Field F] [IsRealClosed F] [CommRing A] [Algebra F A]
    [FiniteDimensional F A]
    (φ : A →ₐ[F] F) (p₀ : PrimeSpectrum A)
    (hp₀ker : p₀.asIdeal = RingHom.ker φ)
    (hunique : ∀ ψ : A →ₐ[F] F, ψ = φ)
    (hsimple : Module.finrank F
      (Localization.AtPrime p₀.asIdeal) = 1) :
    Odd (Module.finrank F A) := by
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite F A
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  have hp₀ : Module.finrank F (Localization.AtPrime p₀.asIdeal) = 1 := by
    exact hsimple
  have heven_other : ∀ p : PrimeSpectrum A, p ≠ p₀ →
      Even (Module.finrank F (Localization.AtPrime p.asIdeal)) := by
    intro p hp
    letI : p.asIdeal.IsMaximal :=
      IsArtinianRing.isMaximal_of_isPrime p.asIdeal
    letI : Module.Finite F p.asIdeal.ResidueField :=
      Module.Finite.trans (R := F) A p.asIdeal.ResidueField
    let B := Localization.AtPrime p.asIdeal
    letI : Module.Finite F B :=
      Module.Finite.of_surjective (Algebra.algHom F A B).toLinearMap
        (IsArtinianRing.localization_surjective p.asIdeal.primeCompl B)
    have hfactor : Module.finrank F (Localization.AtPrime p.asIdeal) =
        (Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal)).toNat *
          Module.finrank F p.asIdeal.ResidueField := by
      exact finrank_local_eq_length_mul_finrank_residue F
        (Localization.AtPrime p.asIdeal)
    have hres_even : Even (Module.finrank F p.asIdeal.ResidueField) := by
      by_contra hneven
      have hres_odd : Odd (Module.finrank F p.asIdeal.ResidueField) :=
        Nat.not_even_iff_odd.mp hneven
      have hres_one : Module.finrank F p.asIdeal.ResidueField = 1 :=
        finrank_eq_one_of_odd_of_isRealClosed F p.asIdeal.ResidueField hres_odd
      have hbij : Function.Bijective
          (algebraMap F p.asIdeal.ResidueField) :=
        Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hres_one
      let e : F ≃ₐ[F] p.asIdeal.ResidueField :=
        AlgEquiv.ofBijective (Algebra.ofId F p.asIdeal.ResidueField) hbij
      let ψ : A →ₐ[F] F :=
        e.symm.toAlgHom.comp
          (IsScalarTower.toAlgHom F A p.asIdeal.ResidueField)
      have hkerψ : RingHom.ker ψ = p.asIdeal := by
        ext x
        change e.symm (algebraMap A p.asIdeal.ResidueField x) = 0 ↔
          x ∈ p.asIdeal
        constructor
        · intro hx
          apply Ideal.algebraMap_residueField_eq_zero.mp
          apply e.symm.injective
          simpa using hx
        · intro hx
          rw [Ideal.algebraMap_residueField_eq_zero.mpr hx, map_zero]
      apply hp
      apply PrimeSpectrum.ext
      rw [← hkerψ, hunique ψ, hp₀ker]
    obtain ⟨k, hk⟩ := hres_even
    rw [hfactor, hk]
    exact ⟨(Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal)).toNat * k, by simp [mul_add]⟩
  have hsum := IsArtinianRing.finrank_eq_sum_primeSpectrum A F
  have herase : Even (∑ p ∈ (Finset.univ.erase p₀),
      Module.finrank F (Localization.AtPrime p.asIdeal)) := by
    exact Finset.even_sum _ fun p hpmem ↦
      heven_other p (Finset.ne_of_mem_erase hpmem)
  obtain ⟨k, hk⟩ := herase
  have hdecomp := Finset.sum_erase_add (Finset.univ : Finset (PrimeSpectrum A))
    (fun p ↦ Module.finrank F (Localization.AtPrime p.asIdeal))
    (Finset.mem_univ p₀)
  rw [hp₀] at hdecomp
  rw [hsum, ← hdecomp, hk]
  exact ⟨k, by omega⟩

theorem odd_finrank_of_unique_simple_real_fiber
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] [IsRealClosed p.ResidueField]
    (φ : p.Fiber S →ₐ[p.ResidueField] p.ResidueField)
    (p₀ : PrimeSpectrum (p.Fiber S))
    (hp₀ker : p₀.asIdeal = RingHom.ker φ)
    (hunique : ∀ ψ : p.Fiber S →ₐ[p.ResidueField] p.ResidueField, ψ = φ)
    (hsimple : Module.finrank p.ResidueField
      (Localization.AtPrime p₀.asIdeal) = 1) :
    Odd (Module.finrank R S) := by
  have hodd : Odd (Module.finrank p.ResidueField (p.Fiber S)) :=
    odd_finrank_of_unique_simple_real_point p.ResidueField (p.Fiber S)
      φ p₀ hp₀ker hunique hsimple
  rwa [p.finrank_fiber_eq_finrank] at hodd

theorem exists_algHom_of_unique_simple_real_fiber_pair
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime]
    [IsRealClosed p.ResidueField] [IsRealClosed q.ResidueField]
    (φ : p.Fiber S →ₐ[p.ResidueField] p.ResidueField)
    (p₀ : PrimeSpectrum (p.Fiber S))
    (hp₀ker : p₀.asIdeal = RingHom.ker φ)
    (hunique : ∀ ψ : p.Fiber S →ₐ[p.ResidueField] p.ResidueField, ψ = φ)
    (hsimple : Module.finrank p.ResidueField
      (Localization.AtPrime p₀.asIdeal) = 1) :
    Nonempty (q.Fiber S →ₐ[q.ResidueField] q.ResidueField) := by
  have hodd_rank : Odd (Module.finrank R S) :=
    odd_finrank_of_unique_simple_real_fiber R S p φ p₀ hp₀ker hunique hsimple
  have hodd_target : Odd
      (Module.finrank q.ResidueField (q.Fiber S)) := by
    rwa [q.finrank_fiber_eq_finrank]
  exact exists_algHom_to_realClosed_of_odd_finrank
    q.ResidueField (q.Fiber S) hodd_target

end MatrixSubspace

