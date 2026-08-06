import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

set_option autoImplicit false

namespace ValuationCenterLocalLift

noncomputable def atPrimeLift
    (R K : Type*) [CommRing R] [Field K]
    (V : ValuationSubring K)
    (p : Ideal R) [p.IsPrime]
    (g : R →+* V)
    (hp : p = (IsLocalRing.maximalIdeal V).comap g) :
    Localization.AtPrime p →+* V :=
  IsLocalization.lift fun y : p.primeCompl ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hy
    exact y.2 (hp.symm ▸ hy)

@[simp]
theorem atPrimeLift_comp
    (R K : Type*) [CommRing R] [Field K]
    (V : ValuationSubring K)
    (p : Ideal R) [p.IsPrime]
    (g : R →+* V)
    (hp : p = (IsLocalRing.maximalIdeal V).comap g) :
    (atPrimeLift R K V p g hp).comp
      (algebraMap R (Localization.AtPrime p)) = g := by
  exact IsLocalization.lift_comp _

theorem atPrimeLift_isLocalHom
    (R K : Type*) [CommRing R] [Field K]
    (V : ValuationSubring K)
    (p : Ideal R) [p.IsPrime]
    (g : R →+* V)
    (hp : p = (IsLocalRing.maximalIdeal V).comap g) :
    IsLocalHom (atPrimeLift R K V p g hp) := by
  apply ((IsLocalRing.local_hom_TFAE
    (atPrimeLift R K V p g hp)).out 3 0).mp
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  rw [Ideal.map_le_iff_le_comap]
  change p ≤ (IsLocalRing.maximalIdeal V).comap
    ((atPrimeLift R K V p g hp).comp
      (algebraMap R (Localization.AtPrime p)))
  rw [atPrimeLift_comp]
  exact le_of_eq hp

theorem valuation_inclusion_comp_atPrimeLift
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (V : ValuationSubring K)
    (p : Ideal R) [p.IsPrime]
    (g : R →+* V)
    (hp : p = (IsLocalRing.maximalIdeal V).comap g)
    (hg : (algebraMap V K).comp g = algebraMap R K) :
    (algebraMap V K).comp (atPrimeLift R K V p g hp) =
      IsLocalization.lift (M := p.primeCompl)
        (S := Localization.AtPrime p)
        (g := algebraMap R K)
        (fun y ↦ (isUnit_iff_ne_zero).2 <| by
          intro hzero
          apply y.2
          have hy : (y.1 : R) = 0 :=
            (IsFractionRing.injective R K) (by simpa using hzero)
          simpa [hy]) := by
  symm
  apply IsLocalization.lift_unique
  intro r
  rw [RingHom.comp_apply, atPrimeLift, IsLocalization.lift_eq]
  exact congrArg (fun h : R →+* K ↦ h r) hg

end ValuationCenterLocalLift

