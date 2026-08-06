import Mathlib.RingTheory.Localization.LocalizationLocalization

set_option autoImplicit false

namespace LocalizationFractionField

noncomputable def atPrimeToFractionField
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : Localization.AtPrime p →+* K :=
  IsLocalization.lift fun y : p.primeCompl ↦ by
    rw [isUnit_iff_ne_zero]
    intro hy
    apply y.2
    have hy' : algebraMap R K (y.1 : R) = 0 := by
      exact hy
    have hy0 : (y.1 : R) = 0 :=
      IsFractionRing.injective R K (by simpa using hy')
    simpa [hy0]

@[simp]
theorem atPrimeToFractionField_comp
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] :
    (atPrimeToFractionField R K p).comp
        (algebraMap R (Localization.AtPrime p)) =
      algebraMap R K := by
  unfold atPrimeToFractionField
  exact IsLocalization.lift_comp _

@[implicit_reducible]
noncomputable def atPrimeFractionAlgebra
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  (atPrimeToFractionField R K p).toAlgebra

@[implicit_reducible]
noncomputable def atPrimeFractionScalarTower
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) K :=
      atPrimeFractionAlgebra R K p
    IsScalarTower R (Localization.AtPrime p) K := by
  letI : Algebra (Localization.AtPrime p) K :=
    atPrimeFractionAlgebra R K p
  apply IsScalarTower.of_algebraMap_eq
  intro r
  exact (DFunLike.congr_fun (atPrimeToFractionField_comp R K p) r).symm

@[implicit_reducible]
noncomputable def atPrimeFractionIsFractionRing
    (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] :
    letI : Algebra (Localization.AtPrime p) K :=
      atPrimeFractionAlgebra R K p
    letI : IsScalarTower R (Localization.AtPrime p) K :=
      atPrimeFractionScalarTower R K p
    IsFractionRing (Localization.AtPrime p) K := by
  letI : Algebra (Localization.AtPrime p) K :=
    atPrimeFractionAlgebra R K p
  letI : IsScalarTower R (Localization.AtPrime p) K :=
    atPrimeFractionScalarTower R K p
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    p.primeCompl (Localization.AtPrime p) K

end LocalizationFractionField

