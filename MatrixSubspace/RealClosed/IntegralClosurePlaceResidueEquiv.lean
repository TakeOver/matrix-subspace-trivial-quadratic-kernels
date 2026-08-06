import MatrixSubspace.RealClosed.IntegralClosurePlaceSpecialization
import MatrixSubspace.RealClosed.PlaceResidueEquiv

set_option autoImplicit false

open Polynomial
open WithZero Multiplicative IsDedekindDomain

namespace MatrixSubspace

noncomputable def valuationSubringRingEquivOfEq
    {L : Type*} [Field L] (A B : ValuationSubring L) (h : A = B) :
    A ≃+* B := by
  subst B
  exact RingEquiv.refl A

noncomputable def integralClosurePointPlaceValuationResidueEquiv
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    IsLocalRing.ResidueField
      (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring ≃+* F := by
  let S := integralClosure F[X] L
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  letI : IsDedekindDomain S :=
    IsIntegralClosure.isDedekindDomain F[X] K L S
  letI : IsFractionRing S L :=
    IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L S
  let q : HeightOneSpectrum S :=
    ⟨RingHom.ker place.toRingHom, RingHom.ker_isPrime place.toRingHom,
      place.kernel_ne_bot⟩
  letI : q.asIdeal.IsPrime := q.isPrime
  let V₀ := q.valuationSubringAtPrime L
  let V := (q.valuation L).valuationSubring
  letI : IsLocalization q.asIdeal.primeCompl V₀ := by
    dsimp [V₀]
    exact
      IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
        q
  let eLocal : Localization.AtPrime q.asIdeal ≃+* V₀ :=
    (IsLocalization.algEquiv q.asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) V₀).toRingEquiv
  let eEq : V₀ ≃+* V := valuationSubringRingEquivOfEq V₀ V
    (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring q)
  let eResidue : q.asIdeal.ResidueField ≃+* IsLocalRing.ResidueField V :=
    (IsLocalRing.ResidueField.mapEquiv eLocal).trans
      (IsLocalRing.ResidueField.mapEquiv eEq)
  exact eResidue.symm.trans (place.idealResidueEquiv F S c)

instance integralClosurePointPlaceValuationResidue_isRealClosed
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    IsRealClosed (IsLocalRing.ResidueField
      (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring) :=
  polynomialPoint_isRealClosed_of_ringEquiv
    (integralClosurePointPlaceValuationResidueEquiv F K L c place)


end MatrixSubspace
