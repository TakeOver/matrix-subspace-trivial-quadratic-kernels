import MatrixSubspace.RealClosed.IntegralClosurePlaceResidueEquiv

set_option autoImplicit false

open Polynomial
open WithZero Multiplicative IsDedekindDomain

namespace MatrixSubspace

@[simp]
theorem valuationSubringRingEquivOfEq_symm_coe
    {L : Type*} [Field L] (A B : ValuationSubring L) (h : A = B) (x : B) :
    ((valuationSubringRingEquivOfEq A B h).symm x : L) = x := by
  subst B
  rfl

noncomputable def heightOneToAdicValuationSubring
    (S L : Type*) [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (q : HeightOneSpectrum S) : S →+* (q.valuation L).valuationSubring where
  toFun s := ⟨algebraMap S L s, q.valuation_le_one s⟩
  map_one' := Subtype.ext (map_one (algebraMap S L))
  map_mul' s t := Subtype.ext (map_mul (algebraMap S L) s t)
  map_zero' := Subtype.ext (map_zero (algebraMap S L))
  map_add' s t := Subtype.ext (map_add (algebraMap S L) s t)

noncomputable def integralClosurePointPlaceToValuationSubring
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    integralClosure F[X] L →+*
      (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  letI : IsDedekindDomain (integralClosure F[X] L) :=
    IsIntegralClosure.isDedekindDomain F[X] K L (integralClosure F[X] L)
  letI : IsFractionRing (integralClosure F[X] L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L
      (integralClosure F[X] L)
  exact heightOneToAdicValuationSubring (integralClosure F[X] L) L
    ⟨RingHom.ker place.toRingHom, RingHom.ker_isPrime place.toRingHom,
      place.kernel_ne_bot⟩

noncomputable def integralClosurePointPlaceValuationSpecializationHom
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring →+* F := by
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
  let eEq : V₀ ≃+* V := valuationSubringRingEquivOfEq V₀ V
    (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring q)
  let hunit : ∀ y : q.asIdeal.primeCompl,
      IsUnit (place.toRingHom y.1) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro hy
    exact y.2 (RingHom.mem_ker.mpr hy)
  exact (IsLocalization.lift hunit).comp eEq.symm.toRingHom

@[simp]
theorem integralClosurePointPlaceValuationSpecializationHom_algebraMap
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c)
    (s : integralClosure F[X] L) :
    integralClosurePointPlaceValuationSpecializationHom F K L c place
        (integralClosurePointPlaceToValuationSubring F K L c place s) =
      place.toRingHom s := by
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
  let eEq : V₀ ≃+* V := valuationSubringRingEquivOfEq V₀ V
    (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring q)
  let hunit : ∀ y : q.asIdeal.primeCompl,
      IsUnit (place.toRingHom y.1) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro hy
    exact y.2 (RingHom.mem_ker.mpr hy)
  rw [integralClosurePointPlaceToValuationSubring]
  change IsLocalization.lift hunit
      (eEq.symm (heightOneToAdicValuationSubring S L q s)) =
    place.toRingHom s
  have heq : eEq.symm (heightOneToAdicValuationSubring S L q s) =
      algebraMap S V₀ s := by
    apply Subtype.ext
    change (eEq.symm (heightOneToAdicValuationSubring S L q s) : L) =
      algebraMap S L s
    exact valuationSubringRingEquivOfEq_symm_coe V₀ V
      (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring q)
      (heightOneToAdicValuationSubring S L q s)
  rw [heq]
  exact IsLocalization.lift_eq hunit s

noncomputable def integralClosurePointPlacePolynomialToValuationSubring
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    F[X] →+* (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  letI : IsDedekindDomain (integralClosure F[X] L) :=
    IsIntegralClosure.isDedekindDomain F[X] K L (integralClosure F[X] L)
  letI : IsFractionRing (integralClosure F[X] L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L
      (integralClosure F[X] L)
  exact (integralClosurePointPlaceToValuationSubring F K L c place).comp
        (algebraMap F[X] (integralClosure F[X] L))

@[simp]
theorem integralClosurePointPlacePolynomial_specialization
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c)
    (f : F[X]) :
    integralClosurePointPlaceValuationSpecializationHom F K L c place
        (integralClosurePointPlacePolynomialToValuationSubring F K L c place f) =
      f.eval c := by
  rw [integralClosurePointPlacePolynomialToValuationSubring]
  change integralClosurePointPlaceValuationSpecializationHom F K L c place
      (integralClosurePointPlaceToValuationSubring F K L c place
        (algebraMap F[X] (integralClosure F[X] L) f)) = _
  rw [integralClosurePointPlaceValuationSpecializationHom_algebraMap]
  exact place.overPoint f

@[simp]
theorem integralClosurePointPlacePolynomial_inclusion
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c)
    (f : F[X]) :
    algebraMap
        (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring L
        (integralClosurePointPlacePolynomialToValuationSubring F K L c place f) =
      algebraMap F[X] L f := by
  change algebraMap (integralClosure F[X] L) L
      (algebraMap F[X] (integralClosure F[X] L) f) = algebraMap F[X] L f
  exact IsScalarTower.algebraMap_apply F[X] (integralClosure F[X] L) L f


end MatrixSubspace
