import MatrixSubspace.RealClosed.IntegralClosurePlaceResidueEquiv
import MatrixSubspace.RealClosed.DVRLocalLiftPlaceUniqueness

set_option autoImplicit false

open IsDedekindDomain

namespace MatrixSubspace

theorem ideal_map_normalization_localization_eq_maximalIdeal_of_dvr_lift
    (R S A L : Type*)
    [CommRing R]
    [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra R L] [IsScalarTower R S L]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra R A] [Algebra A L] [IsScalarTower R A L]
    [IsFractionRing A L]
    (p : Ideal R) (q : Ideal S) [q.IsPrime] (hq : q ≠ ⊥)
    (V : ValuationSubring L)
    (hV :
      HeightOneSpectrum.valuationSubringAtPrime L
        (⟨q, inferInstance, hq⟩ : HeightOneSpectrum S) = V)
    (lift : A →+* V) [IsLocalHom lift]
    (hlift : (algebraMap V L).comp lift = algebraMap A L)
    (hmapA : p.map (algebraMap R A) = IsLocalRing.maximalIdeal A) :
    p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  let qh : HeightOneSpectrum S := ⟨q, inferInstance, hq⟩
  let T := Localization.AtPrime q
  let Vzero := qh.valuationSubringAtPrime L
  letI : IsLocalization q.primeCompl Vzero := by
    have hloc : IsLocalization qh.asIdeal.primeCompl
        (qh.valuationSubringAtPrime L) :=
      IsDedekindDomain.HeightOneSpectrum.instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
        (K := L) qh
    simpa [qh, Vzero] using hloc
  let eLocalAlg : T ≃ₐ[S] Vzero :=
    IsLocalization.algEquiv q.primeCompl T Vzero
  let eLocal : T ≃+* Vzero := eLocalAlg.toRingEquiv
  let eEq : Vzero ≃+* V := valuationSubringRingEquivOfEq Vzero V (by
    simpa [qh, Vzero] using hV)
  let e : T ≃+* V := eLocal.trans eEq
  have heL : ∀ s : S,
      algebraMap V L (e (algebraMap S T s)) = algebraMap S L s := by
    intro s
    change ((eEq (eLocalAlg (algebraMap S T s)) : V) : L) =
      algebraMap S L s
    rw [eLocalAlg.commutes]
    dsimp [eEq, valuationSubringRingEquivOfEq]
    subst V
    rfl
  have hR : e.toRingHom.comp (algebraMap R T) =
      lift.comp (algebraMap R A) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change algebraMap V L (e (algebraMap R T r)) =
      algebraMap V L (lift (algebraMap R A r))
    calc
      algebraMap V L (e (algebraMap R T r)) =
          algebraMap S L (algebraMap R S r) := by
            rw [IsScalarTower.algebraMap_apply R S T]
            exact heL (algebraMap R S r)
      _ = algebraMap R L r :=
        (IsScalarTower.algebraMap_apply R S L r).symm
      _ = algebraMap A L (algebraMap R A r) :=
        IsScalarTower.algebraMap_apply R A L r
      _ = algebraMap V L (lift (algebraMap R A r)) :=
        (DFunLike.congr_fun hlift (algebraMap R A r)).symm
  have hliftBijective : Function.Bijective lift :=
    DVRLocalLiftPlaceUniqueness.local_lift_bijective A L V lift hlift
  have hmapV :
      (p.map (algebraMap R T)).map e.toRingHom =
        IsLocalRing.maximalIdeal V := by
    calc
      (p.map (algebraMap R T)).map e.toRingHom =
          p.map (e.toRingHom.comp (algebraMap R T)) := by
            rw [Ideal.map_map]
      _ = p.map (lift.comp (algebraMap R A)) := by rw [hR]
      _ = (p.map (algebraMap R A)).map lift := by
        rw [Ideal.map_map]
      _ = (IsLocalRing.maximalIdeal A).map lift := by rw [hmapA]
      _ = IsLocalRing.maximalIdeal V :=
        IsLocalRing.map_maximalIdeal_of_surjective lift hliftBijective.2
  calc
    p.map (algebraMap R T) =
        ((p.map (algebraMap R T)).map e.toRingHom).comap e.toRingHom :=
      (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm
    _ = (IsLocalRing.maximalIdeal V).comap e.toRingHom := by rw [hmapV]
    _ = ((IsLocalRing.maximalIdeal T).map e.toRingHom).comap
        e.toRingHom := by
          congr 1
          exact (IsLocalRing.map_ringEquiv_maximalIdeal e).symm
    _ = IsLocalRing.maximalIdeal T :=
      Ideal.comap_map_of_bijective e.toRingHom e.bijective

end MatrixSubspace

