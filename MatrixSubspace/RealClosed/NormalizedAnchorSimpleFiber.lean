import MatrixSubspace.RealClosed.NormalizedAnchorPlaceConstruction
import MatrixSubspace.RealClosed.NormalizedAnchorFiberPlaceCenter
import MatrixSubspace.RealClosed.PolynomialPointPlaceFiberMultiplicity
import MatrixSubspace.RealClosed.DVRNormalizationLocalTransport

set_option autoImplicit false

open Polynomial
open WithZero Multiplicative IsDedekindDomain

namespace MatrixSubspace

universe u v w

theorem normalizedAnchor_pointIdeal_map_localization_eq_maximalIdeal
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (pivot : sigma) (a : sigma → F) (weight : MvPolynomial sigma F)
    (target : sigma → MvPolynomial (NormalizedAnchorIndex sigma) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a weight target).minimalPrimes)
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    letI : P.IsPrime := hPmin.isPrime
    let q := RingHom.ker (normalizedAnchorEval a weight)
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : q.IsPrime := RingHom.ker_isPrime _
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    let A := Localization.AtPrime qbar
    (polynomialPointIdeal F 1).map (algebraMap (Polynomial F) A) =
      IsLocalRing.maximalIdeal A := by
  letI : P.IsPrime := hPmin.isPrime
  let D := NormalizedAnchorComponent F sigma P
  let J := normalizedAnchorIdeal pivot a weight target
  let q := RingHom.ker (normalizedAnchorEval a weight)
  let qbar := q.map (Ideal.Quotient.mk P)
  letI : q.IsPrime := RingHom.ker_isPrime _
  letI : qbar.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  let A := Localization.AtPrime qbar
  have hqeq : q = J ⊔ Ideal.span {normalizedAnchorParameter - 1} := by
    simpa [q, J, normalizedAnchorFiberIdeal] using
      (normalizedAnchorFiberIdeal_eq_evalKernel
        pivot a weight target hpivot hnorm hweight).symm
  have hqbar : qbar = Ideal.span
      {Ideal.Quotient.mk P (normalizedAnchorParameter - 1)} := by
    simpa [qbar, q, J] using
      DominantComponentAnchorDVR.map_eq_span_of_eq_sup_span_of_le
        J P q (normalizedAnchorParameter - 1) hPmin.le hqeq
  have hpD : (polynomialPointIdeal F 1).map
      (algebraMap (Polynomial F) D) = qbar := by
    change (Ideal.span {Polynomial.X - Polynomial.C 1}).map
      (algebraMap (Polynomial F) D) = qbar
    rw [Ideal.map_span, Set.image_singleton,
      normalizedAnchor_quotient_algebraMap_X_sub_one]
    exact hqbar.symm
  calc
    (polynomialPointIdeal F 1).map (algebraMap (Polynomial F) A) =
        ((polynomialPointIdeal F 1).map
          (algebraMap (Polynomial F) D)).map (algebraMap D A) := by
            rw [Ideal.map_map]
            congr 1
    _ = qbar.map (algebraMap D A) := by rw [hpD]
    _ = IsLocalRing.maximalIdeal A :=
      Localization.AtPrime.map_eq_maximalIdeal

set_option maxHeartbeats 800000 in
theorem normalizedAnchor_integralClosureFiber_simple
    {F : Type u} [Field F] [IsRealClosed F]
    {sigma : Type v} {iota : Type w} [Fintype sigma] [Fintype iota]
    (B : sigma → Matrix iota iota F) (y : iota → MvPolynomial sigma F)
    (pivot : sigma) (a : sigma → F)
    (hpivot : a pivot = 1)
    (hay : (fun j ↦ MvPolynomial.eval a (y j)) ≠ 0)
    (heuler : (∑ i : sigma, MvPolynomial.X i *
      MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i)) = 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a
      (polynomialKernelNorm y) (normalizedSegreGraphTarget B y)).minimalPrimes)
    (hPq : P ≤ RingHom.ker
      (normalizedAnchorEval a (polynomialKernelNorm y)))
    (hunder : P.under (Polynomial F) = ⊥)
    (huP : normalizedAnchorParameter - 1 ∉ P) :
    letI : P.IsPrime := hPmin.isPrime
    let L := NormalizedAnchorFunctionField F sigma P
    let phi := (normalizedAnchorIntegralClosureAnchorPlace pivot a
      (polynomialKernelNorm y) (normalizedSegreGraphTarget B y) hpivot
      (by
        simpa [normalizedAnchorNormValue, pow_two] using
          sum_sq_ne_zero_of_ne_zero a (by
            intro hzero
            have hp := congrFun hzero pivot
            rw [hpivot] at hp
            exact one_ne_zero hp))
      (by
        simpa [polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
          sum_sq_ne_zero_of_ne_zero
            (fun j ↦ MvPolynomial.eval a (y j)) hay)
      P hPmin hPq hunder huP).toFiberAlgHom
        F (integralClosure F[X] L) 1
    letI : (RingHom.ker phi).IsPrime := RingHom.ker_isPrime _
    Module.finrank (polynomialPointIdeal F 1).ResidueField
      (Localization.AtPrime (RingHom.ker phi)) = 1 := by
  classical
  letI : P.IsPrime := hPmin.isPrime
  let R := Polynomial F
  let D := NormalizedAnchorComponent F sigma P
  let K := NormalizedAnchorBaseFunctionField F
  let L := NormalizedAnchorFunctionField F sigma P
  let S := integralClosure R L
  let q := RingHom.ker (normalizedAnchorEval a (polynomialKernelNorm y))
  let qbar := q.map (Ideal.Quotient.mk P)
  letI : q.IsPrime := RingHom.ker_isPrime _
  letI : qbar.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  let A := Localization.AtPrime qbar
  letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal R) :=
    ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal R))
      (Localization.AtPrime (⊥ : Ideal D)) :=
    Localization.AtPrime.algebraOfLiesOver
      (⊥ : Ideal R) (⊥ : Ideal D)
  letI : Localization.AtPrime.IsLiesOverAlgebra
      (⊥ : Ideal R) (⊥ : Ideal D) := inferInstance
  letI : Algebra K L := inferInstance
  have hnorm : normalizedAnchorNormValue a ≠ 0 := by
    simpa [normalizedAnchorNormValue, pow_two] using
      sum_sq_ne_zero_of_ne_zero a (by
        intro hzero
        have hp := congrFun hzero pivot
        rw [hpivot] at hp
        exact one_ne_zero hp)
  have hweight : MvPolynomial.eval a (polynomialKernelNorm y) ≠ 0 := by
    simpa [polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
      sum_sq_ne_zero_of_ne_zero (fun j ↦ MvPolynomial.eval a (y j)) hay
  letI : Module.Finite K L :=
    normalizedAnchorFunctionField_finite pivot a (polynomialKernelNorm y)
      (normalizedSegreGraphTarget B y) hpivot hnorm hweight
      P hPmin hPq hunder
  letI : IsDiscreteValuationRing A :=
    normalizedAnchorComponent_localization_DVR pivot a (polynomialKernelNorm y)
      (normalizedSegreGraphTarget B y) hpivot hnorm hweight
      P hPmin hPq huP
  letI : Algebra A L :=
    LocalizationFractionField.atPrimeFractionAlgebra D L qbar
  letI : IsScalarTower D A L :=
    LocalizationFractionField.atPrimeFractionScalarTower D L qbar
  letI : IsFractionRing A L :=
    LocalizationFractionField.atPrimeFractionIsFractionRing D L qbar
  letI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    calc
      algebraMap R L r = algebraMap D L (algebraMap R D r) :=
        IsScalarTower.algebraMap_apply R D L r
      _ = algebraMap A L (algebraMap D A (algebraMap R D r)) :=
        IsScalarTower.algebraMap_apply D A L (algebraMap R D r)
      _ = algebraMap A L (algebraMap R A r) :=
        congrArg (algebraMap A L)
          (IsScalarTower.algebraMap_apply R D A r).symm
  let phi := (normalizedAnchorIntegralClosureAnchorPlace pivot a
    (polynomialKernelNorm y) (normalizedSegreGraphTarget B y) hpivot
    hnorm hweight P hPmin hPq hunder huP).toFiberAlgHom F S 1
  obtain ⟨lift, hliftLocal, hliftL, hbase⟩ :=
    normalizedAnchor_integralClosureFiber_localLift
      B y pivot a hpivot hay heuler P hPmin hPq hunder phi
  letI : IsLocalHom lift := hliftLocal
  have hlift :
      (algebraMap (integralClosureFiberValuationSubring F K L 1 phi) L).comp
          lift =
        algebraMap A L := by
    exact hliftL.trans rfl
  let place := integralClosureFiberPlace F K L 1 phi
  let Q := (RingHom.ker phi).comap Algebra.TensorProduct.includeRight
  letI : Q.IsPrime :=
    (RingHom.ker_isPrime phi).comap Algebra.TensorProduct.includeRight
  have hQq : Q = RingHom.ker place.toRingHom := by
    ext s
    simp [Q, place, integralClosureFiberPlace,
      fiberAlgHomToPolynomialPointPlaceData,
      fiberAlgHomToPolynomialPointPlace]
  have hQne : Q ≠ ⊥ := by
    intro hbot
    apply place.kernel_ne_bot
    rw [← hQq, hbot]
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  letI : IsDedekindDomain S :=
    IsIntegralClosure.isDedekindDomain R K L S
  letI : IsFractionRing S L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  let qh : HeightOneSpectrum S := ⟨Q, inferInstance, hQne⟩
  let qhPlace : HeightOneSpectrum S :=
    ⟨RingHom.ker place.toRingHom, RingHom.ker_isPrime place.toRingHom,
      place.kernel_ne_bot⟩
  have hqh : qh = qhPlace := HeightOneSpectrum.ext hQq
  let V := integralClosureFiberValuationSubring F K L 1 phi
  have hV : qh.valuationSubringAtPrime L = V := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, hqh]
    rfl
  have hpmapA : (polynomialPointIdeal F 1).map (algebraMap R A) =
      IsLocalRing.maximalIdeal A :=
    normalizedAnchor_pointIdeal_map_localization_eq_maximalIdeal
      pivot a (polynomialKernelNorm y) (normalizedSegreGraphTarget B y)
      hpivot hnorm hweight P hPmin hPq
  have hmap : (polynomialPointIdeal F 1).map
      (algebraMap R (Localization.AtPrime Q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
    ideal_map_normalization_localization_eq_maximalIdeal_of_dvr_lift
      R S A L (polynomialPointIdeal F 1) Q hQne V hV lift hlift hpmapA
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  exact fiberAlgHom_local_finrank_eq_one_of_map_eq_maximalIdeal
    F S (integralClosure_base_algebraMap_injective F K L) 1 phi hmap

end MatrixSubspace

