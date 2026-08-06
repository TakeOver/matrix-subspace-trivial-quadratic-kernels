import MatrixSubspace.RealClosed.NormalizedAnchorPlaceConstruction
import MatrixSubspace.RealClosed.NormalizedAnchorFiberPlaceCenter

set_option autoImplicit false

namespace MatrixSubspace

universe u v w

noncomputable def normalizedAnchorIntegralClosureFiberAlgHom
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (pivot : sigma) (a : sigma → F) (weight : MvPolynomial sigma F)
    (target : sigma → MvPolynomial (NormalizedAnchorIndex sigma) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a weight target).minimalPrimes)
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight))
    (hunder : P.under (Polynomial F) = ⊥)
    (huP : normalizedAnchorParameter - 1 ∉ P) :
    letI : P.IsPrime := hPmin.isPrime
    let R := Polynomial F
    let L := NormalizedAnchorFunctionField F sigma P
    (polynomialPointIdeal F 1).Fiber (integralClosure R L) →ₐ[
      (polynomialPointIdeal F 1).ResidueField]
      (polynomialPointIdeal F 1).ResidueField := by
  letI : P.IsPrime := hPmin.isPrime
  let R := Polynomial F
  let L := NormalizedAnchorFunctionField F sigma P
  exact (normalizedAnchorIntegralClosureAnchorPlace pivot a weight target
    hpivot hnorm hweight P hPmin hPq hunder huP).toFiberAlgHom
      F (integralClosure R L) 1

theorem normalizedAnchor_integralClosureFiber_unique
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
    let D := NormalizedAnchorComponent F sigma P
    let K := NormalizedAnchorBaseFunctionField F
    let L := NormalizedAnchorFunctionField F sigma P
    let q := RingHom.ker (normalizedAnchorEval a (polynomialKernelNorm y))
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : q.IsPrime := RingHom.ker_isPrime _
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    let A := Localization.AtPrime qbar
    letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
      ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
    letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
        (Localization.AtPrime (⊥ : Ideal D)) :=
      Localization.AtPrime.algebraOfLiesOver
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
    letI : Localization.AtPrime.IsLiesOverAlgebra
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
    letI : Algebra K L := inferInstance
    letI : Module.Finite K L :=
      normalizedAnchorFunctionField_finite pivot a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) hpivot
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
        P hPmin hPq hunder
    let phi := normalizedAnchorIntegralClosureFiberAlgHom pivot a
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
      P hPmin hPq hunder huP
    ∀ psi : (polynomialPointIdeal F 1).Fiber
        (integralClosure (Polynomial F) L) →ₐ[
          (polynomialPointIdeal F 1).ResidueField]
        (polynomialPointIdeal F 1).ResidueField,
      psi = phi := by
  classical
  letI : P.IsPrime := hPmin.isPrime
  let D := NormalizedAnchorComponent F sigma P
  let K := NormalizedAnchorBaseFunctionField F
  let L := NormalizedAnchorFunctionField F sigma P
  let q := RingHom.ker (normalizedAnchorEval a (polynomialKernelNorm y))
  let qbar := q.map (Ideal.Quotient.mk P)
  letI : q.IsPrime := RingHom.ker_isPrime _
  letI : qbar.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  let A := Localization.AtPrime qbar
  letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
    ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
      (Localization.AtPrime (⊥ : Ideal D)) :=
    Localization.AtPrime.algebraOfLiesOver
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
  letI : Localization.AtPrime.IsLiesOverAlgebra
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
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
  let phi := normalizedAnchorIntegralClosureFiberAlgHom pivot a
    (polynomialKernelNorm y) (normalizedSegreGraphTarget B y) hpivot
    hnorm hweight P hPmin hPq hunder huP
  choose lift hliftLocal hlift hbase using
    normalizedAnchor_integralClosureFiber_localLift
      B y pivot a hpivot hay heuler P hPmin hPq hunder
  exact integralClosure_fiberAlgHom_unique_of_dvr_local_lifts
    F K L A 1 phi lift hliftLocal (fun psi ↦ by
      change (algebraMap
          (integralClosureFiberValuationSubring F K L 1 psi) L).comp
            (lift psi) =
        LocalizationFractionField.atPrimeToFractionField D L qbar
      exact hlift psi) hbase

end MatrixSubspace

