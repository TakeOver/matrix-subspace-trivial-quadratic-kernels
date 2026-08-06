import MatrixSubspace.RealClosed.NormalizedAnchorDistinguishedPlace
import MatrixSubspace.RealClosed.IntegralClosureAnchorPlace
import MatrixSubspace.RealClosed.IntegralClosureFiberDVRUniqueness

set_option autoImplicit false

namespace MatrixSubspace

universe u v

noncomputable def normalizedAnchorIntegralClosureAnchorPlace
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
    let D := NormalizedAnchorComponent F sigma P
    let L := NormalizedAnchorFunctionField F sigma P
    PolynomialPointPlace F (integralClosure R L) 1 := by
  letI : P.IsPrime := hPmin.isPrime
  let R := Polynomial F
  let D := NormalizedAnchorComponent F sigma P
  let L := NormalizedAnchorFunctionField F sigma P
  let q := RingHom.ker (normalizedAnchorEval a weight)
  letI : q.IsPrime := RingHom.ker_isPrime _
  let qbar := q.map (Ideal.Quotient.mk P)
  letI : qbar.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  let A := Localization.AtPrime qbar
  letI : IsDiscreteValuationRing A :=
    normalizedAnchorComponent_localization_DVR pivot a weight target
      hpivot hnorm hweight P hPmin hPq huP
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
  have hinjective : Function.Injective
      (algebraMap R (integralClosure R L)) := by
    intro f g hfg
    apply normalizedAnchorComponent_algebraMap_injective P hunder
    apply IsFractionRing.injective D L
    calc
      algebraMap D L (algebraMap R D f) = algebraMap R L f :=
        (IsScalarTower.algebraMap_apply R D L f).symm
      _ = algebraMap (integralClosure R L) L
          (algebraMap R (integralClosure R L) f) :=
        (IsScalarTower.algebraMap_apply R (integralClosure R L) L f).symm
      _ = algebraMap (integralClosure R L) L
          (algebraMap R (integralClosure R L) g) :=
        congrArg (algebraMap (integralClosure R L) L) hfg
      _ = algebraMap R L g :=
        IsScalarTower.algebraMap_apply R (integralClosure R L) L g
      _ = algebraMap D L (algebraMap R D g) :=
        IsScalarTower.algebraMap_apply R D L g
  exact integralClosureAnchorPlace F A L
    (normalizedAnchorComponentLocalEval a weight P hPq)
    (normalizedAnchorComponentLocalEval_algebraMap a weight P hPq)
    hinjective

end MatrixSubspace

