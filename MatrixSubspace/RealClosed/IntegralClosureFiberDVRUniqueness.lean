import MatrixSubspace.RealClosed.FiberDVRPlaceUniqueness
import MatrixSubspace.RealClosed.IntegralClosurePlaceValuationHom

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

theorem integralClosure_base_algebraMap_injective
    (F K L : Type*) [Field F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L] :
    Function.Injective
      (algebraMap F[X] (integralClosure F[X] L)) := by
  intro f g h
  have hKL : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] K L]
    exact (RingHom.injective (algebraMap K L)).comp
      (IsFractionRing.injective F[X] K)
  apply hKL
  calc
    algebraMap F[X] L f =
        algebraMap (integralClosure F[X] L) L
          (algebraMap F[X] (integralClosure F[X] L) f) :=
      (IsScalarTower.algebraMap_apply F[X]
        (integralClosure F[X] L) L f).symm
    _ = algebraMap (integralClosure F[X] L) L
          (algebraMap F[X] (integralClosure F[X] L) g) :=
      congrArg (algebraMap (integralClosure F[X] L) L) h
    _ = algebraMap F[X] L g :=
      IsScalarTower.algebraMap_apply F[X]
        (integralClosure F[X] L) L g

noncomputable def integralClosureFiberPlace
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    PolynomialPointPlace F (integralClosure F[X] L) c :=
  fiberAlgHomToPolynomialPointPlaceData F (integralClosure F[X] L)
    (integralClosure_base_algebraMap_injective F K L) c psi

noncomputable def integralClosureFiberValuationSubring
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    ValuationSubring L :=
  (integralClosurePointPlaceAdicValuation F K L c
    (integralClosureFiberPlace F K L c psi)).valuationSubring

noncomputable def integralClosureFiberInclude
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    integralClosure F[X] L →+*
      integralClosureFiberValuationSubring F K L c psi :=
  integralClosurePointPlaceToValuationSubring F K L c
    (integralClosureFiberPlace F K L c psi)

noncomputable def integralClosureFiberSpecialize
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    integralClosureFiberValuationSubring F K L c psi →+* F :=
  integralClosurePointPlaceValuationSpecializationHom F K L c
    (integralClosureFiberPlace F K L c psi)

theorem integralClosureFiberInclude_inclusion
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    (algebraMap (integralClosureFiberValuationSubring F K L c psi) L).comp
        (integralClosureFiberInclude F K L c psi) =
      algebraMap (integralClosure F[X] L) L := by
  apply RingHom.ext
  intro s
  rfl

theorem integralClosureFiberSpecialize_include
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    (integralClosureFiberSpecialize F K L c psi).comp
        (integralClosureFiberInclude F K L c psi) =
      fiberAlgHomToPolynomialPointPlace F (integralClosure F[X] L) c psi := by
  apply RingHom.ext
  intro s
  exact integralClosurePointPlaceValuationSpecializationHom_algebraMap
    F K L c (integralClosureFiberPlace F K L c psi) s

theorem integralClosure_fiberAlgHom_unique_of_dvr_local_lifts
    (F K L A : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L] [Algebra F A]
    (c : F)
    (phi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField)
    (lift : ∀ psi, A →+*
      integralClosureFiberValuationSubring F K L c psi)
    (hliftLocal : ∀ psi, IsLocalHom (lift psi))
    (hlift : ∀ psi,
      (algebraMap (integralClosureFiberValuationSubring F K L c psi) L).comp
          (lift psi) =
        algebraMap A L)
    (hbase : ∀ psi d,
      integralClosureFiberSpecialize F K L c psi
        (lift psi (algebraMap F A d)) = d) :
    ∀ psi : (polynomialPointIdeal F c).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField,
      psi = phi := by
  exact fiberAlgHom_unique_of_dvr_local_lifts
    F A (integralClosure F[X] L) L c phi
    (integralClosureFiberValuationSubring F K L c) lift
    (integralClosureFiberInclude F K L c)
    (integralClosureFiberSpecialize F K L c)
    hliftLocal hlift
    (integralClosureFiberInclude_inclusion F K L c)
    (integralClosureFiberSpecialize_include F K L c)
    hbase

end MatrixSubspace

