import MatrixSubspace.RealClosed.IntegralClosurePlaceValuationHom

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

theorem integralClosurePointPlaceValuationSpecializationHom_surjective
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    Function.Surjective
      (integralClosurePointPlaceValuationSpecializationHom F K L c place) := by
  intro d
  refine ⟨integralClosurePointPlacePolynomialToValuationSubring
    F K L c place (Polynomial.C d), ?_⟩
  simp

theorem integralClosurePointPlaceValuationSpecializationHom_isLocalHom
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    IsLocalHom
      (integralClosurePointPlaceValuationSpecializationHom F K L c place) := by
  exact IsLocalHom.of_surjective
    (integralClosurePointPlaceValuationSpecializationHom F K L c place)
    (integralClosurePointPlaceValuationSpecializationHom_surjective
      F K L c place)

end MatrixSubspace

