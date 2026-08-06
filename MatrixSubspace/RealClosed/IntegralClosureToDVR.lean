import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

set_option autoImplicit false

namespace IntegralClosureToDVR

noncomputable def toIntegrallyClosedFractionRing
    (R A L : Type*) [CommRing R] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L]
    [Algebra R A] [Algebra R L] [Algebra A L]
    [IsScalarTower R A L] [IsFractionRing A L] :
    integralClosure R L →+* A where
  toFun s := IsIntegralClosure.mk' A (s : L) (s.2.tower_top (A := A))
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    simpa using IsIntegralClosure.mk'_add A (x : L) (y : L)
      (x.2.tower_top (A := A)) (y.2.tower_top (A := A))
  map_mul' x y := by
    simpa using IsIntegralClosure.mk'_mul A (x : L) (y : L)
      (x.2.tower_top (A := A)) (y.2.tower_top (A := A))

@[simp]
theorem algebraMap_toIntegrallyClosedFractionRing
    (R A L : Type*) [CommRing R] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L]
    [Algebra R A] [Algebra R L] [Algebra A L]
    [IsScalarTower R A L] [IsFractionRing A L]
    (s : integralClosure R L) :
    algebraMap A L (toIntegrallyClosedFractionRing R A L s) =
      algebraMap (integralClosure R L) L s := by
  exact IsIntegralClosure.algebraMap_mk' A (s : L)
    (s.2.tower_top (A := A))

@[simp]
theorem toIntegrallyClosedFractionRing_comp_base
    (R A L : Type*) [CommRing R] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L]
    [Algebra R A] [Algebra R L] [Algebra A L]
    [IsScalarTower R A L] [IsFractionRing A L] :
    (toIntegrallyClosedFractionRing R A L).comp
        (algebraMap R (integralClosure R L)) =
      algebraMap R A := by
  apply RingHom.ext
  intro r
  apply IsFractionRing.injective A L
  calc
    algebraMap A L
        (toIntegrallyClosedFractionRing R A L
          (algebraMap R (integralClosure R L) r)) =
        algebraMap (integralClosure R L) L
          (algebraMap R (integralClosure R L) r) :=
      algebraMap_toIntegrallyClosedFractionRing R A L _
    _ = algebraMap R L r :=
      IsScalarTower.algebraMap_apply R (integralClosure R L) L r
    _ = algebraMap A L (algebraMap R A r) :=
      IsScalarTower.algebraMap_apply R A L r

end IntegralClosureToDVR

