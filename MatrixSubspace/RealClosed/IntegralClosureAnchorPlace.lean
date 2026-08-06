import MatrixSubspace.RealClosed.IntegralClosureToDVR
import MatrixSubspace.RealClosed.PolynomialPoint

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

noncomputable def integralClosureAnchorPlace
    (F A L : Type*) [Field F] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L]
    [Algebra F[X] A] [Algebra F[X] L] [Algebra A L]
    [IsScalarTower F[X] A L] [IsFractionRing A L]
    (specialize : A →+* F)
    (hover : ∀ f : F[X], specialize (algebraMap F[X] A f) = f.eval 1)
    (hinjective : Function.Injective
      (algebraMap F[X] (integralClosure F[X] L))) :
    PolynomialPointPlace F (integralClosure F[X] L) 1 where
  toRingHom := specialize.comp
    (IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L)
  overPoint := by
    intro f
    change specialize
      (IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L
        (algebraMap F[X] (integralClosure F[X] L) f)) = f.eval 1
    have hbase :
        IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L
            (algebraMap F[X] (integralClosure F[X] L) f) =
          algebraMap F[X] A f := by
      simpa only [RingHom.comp_apply] using DFunLike.congr_fun
        (IntegralClosureToDVR.toIntegrallyClosedFractionRing_comp_base
          F[X] A L) f
    rw [hbase, hover]
  kernel_ne_bot := by
    intro hbot
    let g := specialize.comp
      (IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L)
    have hmem : algebraMap F[X] (integralClosure F[X] L)
        (Polynomial.X - Polynomial.C 1) ∈ RingHom.ker g := by
      rw [RingHom.mem_ker]
      change specialize
        (IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L
          (algebraMap F[X] (integralClosure F[X] L)
            (Polynomial.X - Polynomial.C 1))) = 0
      have hbase :
          IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L
              (algebraMap F[X] (integralClosure F[X] L)
                (Polynomial.X - Polynomial.C 1)) =
            algebraMap F[X] A (Polynomial.X - Polynomial.C 1) := by
        simpa only [RingHom.comp_apply] using DFunLike.congr_fun
          (IntegralClosureToDVR.toIntegrallyClosedFractionRing_comp_base
            F[X] A L) (Polynomial.X - Polynomial.C 1)
      rw [hbase, hover]
      simp
    have hzero : algebraMap F[X] (integralClosure F[X] L)
        (Polynomial.X - Polynomial.C 1) = 0 := by
      rw [← Ideal.mem_bot, ← hbot]
      exact hmem
    exact Polynomial.X_sub_C_ne_zero 1 (hinjective (by simpa using hzero))

@[simp]
theorem integralClosureAnchorPlace_toRingHom
    (F A L : Type*) [Field F] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field L]
    [Algebra F[X] A] [Algebra F[X] L] [Algebra A L]
    [IsScalarTower F[X] A L] [IsFractionRing A L]
    (specialize : A →+* F)
    (hover : ∀ f : F[X], specialize (algebraMap F[X] A f) = f.eval 1)
    (hinjective : Function.Injective
      (algebraMap F[X] (integralClosure F[X] L))) :
    (integralClosureAnchorPlace F A L specialize hover hinjective).toRingHom =
      specialize.comp
        (IntegralClosureToDVR.toIntegrallyClosedFractionRing F[X] A L) :=
  rfl

end MatrixSubspace

