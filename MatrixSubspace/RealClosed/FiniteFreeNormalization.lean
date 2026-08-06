import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.FieldTheory.Perfect
import MatrixSubspace.RealClosedArtin

set_option autoImplicit false

namespace FiniteFreeNormalization

open Polynomial

abbrev RationalFunctionField (F : Type*) [Field F] :=
  (⊥ : Ideal (Polynomial F)).ResidueField

noncomputable abbrev normalization
    (F L : Type*) [Field F] [Field L] [Algebra (Polynomial F) L] :=
  integralClosure (Polynomial F) L

variable (F L : Type*) [Field F] [IsRealClosed F]
  [Field L]
  [Algebra (Polynomial F) L]
  [Algebra (RationalFunctionField F) L]
  [IsScalarTower (Polynomial F) (RationalFunctionField F) L]
  [FiniteDimensional (RationalFunctionField F) L]

instance rationalFunctionField_charZero :
    CharZero (RationalFunctionField F) :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (Polynomial F) (RationalFunctionField F))

instance functionFieldExtension_isTorsionFree :
    Module.IsTorsionFree (Polynomial F) L :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
    rw [IsScalarTower.algebraMap_eq (Polynomial F)
      (RationalFunctionField F) L]
    exact (RingHom.injective (algebraMap (RationalFunctionField F) L)).comp
      (IsFractionRing.injective (Polynomial F) (RationalFunctionField F))

instance normalization_finite :
    Module.Finite (Polynomial F) (normalization F L) :=
  IsIntegralClosure.finite (Polynomial F) (RationalFunctionField F) L
    (normalization F L)

instance normalization_isTorsionFree :
    Module.IsTorsionFree (Polynomial F) (normalization F L) :=
  IsIntegralClosure.isTorsionFree (Polynomial F) L

instance normalization_flat :
    Module.Flat (Polynomial F) (normalization F L) :=
  inferInstance

instance normalization_free :
    Module.Free (Polynomial F) (normalization F L) :=
  IsIntegralClosure.module_free (Polynomial F) (RationalFunctionField F) L
    (normalization F L)

theorem normalization_finite_flat :
    Module.Finite (Polynomial F) (normalization F L) ∧
      Module.Flat (Polynomial F) (normalization F L) :=
  ⟨inferInstance, inferInstance⟩

end FiniteFreeNormalization

