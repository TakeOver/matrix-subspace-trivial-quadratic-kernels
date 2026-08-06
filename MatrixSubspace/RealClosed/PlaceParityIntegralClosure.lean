import MatrixSubspace.RealClosed.PolynomialPoint
import MatrixSubspace.RealClosed.CurveFiberParity
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

universe u v w

theorem integralClosure_module_finite_flat
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L] :
    Module.Finite F[X] (integralClosure F[X] L) ∧
      Module.Flat F[X] (integralClosure F[X] L) := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  letI : Module.IsTorsionFree F[X] L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
      rw [IsScalarTower.algebraMap_eq F[X] K L]
      exact (RingHom.injective (algebraMap K L)).comp
        (IsFractionRing.injective F[X] K)
  letI : Module.Finite F[X] (integralClosure F[X] L) :=
    IsIntegralClosure.finite F[X] K L (integralClosure F[X] L)
  letI : Module.IsTorsionFree F[X] (integralClosure F[X] L) :=
    IsIntegralClosure.isTorsionFree F[X] L
  exact ⟨inferInstance, inferInstance⟩

theorem integralClosure_odd_rank_and_zero_fiber_place
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (phi₁ : (polynomialPointIdeal F 1).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F 1).ResidueField]
      (polynomialPointIdeal F 1).ResidueField)
    (P₁ : PrimeSpectrum
      ((polynomialPointIdeal F 1).Fiber (integralClosure F[X] L)))
    (hP₁ : P₁.asIdeal = RingHom.ker phi₁)
    (hunique : ∀ psi : (polynomialPointIdeal F 1).Fiber
      (integralClosure F[X] L) →ₐ[(polynomialPointIdeal F 1).ResidueField]
      (polynomialPointIdeal F 1).ResidueField,
      psi = phi₁)
    (hsimple : Module.finrank (polynomialPointIdeal F 1).ResidueField
      (Localization.AtPrime P₁.asIdeal) = 1) :
    Odd (Module.finrank F[X] (integralClosure F[X] L)) ∧
      Nonempty ((polynomialPointIdeal F 0).Fiber (integralClosure F[X] L) →ₐ[
        (polynomialPointIdeal F 0).ResidueField]
        (polynomialPointIdeal F 0).ResidueField) ∧
      ∃ psi₀ : integralClosure F[X] L →+* F,
        ∀ f : F[X], psi₀ (algebraMap F[X] (integralClosure F[X] L) f) = f.eval 0 := by
  let S := integralClosure F[X] L
  let p₁ := polynomialPointIdeal F 1
  let p₀ := polynomialPointIdeal F 0
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  letI : Module.IsTorsionFree F[X] L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
      rw [IsScalarTower.algebraMap_eq F[X] K L]
      exact (RingHom.injective (algebraMap K L)).comp
        (IsFractionRing.injective F[X] K)
  letI : Module.Finite F[X] S :=
    IsIntegralClosure.finite F[X] K L S
  letI : Module.IsTorsionFree F[X] S :=
    IsIntegralClosure.isTorsionFree F[X] L
  letI : Module.Flat F[X] S := inferInstance
  have hodd : Odd (Module.finrank F[X] S) :=
    odd_finrank_of_unique_simple_real_fiber F[X] S p₁ phi₁ P₁
      hP₁ hunique hsimple
  obtain ⟨phi₀⟩ :=
    exists_algHom_of_unique_simple_real_fiber_pair F[X] S p₁ p₀ phi₁ P₁
      hP₁ hunique hsimple
  refine ⟨hodd, ⟨phi₀⟩, ?_⟩
  refine ⟨fiberAlgHomToPolynomialPointPlace F S 0 phi₀, ?_⟩
  intro f
  exact fiberAlgHomToPolynomialPointPlace_algebraMap F S 0 phi₀ f


theorem integralClosure_odd_rank_and_zero_place
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (phi₁ : (polynomialPointIdeal F 1).Fiber (integralClosure F[X] L) →ₐ[
      (polynomialPointIdeal F 1).ResidueField]
      (polynomialPointIdeal F 1).ResidueField)
    (P₁ : PrimeSpectrum
      ((polynomialPointIdeal F 1).Fiber (integralClosure F[X] L)))
    (hP₁ : P₁.asIdeal = RingHom.ker phi₁)
    (hunique : ∀ psi : (polynomialPointIdeal F 1).Fiber
      (integralClosure F[X] L) →ₐ[(polynomialPointIdeal F 1).ResidueField]
      (polynomialPointIdeal F 1).ResidueField,
      psi = phi₁)
    (hsimple : Module.finrank (polynomialPointIdeal F 1).ResidueField
      (Localization.AtPrime P₁.asIdeal) = 1) :
    Odd (Module.finrank F[X] (integralClosure F[X] L)) ∧
      Nonempty ((polynomialPointIdeal F 0).Fiber (integralClosure F[X] L) →ₐ[
        (polynomialPointIdeal F 0).ResidueField]
        (polynomialPointIdeal F 0).ResidueField) ∧
      Nonempty (PolynomialPointPlace F (integralClosure F[X] L) 0) := by
  obtain ⟨hodd, hfiber, psi₀, hpsi₀⟩ :=
    integralClosure_odd_rank_and_zero_fiber_place F K L phi₁ P₁
      hP₁ hunique hsimple
  have hXne : algebraMap F[X] (integralClosure F[X] L) X ≠ 0 := by
    intro hzero
    have hmap : algebraMap F[X] L X = 0 := by
      rw [IsScalarTower.algebraMap_apply F[X] (integralClosure F[X] L) L,
        hzero, map_zero]
    have hinjective : Function.Injective (algebraMap F[X] L) := by
      rw [IsScalarTower.algebraMap_eq F[X] K L]
      exact (RingHom.injective (algebraMap K L)).comp
        (IsFractionRing.injective F[X] K)
    exact Polynomial.X_ne_zero (hinjective (by simpa using hmap))
  have hXker : algebraMap F[X] (integralClosure F[X] L) X ∈ RingHom.ker psi₀ := by
    rw [RingHom.mem_ker, hpsi₀ X]
    simp
  have hkerne : RingHom.ker psi₀ ≠ ⊥ := by
    intro hbot
    apply hXne
    rw [← Ideal.mem_bot, ← hbot]
    exact hXker
  exact ⟨hodd, hfiber, ⟨⟨psi₀, hpsi₀, hkerne⟩⟩⟩


end MatrixSubspace
