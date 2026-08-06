import MatrixSubspace.RealClosed.PlaceParityIntegralClosure
import MatrixSubspace.RealClosed.ValuationProjectiveSpecialization
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.AdicValuation

set_option autoImplicit false

open Polynomial
open WithZero Multiplicative IsDedekindDomain

namespace MatrixSubspace

noncomputable def integralClosurePointPlaceAdicValuation
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c) :
    Valuation L ℤᵐ⁰ :=
  letI : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  letI : IsDedekindDomain (integralClosure F[X] L) :=
    IsIntegralClosure.isDedekindDomain F[X] K L (integralClosure F[X] L)
  letI : IsFractionRing (integralClosure F[X] L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension
      F[X] K L (integralClosure F[X] L)
  let q : HeightOneSpectrum (integralClosure F[X] L) :=
    ⟨RingHom.ker place.toRingHom, RingHom.ker_isPrime place.toRingHom,
      place.kernel_ne_bot⟩
  q.valuation L

theorem integralClosurePointPlace_rescale_and_specialize
    (F K L iota epsilon : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    [Fintype iota] [Nonempty iota]
    (c : F) (place : PolynomialPointPlace F (integralClosure F[X] L) c)
    (p : epsilon → MvPolynomial iota
      (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring)
    (degree : epsilon → ℕ)
    (hp : ∀ e, (p e).IsHomogeneous (degree e))
    (y : iota → L) (hy : y ≠ 0)
    (heq : ∀ e, MvPolynomial.eval₂
      (algebraMap
        (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring L)
      y (p e) = 0) :
    ∃ (j : iota)
      (x : iota →
        (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring)
      (z : iota → IsLocalRing.ResidueField
        (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring),
      y j ≠ 0 ∧
      (∀ i, (x i : L) = y i / y j) ∧
      (∀ i, z i = IsLocalRing.residue
        (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring (x i)) ∧
      z ≠ 0 ∧
      ∀ e, MvPolynomial.eval₂
        (algebraMap
          (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring
          (IsLocalRing.ResidueField
            (integralClosurePointPlaceAdicValuation F K L c place).valuationSubring))
        z (p e) = 0 := by
  exact valuation_rescale_and_specialize_homogeneous_equations
    L ℤᵐ⁰ iota epsilon
      (integralClosurePointPlaceAdicValuation F K L c place)
      p degree hp y hy heq


end MatrixSubspace
