import MatrixSubspace.RealClosed.HomotopySetup
import MatrixSubspace.RealClosed.NormalizedAnchorUniqueFiber
import MatrixSubspace.RealClosed.NormalizedAnchorSimpleFiber
import MatrixSubspace.RealClosed.IntegralClosureSegreSpecialization

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed_nonempty
    {F : Type u} [Field F] [IsRealClosed F]
    {sigma : Type v} {iota : Type w}
    [Fintype sigma] [Nonempty sigma] [Fintype iota] [DecidableEq iota]
    (B : sigma → Matrix iota iota F)
    (hsing : ∀ t : sigma → F,
      Matrix.det (∑ i : sigma, t i • B i) = 0) :
    ∃ z : iota → F, z ≠ 0 ∧
      ∀ i : sigma, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  classical
  obtain ⟨d, y, pivot, a, hy, hyhom, hyker, hpivot, hay,
      hcoordinate, hgraph, heuler⟩ :=
    exists_realClosed_segre_homotopy_setup B hsing
  let weight : MvPolynomial sigma F := polynomialKernelNorm y
  let target : sigma → MvPolynomial (NormalizedAnchorIndex sigma) F :=
    normalizedSegreGraphTarget B y
  have hnorm : normalizedAnchorNormValue a ≠ 0 := by
    simpa [normalizedAnchorNormValue, pow_two] using
      sum_sq_ne_zero_of_ne_zero a (by
        intro hzero
        have hp := congrFun hzero pivot
        rw [hpivot] at hp
        exact one_ne_zero hp)
  have hweight : MvPolynomial.eval a weight ≠ 0 := by
    simpa [weight, polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
      sum_sq_ne_zero_of_ne_zero (fun j ↦ MvPolynomial.eval a (y j)) hay
  obtain ⟨P, hPmin, hPq, huP, hPheight, hunder⟩ :=
    exists_normalizedAnchor_dominantComponent
      pivot a weight target hpivot hnorm hweight
  letI : P.IsPrime := hPmin.isPrime
  let R := Polynomial F
  let D := NormalizedAnchorComponent F sigma P
  let K := NormalizedAnchorBaseFunctionField F
  let L := NormalizedAnchorFunctionField F sigma P
  letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal R) :=
    ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal R))
      (Localization.AtPrime (⊥ : Ideal D)) :=
    Localization.AtPrime.algebraOfLiesOver
      (⊥ : Ideal R) (⊥ : Ideal D)
  letI : Localization.AtPrime.IsLiesOverAlgebra
      (⊥ : Ideal R) (⊥ : Ideal D) := inferInstance
  letI : Algebra K L := inferInstance
  letI : Module.Finite K L :=
    normalizedAnchorFunctionField_finite pivot a weight target hpivot
      hnorm hweight P hPmin hPq hunder
  let generic : MvPolynomial (sigma × iota) R →+* L :=
    (algebraMap D L).comp
      ((Ideal.Quotient.mk P).comp
        ((normalizedAnchorGraphLift (F := F) (σ := sigma)).toRingHom.comp
          (MvPolynomial.aeval (segreGraphCoordinate y)).toRingHom))
  let Y : sigma × iota → L := fun p ↦ generic (MvPolynomial.X p)
  have hYcoordinate (b : sigma) (j : iota) :
      Y (b, j) = algebraMap D L
        (Ideal.Quotient.mk P
          (normalizedAnchorCoord b * normalizedAnchorLift (y j))) := by
    calc
      Y (b, j) = generic (MvPolynomial.X (b, j)) := rfl
      _ = algebraMap D L (Ideal.Quotient.mk P
          (normalizedAnchorGraphLift
            (MvPolynomial.aeval (segreGraphCoordinate y)
              (MvPolynomial.X (b, j))))) := rfl
      _ = algebraMap D L (Ideal.Quotient.mk P
          (normalizedAnchorCoord b * normalizedAnchorLift (y j))) := by
        congr 2
        rw [MvPolynomial.aeval_X, segreGraphCoordinate, map_mul,
          normalizedAnchorGraphLift_X, normalizedAnchorGraphLift_map]
  have heval :
      MvPolynomial.eval₂Hom (algebraMap R L) Y = generic := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C]
      calc
        algebraMap R L r = algebraMap D L (algebraMap R D r) :=
          IsScalarTower.algebraMap_apply R D L r
        _ = generic (MvPolynomial.C r) := by
          symm
          change algebraMap D L (Ideal.Quotient.mk P
            (normalizedAnchorGraphLift
              (MvPolynomial.aeval (segreGraphCoordinate y)
                (MvPolynomial.C r)))) =
            algebraMap D L (algebraMap R D r)
          rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
          rfl
    · intro p
      simp [Y]
  have hY : Y ≠ 0 := by
    obtain ⟨⟨b, j⟩, hbj⟩ := hcoordinate
    intro hzero
    have hYzero : Y (b, j) = 0 := congrFun hzero (b, j)
    rw [hYcoordinate] at hYzero
    have hquotient : Ideal.Quotient.mk P
        (normalizedAnchorCoord b * normalizedAnchorLift (y j)) = 0 := by
      apply IsFractionRing.injective D L
      simpa only [map_zero] using hYzero
    have hmem : normalizedAnchorCoord b * normalizedAnchorLift (y j) ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp hquotient
    have hevalzero : normalizedAnchorEval a weight
        (normalizedAnchorCoord b * normalizedAnchorLift (y j)) = 0 :=
      RingHom.mem_ker.mp (hPq hmem)
    rw [map_mul, normalizedAnchorEval_coord,
      normalizedAnchorEval_lift] at hevalzero
    exact hbj hevalzero
  have hminor : ∀ b c j k,
      MvPolynomial.eval₂ (algebraMap R L) Y
        (segreMinorQuadratic (F := F) b c j k) = 0 := by
    intro b c j k
    change (MvPolynomial.eval₂Hom (algebraMap R L) Y)
      (segreMinorQuadratic (F := F) b c j k) = 0
    rw [heval]
    simp only [generic, RingHom.comp_apply]
    change algebraMap D L (Ideal.Quotient.mk P
      (normalizedAnchorGraphLift
        (MvPolynomial.aeval (segreGraphCoordinate y)
          (segreMinorQuadratic (F := F) b c j k)))) = 0
    rw [normalizedAnchorGraphLift_segreMinor, map_zero, map_zero]
  have hhomotopy : ∀ i,
      MvPolynomial.eval₂ (algebraMap R L) Y
        (segreGraphHomotopyQuadratic B a i) = 0 := by
    intro i
    change (MvPolynomial.eval₂Hom (algebraMap R L) Y)
      (segreGraphHomotopyQuadratic B a i) = 0
    rw [heval]
    simp only [generic, RingHom.comp_apply]
    change algebraMap D L (Ideal.Quotient.mk P
      (normalizedAnchorGraphLift
        (MvPolynomial.aeval (segreGraphCoordinate y)
          (segreGraphHomotopyQuadratic B a i)))) = 0
    rw [normalizedAnchorGraphLift_homotopy]
    have hmem : normalizedAnchorHomotopy a weight target i ∈ P :=
      hPmin.le (normalizedAnchorHomotopy_mem_ideal_of_euler
        pivot a weight target
          (normalizedSegreGraphTarget_euler B y a heuler) i)
    have hquotient : Ideal.Quotient.mk P
        (normalizedAnchorHomotopy a weight target i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hquotient, map_zero]
  let phi := normalizedAnchorIntegralClosureFiberAlgHom pivot a weight target
    hpivot hnorm hweight P hPmin hPq hunder huP
  let Pone : PrimeSpectrum
      ((polynomialPointIdeal F 1).Fiber (integralClosure R L)) :=
    ⟨RingHom.ker phi, RingHom.ker_isPrime phi⟩
  letI : Pone.asIdeal.IsPrime := Pone.isPrime
  have hPone : Pone.asIdeal = RingHom.ker phi := rfl
  have hunique : ∀ psi : (polynomialPointIdeal F 1).Fiber
      (integralClosure R L) →ₐ[(polynomialPointIdeal F 1).ResidueField]
      (polynomialPointIdeal F 1).ResidueField, psi = phi := by
    exact normalizedAnchor_integralClosureFiber_unique
      B y pivot a hpivot hay heuler P hPmin hPq hunder huP
  have hsimple : Module.finrank (polynomialPointIdeal F 1).ResidueField
      (Localization.AtPrime Pone.asIdeal) = 1 := by
    exact normalizedAnchor_integralClosureFiber_simple
      B y pivot a hpivot hay heuler P hPmin hPq hunder huP
  exact (odd_rank_and_common_quadratic_zero_of_unique_simple_segre_anchor
    F K L phi Pone hPone hunique hsimple B a Y hY hminor hhomotopy).2

end MatrixSubspace

