import MatrixSubspace.RealClosed.IntegralClosurePlaceValuationHom
import MatrixSubspace.RealClosed.SegreTargetHomotopyBridge

set_option autoImplicit false

open Polynomial
open WithZero Multiplicative IsDedekindDomain
open scoped BigOperators

namespace MatrixSubspace

universe u v w x y

abbrev SegreSpecializationEquationIndex (sigma iota : Type*) :=
  Sum ((sigma × sigma) × (iota × iota)) sigma

noncomputable def segreSpecializationEquation
    {F : Type u} [Field F] {sigma : Type v} {iota : Type w}
    [Fintype sigma] [Fintype iota]
    (B : sigma → Matrix iota iota F) (a : sigma → F) :
    SegreSpecializationEquationIndex sigma iota →
      MvPolynomial (sigma × iota) (Polynomial F)
  | Sum.inl ⟨⟨b, c⟩, ⟨j, k⟩⟩ => segreMinorQuadratic b c j k
  | Sum.inr i => segreGraphHomotopyQuadratic B a i

theorem segreMinorQuadratic_isHomogeneous
    {F : Type u} [Field F] {sigma : Type v} {iota : Type w}
    (b c : sigma) (j k : iota) :
    (segreMinorQuadratic (F := F) b c j k).IsHomogeneous 2 := by
  change (segreMinorQuadratic (F := F) b c j k).IsWeightedHomogeneous
    (fun _ : sigma × iota ↦ 1) 2
  simpa using segreMinorQuadratic_isWeightedHomogeneous (F := F) 1 b c j k

theorem segreGraphHomotopyQuadratic_isHomogeneous
    {F : Type u} [Field F] {sigma : Type v} {iota : Type w}
    [Fintype sigma] [Fintype iota]
    (B : sigma → Matrix iota iota F) (a : sigma → F) (i : sigma) :
    (segreGraphHomotopyQuadratic B a i).IsHomogeneous 2 := by
  change (segreGraphHomotopyQuadratic B a i).IsWeightedHomogeneous
    (fun _ : sigma × iota ↦ 1) 2
  simpa using
    segreGraphHomotopyQuadratic_isWeightedHomogeneous (F := F) 1 B a i

theorem segreSpecializationEquation_isHomogeneous
    {F : Type u} [Field F] {sigma : Type v} {iota : Type w}
    [Fintype sigma] [Fintype iota]
    (B : sigma → Matrix iota iota F) (a : sigma → F)
    (e : SegreSpecializationEquationIndex sigma iota) :
    (segreSpecializationEquation B a e).IsHomogeneous 2 := by
  rcases e with ⟨⟨⟨b, c⟩, ⟨j, k⟩⟩⟩ | ⟨i⟩
  · exact segreMinorQuadratic_isHomogeneous b c j k
  · exact segreGraphHomotopyQuadratic_isHomogeneous B a i

theorem exists_common_quadratic_zero_of_integralClosure_segre_specialization
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    {sigma : Type v} {iota : Type w} [Fintype sigma] [Fintype iota]
    (place : PolynomialPointPlace F (integralClosure F[X] L) 0)
    (B : sigma → Matrix iota iota F) (a : sigma → F)
    (Y : sigma × iota → L) (hY : Y ≠ 0)
    (hminor : ∀ b c j k,
      MvPolynomial.eval₂ (algebraMap F[X] L) Y
        (segreMinorQuadratic (F := F) b c j k) = 0)
    (hhomotopy : ∀ i,
      MvPolynomial.eval₂ (algebraMap F[X] L) Y
        (segreGraphHomotopyQuadratic B a i) = 0) :
    ∃ z : iota → F, z ≠ 0 ∧
      ∀ i : sigma, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  classical
  let val := integralClosurePointPlaceAdicValuation F K L 0 place
  let coeff := integralClosurePointPlacePolynomialToValuationSubring F K L 0 place
  let specialize := integralClosurePointPlaceValuationSpecializationHom F K L 0 place
  let equation : SegreSpecializationEquationIndex sigma iota →
      MvPolynomial (sigma × iota) val.valuationSubring := fun e ↦
    MvPolynomial.map coeff (segreSpecializationEquation B a e)
  haveI : Nonempty (sigma × iota) := by
    obtain ⟨p, -⟩ := Function.ne_iff.mp hY
    exact ⟨p⟩
  have hcoeffL : (algebraMap val.valuationSubring L).comp coeff =
      algebraMap F[X] L := by
    apply RingHom.ext
    intro f
    exact integralClosurePointPlacePolynomial_inclusion F K L 0 place f
  have hcoeffF : specialize.comp coeff = Polynomial.evalRingHom 0 := by
    apply RingHom.ext
    intro f
    exact integralClosurePointPlacePolynomial_specialization F K L 0 place f
  have hequationHomogeneous : ∀ e, (equation e).IsHomogeneous 2 := by
    intro e
    exact (segreSpecializationEquation_isHomogeneous B a e).map coeff
  have hequationGeneric : ∀ e, MvPolynomial.eval₂
      (algebraMap val.valuationSubring L) Y (equation e) = 0 := by
    intro e
    rcases e with ⟨⟨⟨b, c⟩, ⟨j, k⟩⟩⟩ | ⟨i⟩
    · simpa [equation, segreSpecializationEquation,
        MvPolynomial.eval₂_map, hcoeffL] using hminor b c j k
    · simpa [equation, segreSpecializationEquation,
        MvPolynomial.eval₂_map, hcoeffL] using hhomotopy i
  obtain ⟨-, -, Z, -, -, -, hZ, hspecialized⟩ :=
    valuation_rescale_and_specialize_homogeneous_equations_to_field
      L ℤᵐ⁰ (sigma × iota) (SegreSpecializationEquationIndex sigma iota) F
      val specialize equation (fun _ ↦ 2) hequationHomogeneous Y hY hequationGeneric
  let phi : MvPolynomial (sigma × iota) (Polynomial F) →+* F :=
    MvPolynomial.eval₂Hom (Polynomial.evalRingHom 0) Z
  have hminorZ : SegreMinorRelations (fun b j ↦ Z (b, j)) := by
    intro b c j k
    have hzero := hspecialized
      (Sum.inl ⟨⟨b, c⟩, ⟨j, k⟩⟩)
    have hzero' : phi (segreMinorQuadratic (F := F) b c j k) = 0 := by
      simpa [equation, segreSpecializationEquation, phi,
        MvPolynomial.eval₂_map, hcoeffF] using hzero
    simpa only [phi, segreMinorQuadratic, map_sub, map_mul,
      MvPolynomial.eval₂Hom_X', sub_eq_zero] using hzero'
  have htargetZ : ∀ i : sigma,
      (∑ b : sigma, ∑ j : iota, ∑ k : iota,
        B i j k * Z (b, j) * Z (b, k)) = 0 := by
    intro i
    have hzero := hspecialized (Sum.inr i)
    have hhomzero : phi (segreGraphHomotopyQuadratic B a i) = 0 := by
      simpa [equation, segreSpecializationEquation, phi,
        MvPolynomial.eval₂_map, hcoeffF] using hzero
    have hparameter : phi (MvPolynomial.C Polynomial.X) = 0 := by
      simp [phi]
    have htargetzero := map_segreTargetQuadratic_eq_zero_of_homotopy
      phi B a i hparameter hhomzero
    simpa only [phi, segreTargetQuadratic, map_sum, map_mul,
      MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, MvPolynomial.eval₂Hom_X', mul_assoc] using htargetzero
  have hZcurry : (fun b j ↦ Z (b, j)) ≠ 0 := by
    intro hzero
    apply hZ
    funext p
    exact congrFun (congrFun hzero p.1) p.2
  obtain ⟨z, hz, hq⟩ := exists_common_quadratic_zero_of_segre_target
    B (fun b j ↦ Z (b, j)) hZcurry hminorZ htargetZ
  refine ⟨z, hz, ?_⟩
  intro i
  rw [← matrixQuadraticValue_eq_dotProduct]
  exact hq i

theorem odd_rank_and_common_quadratic_zero_of_unique_simple_segre_anchor
    (F K L : Type*) [Field F] [IsRealClosed F]
    [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L]
    {sigma : Type v} {iota : Type w} [Fintype sigma] [Fintype iota]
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
      (Localization.AtPrime P₁.asIdeal) = 1)
    (B : sigma → Matrix iota iota F) (a : sigma → F)
    (Y : sigma × iota → L) (hY : Y ≠ 0)
    (hminor : ∀ b c j k,
      MvPolynomial.eval₂ (algebraMap F[X] L) Y
        (segreMinorQuadratic (F := F) b c j k) = 0)
    (hhomotopy : ∀ i,
      MvPolynomial.eval₂ (algebraMap F[X] L) Y
        (segreGraphHomotopyQuadratic B a i) = 0) :
    Odd (Module.finrank F[X] (integralClosure F[X] L)) ∧
      ∃ z : iota → F, z ≠ 0 ∧
        ∀ i : sigma, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  obtain ⟨hodd, -, ⟨place⟩⟩ :=
    integralClosure_odd_rank_and_zero_place F K L phi₁ P₁
      hP₁ hunique hsimple
  exact ⟨hodd,
    exists_common_quadratic_zero_of_integralClosure_segre_specialization
      F K L place B a Y hY hminor hhomotopy⟩


end MatrixSubspace
