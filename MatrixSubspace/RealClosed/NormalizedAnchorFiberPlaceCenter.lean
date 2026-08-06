import MatrixSubspace.RealClosed.NormalizedAnchorFunctionFieldData
import MatrixSubspace.RealClosed.NormalizedAnchorValuationCenter
import MatrixSubspace.RealClosed.IntegralClosureFiberDVRUniqueness
import MatrixSubspace.RealClosed.IntegralClosurePlaceValuationLocal
import MatrixSubspace.RealClosed.LocalizationFractionField
import MatrixSubspace.RealClosed.ValuationCenterLocalLift

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace MatrixSubspace

universe u v w

theorem normalizedAnchorValuationEval_lift
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} (c : F →+* R) (s q : R) (t : σ → R)
    (p : MvPolynomial σ F) :
    normalizedAnchorValuationEval c s q t (normalizedAnchorLift p) =
      MvPolynomial.eval₂ c t p := by
  change MvPolynomial.eval₂ c (normalizedAnchorValuationAssignment s q t)
      (MvPolynomial.rename (fun i => some (some i)) p) = _
  rw [MvPolynomial.eval₂_rename]
  rfl

@[simp]
theorem normalizedAnchorValuationEval_C
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} (c : F →+* R) (s q : R) (t : σ → R) (x : F) :
    normalizedAnchorValuationEval c s q t (MvPolynomial.C x) = c x := by
  simp [normalizedAnchorValuationEval]

@[simp]
theorem normalizedAnchorValuationEval_parameter
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} (c : F →+* R) (s q : R) (t : σ → R) :
    normalizedAnchorValuationEval c s q t normalizedAnchorParameter = s := by
  simp [normalizedAnchorValuationEval, normalizedAnchorParameter,
    normalizedAnchorValuationAssignment]

@[simp]
theorem normalizedAnchorValuationEval_aux
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} (c : F →+* R) (s q : R) (t : σ → R) :
    normalizedAnchorValuationEval c s q t normalizedAnchorAux = q := by
  simp [normalizedAnchorValuationEval, normalizedAnchorAux,
    normalizedAnchorValuationAssignment]

@[simp]
theorem normalizedAnchorValuationEval_coord
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} (c : F →+* R) (s q : R) (t : σ → R) (i : σ) :
    normalizedAnchorValuationEval c s q t (normalizedAnchorCoord i) = t i := by
  simp [normalizedAnchorValuationEval, normalizedAnchorCoord,
    normalizedAnchorValuationAssignment]

theorem normalizedAnchorValuationEval_norm
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} [Fintype σ]
    (c : F →+* R) (s q : R) (t : σ → R) :
    normalizedAnchorValuationEval c s q t normalizedAnchorNorm =
      dotProduct t t := by
  classical
  simp [normalizedAnchorNorm, normalizedAnchorValuationEval,
    normalizedAnchorValuationAssignment, normalizedAnchorCoord, dotProduct,
    pow_two]

theorem normalizedAnchorValuationEval_residual
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} [Fintype σ]
    (c : F →+* R) (s q : R) (t : σ → R)
    (a : σ → F) (i : σ) :
    normalizedAnchorValuationEval c s q t (normalizedAnchorResidual a i) =
      anchorResidualValue (fun j => c (a j)) t i := by
  classical
  rw [normalizedAnchorResidual, map_sub, map_mul, map_mul,
    normalizedAnchorValuationEval_norm]
  simp [normalizedAnchorDot, normalizedAnchorValuationEval,
    normalizedAnchorValuationAssignment, normalizedAnchorCoord,
    anchorResidualValue, dotProduct, pow_two]

theorem normalizedAnchorValuationEval_target
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} {ι : Type*} [Fintype σ] [Fintype ι]
    (c : F →+* R) (s q : R) (t : σ → R)
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F) (i : σ) :
    normalizedAnchorValuationEval c s q t
        (normalizedSegreGraphTarget B y i) =
      dotProduct t t *
        anchorMatrixQuadraticValue
          (fun r : ι => fun k : ι => c (B i r k))
          (fun j => MvPolynomial.eval₂ c t (y j)) := by
  classical
  rw [normalizedSegreGraphTarget, map_mul,
    normalizedAnchorGraphLift_parameterNorm, map_mul,
    normalizedAnchorValuationEval_norm]
  have hquad : normalizedAnchorGraphLift
      (graphMatrixQuadratic (B i) y) =
      ∑ r : ι, ∑ k : ι,
        MvPolynomial.C (B i r k) * normalizedAnchorLift (y r) *
          normalizedAnchorLift (y k) := by
    simp only [graphMatrixQuadratic, map_sum, map_mul,
      normalizedAnchorGraphLift_C_C]
    simp_rw [graphKernelValue, normalizedAnchorGraphLift_map]
  rw [hquad]
  simp [anchorMatrixQuadraticValue, Matrix.mulVec, dotProduct,
    normalizedAnchorValuationEval_lift,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem normalizedAnchorValuationEval_homotopy
    {F : Type u} {R : Type v} [Field F] [CommRing R]
    {σ : Type w} {ι : Type*} [Fintype σ] [Fintype ι]
    (c : F →+* R) (s q : R) (t : σ → R)
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (a : σ → F) (i : σ) :
    normalizedAnchorValuationEval c s q t
        (normalizedAnchorHomotopy a (polynomialKernelNorm y)
          (normalizedSegreGraphTarget B y) i) =
      anchorHomotopyValue s (fun j => c (a j))
        (fun j r k => c (B j r k)) t
        (fun j => MvPolynomial.eval₂ c t (y j)) i := by
  rw [normalizedAnchorHomotopy, map_add, map_mul, map_mul, map_mul,
    map_sub, map_one, normalizedAnchorValuationEval_lift,
    normalizedAnchorValuationEval_residual,
    normalizedAnchorValuationEval_target]
  classical
  simp [normalizedAnchorValuationEval_parameter, polynomialKernelNorm,
    anchorHomotopyValue, dotProduct, pow_two]
  ring

theorem normalizedAnchor_integralClosureFiber_center
    {F : Type u} [Field F] [IsRealClosed F]
    {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (pivot : σ) (a : σ → F)
    (hpivot : a pivot = 1)
    (hay : (fun j => MvPolynomial.eval a (y j)) ≠ 0)
    (heuler : (∑ i : σ, MvPolynomial.X i *
      MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i)) = 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a
      (polynomialKernelNorm y) (normalizedSegreGraphTarget B y)).minimalPrimes)
    (hPq : P ≤ RingHom.ker
      (normalizedAnchorEval a (polynomialKernelNorm y)))
    (hunder : P.under (Polynomial F) = ⊥) :
    letI : P.IsPrime := hPmin.isPrime
    let D := NormalizedAnchorComponent F σ P
    let K := NormalizedAnchorBaseFunctionField F
    let L := NormalizedAnchorFunctionField F σ P
    letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
      ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
    letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
        (Localization.AtPrime (⊥ : Ideal D)) :=
      Localization.AtPrime.algebraOfLiesOver
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
    letI : Localization.AtPrime.IsLiesOverAlgebra
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
    letI : Algebra K L := inferInstance
    letI : Module.Finite K L :=
      normalizedAnchorFunctionField_finite pivot a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) hpivot
        (by
          simpa [normalizedAnchorNormValue, pow_two] using
            sum_sq_ne_zero_of_ne_zero a (by
              intro hzero
              have hp := congrFun hzero pivot
              rw [hpivot] at hp
              exact one_ne_zero hp))
        (by
          simpa [polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
            sum_sq_ne_zero_of_ne_zero
              (fun j => MvPolynomial.eval a (y j)) hay)
        P hPmin hPq hunder
    ∀ psi : (polynomialPointIdeal F 1).Fiber
        (integralClosure F[X] L) →ₐ[(polynomialPointIdeal F 1).ResidueField]
        (polynomialPointIdeal F 1).ResidueField,
      ∃ g : D →+* integralClosureFiberValuationSubring F K L 1 psi,
        (algebraMap (integralClosureFiberValuationSubring F K L 1 psi) L).comp g =
          algebraMap D L ∧
        (RingHom.ker (normalizedAnchorEval a (polynomialKernelNorm y))).map
            (Ideal.Quotient.mk P) =
          (IsLocalRing.maximalIdeal
            (integralClosureFiberValuationSubring F K L 1 psi)).comap g ∧
        ∀ c : F, integralClosureFiberSpecialize F K L 1 psi
          (g (Ideal.Quotient.mk P (MvPolynomial.C c))) = c := by
  classical
  letI : P.IsPrime := hPmin.isPrime
  let D := NormalizedAnchorComponent F σ P
  let K := NormalizedAnchorBaseFunctionField F
  let L := NormalizedAnchorFunctionField F σ P
  letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
    ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
      (Localization.AtPrime (⊥ : Ideal D)) :=
    Localization.AtPrime.algebraOfLiesOver
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
  letI : Localization.AtPrime.IsLiesOverAlgebra
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
  letI : Algebra K L := inferInstance
  have hnorm : normalizedAnchorNormValue a ≠ 0 := by
    simpa [normalizedAnchorNormValue, pow_two] using
      sum_sq_ne_zero_of_ne_zero a (by
        intro hzero
        have hp := congrFun hzero pivot
        rw [hpivot] at hp
        exact one_ne_zero hp)
  have hweight : MvPolynomial.eval a (polynomialKernelNorm y) ≠ 0 := by
    simpa [polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
      sum_sq_ne_zero_of_ne_zero (fun j => MvPolynomial.eval a (y j)) hay
  letI : Module.Finite K L :=
    normalizedAnchorFunctionField_finite pivot a (polynomialKernelNorm y)
      (normalizedSegreGraphTarget B y) hpivot hnorm hweight
      P hPmin hPq hunder
  dsimp only
  intro psi
  let place := integralClosureFiberPlace F K L 1 psi
  let val := integralClosurePointPlaceAdicValuation F K L 1 place
  let V := val.valuationSubring
  let specialize : V →+* F :=
    integralClosurePointPlaceValuationSpecializationHom F K L 1 place
  let polyV : F[X] →+* V :=
    integralClosurePointPlacePolynomialToValuationSubring F K L 1 place
  let cV : F →+* V := polyV.comp Polynomial.C
  let sV : V := polyV Polynomial.X
  let aV : σ → V := fun i => cV (a i)
  let BV : σ → Matrix ι ι V := fun i r k => cV (B i r k)
  let yV : ι → MvPolynomial σ V := fun j => MvPolynomial.map cV (y j)
  let t : σ → L := fun i => algebraMap D L
    (Ideal.Quotient.mk P (normalizedAnchorCoord i))
  let u : L := algebraMap D L (Ideal.Quotient.mk P normalizedAnchorAux)
  let z : ι → L := fun j => MvPolynomial.eval₂ (algebraMap V L) t (yV j)
  letI : IsLocalHom specialize :=
    integralClosurePointPlaceValuationSpecializationHom_isLocalHom
      F K L 1 place
  have hcF : ∀ d : F, specialize (cV d) = d := by
    intro d
    change integralClosurePointPlaceValuationSpecializationHom F K L 1 place
      (integralClosurePointPlacePolynomialToValuationSubring
        F K L 1 place (Polynomial.C d)) = d
    calc
      _ = (Polynomial.C d).eval 1 :=
        integralClosurePointPlacePolynomial_specialization
          F K L 1 place (Polynomial.C d)
      _ = d := by simp
  have hsF : specialize sV = 1 := by
    change integralClosurePointPlaceValuationSpecializationHom F K L 1 place
      (integralClosurePointPlacePolynomialToValuationSubring
        F K L 1 place Polynomial.X) = 1
    calc
      _ = Polynomial.X.eval 1 :=
        integralClosurePointPlacePolynomial_specialization
          F K L 1 place Polynomial.X
      _ = 1 := by simp
  have hpolyL : ∀ f : F[X], (polyV f : L) = algebraMap F[X] L f := by
    intro f
    exact integralClosurePointPlacePolynomial_inclusion F K L 1 place f
  have hbaseC : ∀ d : F, algebraMap F[X] D (Polynomial.C d) =
      Ideal.Quotient.mk P (MvPolynomial.C d) := by
    intro d
    change Ideal.Quotient.mk P
      (algebraMap F[X] (MvPolynomial (NormalizedAnchorIndex σ) F)
        (Polynomial.C d)) = _
    rw [normalizedAnchor_algebraMap_C]
  have hbaseX : algebraMap F[X] D Polynomial.X =
      Ideal.Quotient.mk P normalizedAnchorParameter := by
    change Ideal.Quotient.mk P
      (algebraMap F[X] (MvPolynomial (NormalizedAnchorIndex σ) F)
        Polynomial.X) = _
    rw [normalizedAnchor_algebraMap_X]
  have hcL : ∀ d : F, (cV d : L) =
      algebraMap D L (Ideal.Quotient.mk P (MvPolynomial.C d)) := by
    intro d
    calc
      (cV d : L) = algebraMap F[X] L (Polynomial.C d) := hpolyL _
      _ = algebraMap D L (algebraMap F[X] D (Polynomial.C d)) :=
        (IsScalarTower.algebraMap_apply F[X] D L (Polynomial.C d)).symm
      _ = algebraMap D L
          (Ideal.Quotient.mk P (MvPolynomial.C d)) := by rw [hbaseC]
  have hsL : (sV : L) =
      algebraMap D L (Ideal.Quotient.mk P normalizedAnchorParameter) := by
    calc
      (sV : L) = algebraMap F[X] L Polynomial.X := hpolyL _
      _ = algebraMap D L (algebraMap F[X] D Polynomial.X) :=
        (IsScalarTower.algebraMap_apply F[X] D L Polynomial.X).symm
      _ = algebraMap D L
          (Ideal.Quotient.mk P normalizedAnchorParameter) := by rw [hbaseX]
  let cL : F →+* L := (algebraMap V L).comp cV
  let chartEval : MvPolynomial (NormalizedAnchorIndex σ) F →+* L :=
    normalizedAnchorValuationEval cL (sV : L) u t
  have hchart : chartEval =
      (algebraMap D L).comp (Ideal.Quotient.mk P) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simpa [chartEval, cL, normalizedAnchorValuationEval] using hcL d
    · intro k
      rcases k with _ | (_ | i)
      · change normalizedAnchorValuationEval cL (sV : L) u t
          normalizedAnchorParameter = _
        rw [normalizedAnchorValuationEval_parameter]
        exact hsL
      · change normalizedAnchorValuationEval cL (sV : L) u t
          normalizedAnchorAux = _
        rw [normalizedAnchorValuationEval_aux]
        rfl
      · change normalizedAnchorValuationEval cL (sV : L) u t
          (normalizedAnchorCoord i) = _
        rw [normalizedAnchorValuationEval_coord]
        rfl
  have hzero_of_mem : ∀ {p : MvPolynomial (NormalizedAnchorIndex σ) F},
      p ∈ P → chartEval p = 0 := by
    intro p hp
    rw [hchart, RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hrelation : ∀ r : Option (Option {i : σ // i ≠ pivot}),
      normalizedAnchorRelation pivot a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) r ∈ P := by
    intro r
    exact hPmin.le (Ideal.subset_span (Set.mem_range_self r))
  have htpivot : t pivot = 1 := by
    have hzero := hzero_of_mem (hrelation (some none))
    change chartEval (normalizedAnchorCoord pivot - 1) = 0 at hzero
    rw [map_sub, map_one] at hzero
    rw [show chartEval (normalizedAnchorCoord pivot) = t pivot by
      simp [chartEval]] at hzero
    exact sub_eq_zero.mp hzero
  have hzOrig : ∀ j, z j = MvPolynomial.eval₂ cL t (y j) := by
    intro j
    change MvPolynomial.eval₂ (algebraMap V L) t
      (MvPolynomial.map cV (y j)) = MvPolynomial.eval₂ cL t (y j)
    rw [MvPolynomial.eval₂_map]
  have hweightEval : MvPolynomial.eval₂ cL t (polynomialKernelNorm y) =
      dotProduct z z := by
    classical
    simp [polynomialKernelNorm, dotProduct, hzOrig, pow_two]
  have hinverse : u * (dotProduct t t * dotProduct z z) = 1 := by
    have hzero := hzero_of_mem (hrelation none)
    change chartEval
      (normalizedAnchorAux *
        (normalizedAnchorNorm * normalizedAnchorLift (polynomialKernelNorm y)) - 1) =
      0 at hzero
    rw [map_sub, map_mul, map_mul, map_one,
      normalizedAnchorValuationEval_norm,
      normalizedAnchorValuationEval_lift, hweightEval] at hzero
    rw [show chartEval normalizedAnchorAux = u by simp [chartEval]] at hzero
    exact sub_eq_zero.mp hzero
  have heulerNormalized :
      (∑ i : σ, normalizedAnchorCoord i *
        normalizedAnchorHomotopy a (polynomialKernelNorm y)
          (normalizedSegreGraphTarget B y) i) = 0 :=
    normalizedSegreGraphTarget_euler B y a heuler
  have heq : ∀ i : σ,
      anchorHomotopyValue (sV : L) (fun j => (aV j : L))
        (fun j r k => (BV j r k : L)) t z i = 0 := by
    intro i
    have hmem : normalizedAnchorHomotopy a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) i ∈ P :=
      hPmin.le (normalizedAnchorHomotopy_mem_ideal_of_euler
        pivot a (polynomialKernelNorm y) (normalizedSegreGraphTarget B y)
        heulerNormalized i)
    have hzero := hzero_of_mem hmem
    rw [normalizedAnchorValuationEval_homotopy] at hzero
    have hzfun : (fun j => MvPolynomial.eval₂ cL t (y j)) = z := by
      funext j
      exact (hzOrig j).symm
    rw [hzfun] at hzero
    simpa [chartEval, cL, aV, BV] using hzero
  have hcomp : specialize.comp cV = RingHom.id F := by
    apply RingHom.ext
    exact hcF
  have haVF : ∀ i, specialize (aV i) = a i := by
    intro i
    exact hcF (a i)
  have hyVF : ∀ j, MvPolynomial.eval₂ specialize
      (fun i => specialize (aV i)) (yV j) =
      MvPolynomial.eval a (y j) := by
    intro j
    change MvPolynomial.eval₂ specialize (fun i => specialize (aV i))
      (MvPolynomial.map cV (y j)) = _
    rw [MvPolynomial.eval₂_map, hcomp]
    simp [haVF, MvPolynomial.eval₂_id]
  have hyanchorV : (fun j => MvPolynomial.eval₂ specialize
      (fun i => specialize (aV i)) (yV j)) ≠ 0 := by
    intro hzero
    apply hay
    funext j
    rw [← hyVF j]
    exact congrFun hzero j
  have haPivotV : specialize (aV pivot) = 1 := by
    rw [haVF, hpivot]
  obtain ⟨tV, zV, uV, htVL, htVF, hzVL, hzVF, huVL, huVF⟩ :=
    valuation_homotopy_anchor_coordinates_aux F L
      (WithZero (Multiplicative ℤ)) σ ι val specialize
      sV hsF aV pivot haPivotV BV yV t z u htpivot
      (fun j => rfl) hyanchorV hinverse heq
  have hnormAnchor : dotProduct (fun i => specialize (aV i))
      (fun i => specialize (aV i)) = normalizedAnchorNormValue a := by
    simp [dotProduct, normalizedAnchorNormValue, haVF, pow_two]
  have hnormKernel : dotProduct
      (fun j => MvPolynomial.eval₂ specialize
        (fun i => specialize (aV i)) (yV j))
      (fun j => MvPolynomial.eval₂ specialize
        (fun i => specialize (aV i)) (yV j)) =
      MvPolynomial.eval a (polynomialKernelNorm y) := by
    simp [dotProduct, polynomialKernelNorm, hyVF, pow_two]
  have huF : specialize uV =
      normalizedAnchorAuxValue a (polynomialKernelNorm y) := by
    rw [huVF, hnormAnchor, hnormKernel]
    rfl
  have htF : ∀ i, specialize (tV i) = a i := by
    intro i
    rw [htVF i, haVF i]
  obtain ⟨g, hgL, hcenter, hgF⟩ :=
    normalizedAnchor_component_center_of_integral_coordinates
      F L σ P V specialize cV sV uV tV a (polynomialKernelNorm y)
      hcL hsL huVL htVL hcF hsF huF htF hPq
  refine ⟨g, hgL, hcenter, ?_⟩
  intro d
  change specialize (g (Ideal.Quotient.mk P (MvPolynomial.C d))) = d
  exact hgF d

theorem normalizedAnchor_integralClosureFiber_localLift
    {F : Type u} [Field F] [IsRealClosed F]
    {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (pivot : σ) (a : σ → F)
    (hpivot : a pivot = 1)
    (hay : (fun j => MvPolynomial.eval a (y j)) ≠ 0)
    (heuler : (∑ i : σ, MvPolynomial.X i *
      MvPolynomial.aeval (segreGraphCoordinate y)
        (segreGraphHomotopyQuadratic B a i)) = 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a
      (polynomialKernelNorm y) (normalizedSegreGraphTarget B y)).minimalPrimes)
    (hPq : P ≤ RingHom.ker
      (normalizedAnchorEval a (polynomialKernelNorm y)))
    (hunder : P.under (Polynomial F) = ⊥) :
    letI : P.IsPrime := hPmin.isPrime
    let D := NormalizedAnchorComponent F σ P
    let K := NormalizedAnchorBaseFunctionField F
    let L := NormalizedAnchorFunctionField F σ P
    let q := RingHom.ker (normalizedAnchorEval a (polynomialKernelNorm y))
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : q.IsPrime := RingHom.ker_isPrime _
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    let A := Localization.AtPrime qbar
    letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
      ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
    letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
        (Localization.AtPrime (⊥ : Ideal D)) :=
      Localization.AtPrime.algebraOfLiesOver
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
    letI : Localization.AtPrime.IsLiesOverAlgebra
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
    letI : Algebra K L := inferInstance
    letI : Module.Finite K L :=
      normalizedAnchorFunctionField_finite pivot a (polynomialKernelNorm y)
        (normalizedSegreGraphTarget B y) hpivot
        (by
          simpa [normalizedAnchorNormValue, pow_two] using
            sum_sq_ne_zero_of_ne_zero a (by
              intro hzero
              have hp := congrFun hzero pivot
              rw [hpivot] at hp
              exact one_ne_zero hp))
        (by
          simpa [polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
            sum_sq_ne_zero_of_ne_zero
              (fun j => MvPolynomial.eval a (y j)) hay)
        P hPmin hPq hunder
    ∀ psi : (polynomialPointIdeal F 1).Fiber
        (integralClosure F[X] L) →ₐ[(polynomialPointIdeal F 1).ResidueField]
        (polynomialPointIdeal F 1).ResidueField,
      ∃ lift : A →+* integralClosureFiberValuationSubring F K L 1 psi,
        IsLocalHom lift ∧
        (algebraMap (integralClosureFiberValuationSubring F K L 1 psi) L).comp
            lift =
          LocalizationFractionField.atPrimeToFractionField D L qbar ∧
        ∀ d : F, integralClosureFiberSpecialize F K L 1 psi
          (lift (algebraMap F A d)) = d := by
  classical
  letI : P.IsPrime := hPmin.isPrime
  let D := NormalizedAnchorComponent F σ P
  let K := NormalizedAnchorBaseFunctionField F
  let L := NormalizedAnchorFunctionField F σ P
  let q := RingHom.ker (normalizedAnchorEval a (polynomialKernelNorm y))
  let qbar := q.map (Ideal.Quotient.mk P)
  letI : q.IsPrime := RingHom.ker_isPrime _
  letI : qbar.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  let A := Localization.AtPrime qbar
  letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
    ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
      (Localization.AtPrime (⊥ : Ideal D)) :=
    Localization.AtPrime.algebraOfLiesOver
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
  letI : Localization.AtPrime.IsLiesOverAlgebra
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
  letI : Algebra K L := inferInstance
  have hnorm : normalizedAnchorNormValue a ≠ 0 := by
    simpa [normalizedAnchorNormValue, pow_two] using
      sum_sq_ne_zero_of_ne_zero a (by
        intro hzero
        have hp := congrFun hzero pivot
        rw [hpivot] at hp
        exact one_ne_zero hp)
  have hweight : MvPolynomial.eval a (polynomialKernelNorm y) ≠ 0 := by
    simpa [polynomialKernelNorm, MvPolynomial.eval_sum, pow_two] using
      sum_sq_ne_zero_of_ne_zero (fun j => MvPolynomial.eval a (y j)) hay
  letI : Module.Finite K L :=
    normalizedAnchorFunctionField_finite pivot a (polynomialKernelNorm y)
      (normalizedSegreGraphTarget B y) hpivot hnorm hweight
      P hPmin hPq hunder
  dsimp only
  intro psi
  obtain ⟨g, hgL, hcenter, hgF⟩ :=
    normalizedAnchor_integralClosureFiber_center B y pivot a hpivot hay heuler
      P hPmin hPq hunder psi
  let V := integralClosureFiberValuationSubring F K L 1 psi
  let lift : A →+* V :=
    ValuationCenterLocalLift.atPrimeLift D L V qbar g hcenter
  have hliftLocal : IsLocalHom lift :=
    ValuationCenterLocalLift.atPrimeLift_isLocalHom
      D L V qbar g hcenter
  have hliftL : (algebraMap V L).comp lift =
      LocalizationFractionField.atPrimeToFractionField D L qbar := by
    have h := ValuationCenterLocalLift.valuation_inclusion_comp_atPrimeLift
      D L V qbar g hcenter hgL
    simpa [lift, LocalizationFractionField.atPrimeToFractionField] using h
  have hFD : ∀ d : F, algebraMap F D d =
      Ideal.Quotient.mk P (MvPolynomial.C d) := by
    intro d
    rfl
  refine ⟨lift, hliftLocal, hliftL, ?_⟩
  intro d
  calc
    integralClosureFiberSpecialize F K L 1 psi
        (lift (algebraMap F A d)) =
      integralClosureFiberSpecialize F K L 1 psi
        (lift (algebraMap D A (algebraMap F D d))) := by
          rw [IsScalarTower.algebraMap_apply F D A]
    _ = integralClosureFiberSpecialize F K L 1 psi
        (g (algebraMap F D d)) := by
      apply congrArg (integralClosureFiberSpecialize F K L 1 psi)
      exact DFunLike.congr_fun
        (ValuationCenterLocalLift.atPrimeLift_comp
          D L V qbar g hcenter) (algebraMap F D d)
    _ = integralClosureFiberSpecialize F K L 1 psi
        (g (Ideal.Quotient.mk P (MvPolynomial.C d))) := by rw [hFD]
    _ = d := hgF d

end MatrixSubspace

