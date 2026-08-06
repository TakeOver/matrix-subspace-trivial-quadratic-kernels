import MatrixSubspace.RealClosed.NormalizedSegreGraphChart
import MatrixSubspace.RealClosed.NormalizedHomotopyAllEquations
import MatrixSubspace.RealClosed.ValuationProjectiveSpecialization
import MatrixSubspace.RealClosed.SemirealValuationNorm

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w x

noncomputable def anchorResidualValue
    {R : Type u} [CommRing R] {σ : Type v} [Fintype σ]
    (a t : σ → R) (i : σ) : R :=
  a i * dotProduct t t - dotProduct a t * t i

noncomputable def anchorMatrixQuadraticValue
    {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]
    (B : Matrix ι ι R) (z : ι → R) : R :=
  dotProduct z (Matrix.mulVec B z)

noncomputable def anchorHomotopyValue
    {R : Type u} [CommRing R]
    {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (s : R) (a : σ → R) (B : σ → Matrix ι ι R)
    (t : σ → R) (z : ι → R) (i : σ) : R :=
  s * dotProduct z z * anchorResidualValue a t i +
    (1 - s) * dotProduct t t * anchorMatrixQuadraticValue (B i) z

theorem anchorResidualValue_smul
    {R : Type u} [CommRing R] {σ : Type v} [Fintype σ]
    (a t : σ → R) (c : R) (i : σ) :
    anchorResidualValue a (c • t) i =
      c ^ 2 * anchorResidualValue a t i := by
  simp [anchorResidualValue, pow_two, smul_eq_mul]
  ring

theorem anchorMatrixQuadraticValue_smul
    {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]
    (B : Matrix ι ι R) (z : ι → R) (c : R) :
    anchorMatrixQuadraticValue B (c • z) =
      c ^ 2 * anchorMatrixQuadraticValue B z := by
  simp [anchorMatrixQuadraticValue, Matrix.mulVec_smul,
    pow_two, smul_eq_mul]
  ring

theorem anchorHomotopyValue_smul
    {R : Type u} [CommRing R]
    {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (s : R) (a : σ → R) (B : σ → Matrix ι ι R)
    (t : σ → R) (z : ι → R) (c d : R) (i : σ) :
    anchorHomotopyValue s a B (c • t) (d • z) i =
      c ^ 2 * d ^ 2 * anchorHomotopyValue s a B t z i := by
  simp [anchorHomotopyValue, anchorResidualValue_smul,
    anchorMatrixQuadraticValue_smul, pow_two, smul_eq_mul]
  ring

theorem map_anchorHomotopyValue
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {σ : Type w} {ι : Type x} [Fintype σ] [Fintype ι]
    (f : R →+* S) (s : R) (a : σ → R)
    (B : σ → Matrix ι ι R) (t : σ → R) (z : ι → R) (i : σ) :
    f (anchorHomotopyValue s a B t z i) =
      anchorHomotopyValue (f s) (fun j => f (a j))
        (fun j r c => f (B j r c))
        (fun j => f (t j)) (fun k => f (z k)) i := by
  classical
  simp [anchorHomotopyValue, anchorResidualValue,
    anchorMatrixQuadraticValue, dotProduct, Matrix.mulVec]

theorem anchorResidual_zero_implies_proportional
    {E : Type u} [Field E] [IsSemireal E]
    {σ : Type v} [Fintype σ]
    (a t : σ → E) (ht : t ≠ 0)
    (hres : ∀ i : σ,
      a i * dotProduct t t - dotProduct a t * t i = 0) :
    a = (dotProduct a t / dotProduct t t) • t := by
  have hnorm : dotProduct t t ≠ 0 := by
    simpa [dotProduct, pow_two] using sum_sq_ne_zero_of_ne_zero t ht
  funext i
  change a i = (dotProduct a t / dotProduct t t) * t i
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hnorm).2
  exact sub_eq_zero.mp (hres i)

theorem anchorResidual_zero_implies_pivot_ne_zero
    {E : Type u} [Field E] [IsSemireal E]
    {σ : Type v} [Fintype σ]
    (a t : σ → E) (pivot : σ) (ha : a pivot = 1)
    (ht : t ≠ 0)
    (hres : ∀ i : σ,
      a i * dotProduct t t - dotProduct a t * t i = 0) :
    t pivot ≠ 0 := by
  have hprop := anchorResidual_zero_implies_proportional a t ht hres
  intro hzero
  have hp := congrFun hprop pivot
  rw [ha, Pi.smul_apply, smul_eq_mul, hzero, mul_zero] at hp
  exact one_ne_zero hp

theorem anchorResidual_normalized_ratio_eq
    {E : Type u} [Field E] [IsSemireal E]
    {σ : Type v} [Fintype σ]
    (a t : σ → E) (pivot : σ) (ha : a pivot = 1)
    (ht : t ≠ 0)
    (hres : ∀ i : σ,
      a i * dotProduct t t - dotProduct a t * t i = 0) :
    ∀ i : σ, t i / t pivot = a i := by
  have hprop := anchorResidual_zero_implies_proportional a t ht hres
  have htp := anchorResidual_zero_implies_pivot_ne_zero
    a t pivot ha ht hres
  intro i
  let c : E := dotProduct a t / dotProduct t t
  have hp : c * t pivot = 1 := by
    have := congrFun hprop pivot
    simpa [c, ha] using this.symm
  have hi : c * t i = a i := by
    have := congrFun hprop i
    simpa [c] using this.symm
  calc
    t i / t pivot = (c * t pivot) * (t i / t pivot) := by rw [hp, one_mul]
    _ = c * t i := by field_simp
    _ = a i := hi

theorem valuation_homotopy_anchor_coordinates
    (F L Gamma σ ι : Type*) [Field F] [IsSemireal F]
    [Field L] [LinearOrderedCommGroupWithZero Gamma]
    [Fintype σ] [Fintype ι]
    (val : Valuation L Gamma)
    (specialize : val.valuationSubring →+* F)
    [IsLocalHom specialize]
    (s : val.valuationSubring) (hs : specialize s = 1)
    (a : σ → val.valuationSubring) (pivot : σ)
    (ha : specialize (a pivot) = 1)
    (B : σ → Matrix ι ι val.valuationSubring)
    (t : σ → L) (z : ι → L)
    (htpivot : t pivot = 1) (hz : z ≠ 0)
    (heq : ∀ i : σ,
      anchorHomotopyValue (s : L) (fun j => (a j : L))
        (fun j r c => (B j r c : L)) t z i = 0) :
    ∃ tV : σ → val.valuationSubring,
      (∀ i, (tV i : L) = t i) ∧
      ∀ i, specialize (tV i) = specialize (a i) := by
  classical
  letI : Nonempty σ := ⟨pivot⟩
  have hiota : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    exact hz (Subsingleton.elim z 0)
  letI : Nonempty ι := hiota
  let emptyPolynomialσ : Empty →
      MvPolynomial σ val.valuationSubring := fun e => nomatch e
  let emptyDegreeσ : Empty → ℕ := fun e => nomatch e
  obtain ⟨jt, xt, T, htj, hxt, hT, hT0, -⟩ :=
    valuation_rescale_and_specialize_homogeneous_equations_to_field
      L Gamma σ Empty F val specialize emptyPolynomialσ emptyDegreeσ
      (fun e : Empty => nomatch e) t (by
        intro htzero
        have := congrFun htzero pivot
        rw [htpivot] at this
        exact one_ne_zero this)
      (fun e : Empty => nomatch e)
  let emptyPolynomialι : Empty →
      MvPolynomial ι val.valuationSubring := fun e => nomatch e
  let emptyDegreeι : Empty → ℕ := fun e => nomatch e
  obtain ⟨jz, xz, Z, hzj, hxz, hZ, hZ0, -⟩ :=
    valuation_rescale_and_specialize_homogeneous_equations_to_field
      L Gamma ι Empty F val specialize emptyPolynomialι emptyDegreeι
      (fun e : Empty => nomatch e) z hz
      (fun e : Empty => nomatch e)
  have hscaled : ∀ i : σ,
      anchorHomotopyValue (s : L) (fun j => (a j : L))
        (fun j r c => (B j r c : L))
        (fun j => (xt j : L)) (fun k => (xz k : L)) i = 0 := by
    intro i
    have hscale := anchorHomotopyValue_smul
      (s : L) (fun j => (a j : L))
      (fun j r c => (B j r c : L)) t z
      (t jt)⁻¹ (z jz)⁻¹ i
    have htfun : (fun j => (xt j : L)) = (t jt)⁻¹ • t := by
      funext j
      rw [hxt j]
      simp [div_eq_mul_inv, mul_comm]
    have hzfun : (fun k => (xz k : L)) = (z jz)⁻¹ • z := by
      funext k
      rw [hxz k]
      simp [div_eq_mul_inv, mul_comm]
    rw [← htfun, ← hzfun, heq i, mul_zero] at hscale
    exact hscale
  have hscaledV : ∀ i : σ,
      anchorHomotopyValue s a B xt xz i = 0 := by
    intro i
    apply (show Function.Injective
      (algebraMap val.valuationSubring L) from fun x y h => Subtype.ext h)
    rw [map_zero, map_anchorHomotopyValue]
    exact hscaled i
  have hres : ∀ i : σ,
      specialize (a i) * dotProduct T T -
        dotProduct (fun j => specialize (a j)) T * T i = 0 := by
    intro i
    have hmap := congrArg specialize (hscaledV i)
    rw [map_zero, map_anchorHomotopyValue] at hmap
    have htfun : (fun j => specialize (xt j)) = T := by
      funext j
      exact (hT j).symm
    have hzfun : (fun k => specialize (xz k)) = Z := by
      funext k
      exact (hZ k).symm
    rw [htfun, hzfun, hs] at hmap
    simp [anchorHomotopyValue, anchorResidualValue] at hmap
    have hnormZ : dotProduct Z Z ≠ 0 := by
      simpa [dotProduct, pow_two] using sum_sq_ne_zero_of_ne_zero Z hZ0
    exact hmap.resolve_left hnormZ
  have hTp : T pivot ≠ 0 :=
    anchorResidual_zero_implies_pivot_ne_zero
      (fun i => specialize (a i)) T pivot ha hT0 hres
  have hxtp : specialize (xt pivot) ≠ 0 := by
    rw [← hT pivot]
    exact hTp
  have hunit : IsUnit (xt pivot) :=
    isUnit_of_map_unit specialize (xt pivot)
      ((isUnit_iff_ne_zero).2 hxtp)
  let tV : σ → val.valuationSubring := fun i =>
    divideByUnit val.valuationSubring (xt i) (xt pivot) hunit
  refine ⟨tV, ?_, ?_⟩
  · intro i
    calc
      ((divideByUnit val.valuationSubring
          (xt i) (xt pivot) hunit : val.valuationSubring) : L) =
          (xt i : L) / (xt pivot : L) :=
        map_divideByUnit val.valuationSubring L (xt i) (xt pivot) hunit
      _ = (t i / t jt) / (t pivot / t jt) := by rw [hxt i, hxt pivot]
      _ = t i := by rw [htpivot]; field_simp
  · intro i
    letI : Algebra val.valuationSubring F := specialize.toAlgebra
    change specialize (divideByUnit val.valuationSubring
      (xt i) (xt pivot) hunit) = specialize (a i)
    rw [show specialize = algebraMap val.valuationSubring F from rfl,
      map_divideByUnit]
    change specialize (xt i) / specialize (xt pivot) = specialize (a i)
    rw [← hT i, ← hT pivot]
    exact anchorResidual_normalized_ratio_eq
      (fun j => specialize (a j)) T pivot ha hT0 hres i

theorem valuation_homotopy_anchor_coordinates_aux
    (F L Gamma σ ι : Type*) [Field F] [IsSemireal F]
    [Field L] [LinearOrderedCommGroupWithZero Gamma]
    [Fintype σ] [Fintype ι]
    (val : Valuation L Gamma)
    (specialize : val.valuationSubring →+* F)
    [IsLocalHom specialize]
    (s : val.valuationSubring) (hs : specialize s = 1)
    (a : σ → val.valuationSubring) (pivot : σ)
    (ha : specialize (a pivot) = 1)
    (B : σ → Matrix ι ι val.valuationSubring)
    (y : ι → MvPolynomial σ val.valuationSubring)
    (t : σ → L) (z : ι → L) (u : L)
    (htpivot : t pivot = 1)
    (hzEval : ∀ j, z j = MvPolynomial.eval₂
      (algebraMap val.valuationSubring L) t (y j))
    (hyanchor : (fun j => MvPolynomial.eval₂ specialize
      (fun i => specialize (a i)) (y j)) ≠ 0)
    (hinverse : u * (dotProduct t t * dotProduct z z) = 1)
    (heq : ∀ i : σ,
      anchorHomotopyValue (s : L) (fun j => (a j : L))
        (fun j r c => (B j r c : L)) t z i = 0) :
    ∃ (tV : σ → val.valuationSubring)
      (zV : ι → val.valuationSubring) (uV : val.valuationSubring),
      (∀ i, (tV i : L) = t i) ∧
      (∀ i, specialize (tV i) = specialize (a i)) ∧
      (∀ j, (zV j : L) = z j) ∧
      (∀ j, specialize (zV j) = MvPolynomial.eval₂ specialize
        (fun i => specialize (a i)) (y j)) ∧
      (uV : L) = u ∧
      specialize uV =
        (dotProduct (fun i => specialize (a i))
            (fun i => specialize (a i)) *
          dotProduct
            (fun j => MvPolynomial.eval₂ specialize
              (fun i => specialize (a i)) (y j))
            (fun j => MvPolynomial.eval₂ specialize
              (fun i => specialize (a i)) (y j)))⁻¹ := by
  classical
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, dotProduct_zero, mul_zero, mul_zero] at hinverse
    exact zero_ne_one hinverse
  obtain ⟨tV, htVL, htVF⟩ :=
    valuation_homotopy_anchor_coordinates F L Gamma σ ι val specialize
      s hs a pivot ha B t z htpivot hz heq
  let zV : ι → val.valuationSubring := fun j =>
    MvPolynomial.eval₂ (RingHom.id val.valuationSubring) tV (y j)
  have hzVL : ∀ j, (zV j : L) = z j := by
    intro j
    change algebraMap val.valuationSubring L
      (MvPolynomial.eval₂ (RingHom.id val.valuationSubring) tV (y j)) = z j
    rw [MvPolynomial.hom_eval₂]
    change MvPolynomial.eval₂ (algebraMap val.valuationSubring L)
      (fun i => (tV i : L)) (y j) = z j
    have htfun : (fun i => (tV i : L)) = t := by
      funext i
      exact htVL i
    rw [htfun, ← hzEval j]
  have hzVF : ∀ j, specialize (zV j) = MvPolynomial.eval₂ specialize
      (fun i => specialize (a i)) (y j) := by
    intro j
    change specialize
      (MvPolynomial.eval₂ (RingHom.id val.valuationSubring) tV (y j)) = _
    rw [MvPolynomial.hom_eval₂]
    change MvPolynomial.eval₂ specialize
      (fun i => specialize (tV i)) (y j) = _
    have htfun : (fun i => specialize (tV i)) =
        fun i => specialize (a i) := by
      funext i
      exact htVF i
    rw [htfun]
  let denomV : val.valuationSubring :=
    dotProduct tV tV * dotProduct zV zV
  have hdenomSpec : specialize denomV =
      dotProduct (fun i => specialize (a i))
          (fun i => specialize (a i)) *
        dotProduct
          (fun j => MvPolynomial.eval₂ specialize
            (fun i => specialize (a i)) (y j))
          (fun j => MvPolynomial.eval₂ specialize
            (fun i => specialize (a i)) (y j)) := by
    simp only [denomV, map_mul]
    simp [dotProduct, htVF, hzVF]
  have ha0 : (fun i => specialize (a i)) ≠ 0 := by
    intro hzero
    have hp := congrFun hzero pivot
    rw [ha] at hp
    exact one_ne_zero hp
  have hnorma : dotProduct (fun i => specialize (a i))
      (fun i => specialize (a i)) ≠ 0 := by
    simpa [dotProduct, pow_two] using
      sum_sq_ne_zero_of_ne_zero (fun i => specialize (a i)) ha0
  have hnormy : dotProduct
      (fun j => MvPolynomial.eval₂ specialize
        (fun i => specialize (a i)) (y j))
      (fun j => MvPolynomial.eval₂ specialize
        (fun i => specialize (a i)) (y j)) ≠ 0 := by
    simpa [dotProduct, pow_two] using
      sum_sq_ne_zero_of_ne_zero
        (fun j => MvPolynomial.eval₂ specialize
          (fun i => specialize (a i)) (y j)) hyanchor
  have hdenomSpec0 : specialize denomV ≠ 0 := by
    rw [hdenomSpec]
    exact mul_ne_zero hnorma hnormy
  have hdenomUnit : IsUnit denomV :=
    isUnit_of_map_unit specialize denomV
      ((isUnit_iff_ne_zero).2 hdenomSpec0)
  let uV : val.valuationSubring :=
    divideByUnit val.valuationSubring 1 denomV hdenomUnit
  have hdenomL : (denomV : L) = dotProduct t t * dotProduct z z := by
    have htDot : algebraMap val.valuationSubring L (dotProduct tV tV) =
        dotProduct t t := by
      simp [dotProduct, htVL]
    have hzDot : algebraMap val.valuationSubring L (dotProduct zV zV) =
        dotProduct z z := by
      simp [dotProduct, hzVL]
    change algebraMap val.valuationSubring L
      (dotProduct tV tV * dotProduct zV zV) = _
    rw [map_mul, htDot, hzDot]
  have hdenomL0 : dotProduct t t * dotProduct z z ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hinverse
    exact zero_ne_one hinverse
  have huVL : (uV : L) = u := by
    calc
      (uV : L) = (1 : L) / (denomV : L) :=
        map_divideByUnit val.valuationSubring L 1 denomV hdenomUnit
      _ = 1 / (dotProduct t t * dotProduct z z) := by rw [hdenomL]
      _ = u := by
        symm
        exact (eq_div_iff hdenomL0).2 hinverse
  have huVF : specialize uV =
      (dotProduct (fun i => specialize (a i))
            (fun i => specialize (a i)) *
          dotProduct
            (fun j => MvPolynomial.eval₂ specialize
              (fun i => specialize (a i)) (y j))
            (fun j => MvPolynomial.eval₂ specialize
              (fun i => specialize (a i)) (y j)))⁻¹ := by
    letI : Algebra val.valuationSubring F := specialize.toAlgebra
    have hdiv := map_divideByUnit val.valuationSubring F 1 denomV hdenomUnit
    change specialize (divideByUnit val.valuationSubring 1 denomV hdenomUnit) =
      specialize 1 / specialize denomV at hdiv
    change specialize (divideByUnit val.valuationSubring 1 denomV hdenomUnit) = _
    rw [hdiv, map_one, one_div, hdenomSpec]
  exact ⟨tV, zV, uV, htVL, htVF, hzVL, hzVF, huVL, huVF⟩

noncomputable def normalizedAnchorValuationAssignment
    {V : Type u} [CommRing V] {σ : Type v}
    (s u : V) (t : σ → V) : NormalizedAnchorIndex σ → V
  | none => s
  | some none => u
  | some (some i) => t i

noncomputable def normalizedAnchorValuationEval
    {F : Type u} {V : Type v} [Field F] [CommRing V]
    {σ : Type w} (c : F →+* V) (s u : V) (t : σ → V) :
    MvPolynomial (NormalizedAnchorIndex σ) F →+* V :=
  MvPolynomial.eval₂Hom c (normalizedAnchorValuationAssignment s u t)

theorem normalizedAnchor_component_center_of_integral_coordinates
    (F L σ : Type*) [Field F] [Field L] [Fintype σ]
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F)) [P.IsPrime]
    [Algebra (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L]
    (V : ValuationSubring L) (specialize : V →+* F)
    [IsLocalHom specialize]
    (cV : F →+* V) (sV uV : V) (tV : σ → V)
    (a : σ → F) (weight : MvPolynomial σ F)
    (hcL : ∀ c, (cV c : L) =
      algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L
        (Ideal.Quotient.mk P (MvPolynomial.C c)))
    (hsL : (sV : L) =
      algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L
        (Ideal.Quotient.mk P normalizedAnchorParameter))
    (huL : (uV : L) =
      algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L
        (Ideal.Quotient.mk P normalizedAnchorAux))
    (htL : ∀ i, (tV i : L) =
      algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L
        (Ideal.Quotient.mk P (normalizedAnchorCoord i)))
    (hcF : ∀ c, specialize (cV c) = c)
    (hsF : specialize sV = 1)
    (huF : specialize uV = normalizedAnchorAuxValue a weight)
    (htF : ∀ i, specialize (tV i) = a i)
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    ∃ g : (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) →+* V,
      (algebraMap V L).comp g =
        algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L ∧
      (RingHom.ker (normalizedAnchorEval a weight)).map
          (Ideal.Quotient.mk P) =
        (IsLocalRing.maximalIdeal V).comap g ∧
      ∀ c : F, specialize
        (g (Ideal.Quotient.mk P (MvPolynomial.C c))) = c := by
  classical
  let raw := normalizedAnchorValuationEval cV sV uV tV
  have hrawL : (algebraMap V L).comp raw =
      (algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L).comp
        (Ideal.Quotient.mk P) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [raw, normalizedAnchorValuationEval] using hcL c
    · intro i
      rcases i with _ | (_ | i)
      · simpa [raw, normalizedAnchorValuationEval,
          normalizedAnchorValuationAssignment, normalizedAnchorParameter] using hsL
      · simpa [raw, normalizedAnchorValuationEval,
          normalizedAnchorValuationAssignment, normalizedAnchorAux] using huL
      · simpa [raw, normalizedAnchorValuationEval,
          normalizedAnchorValuationAssignment, normalizedAnchorCoord] using htL i
  have hrawF : specialize.comp raw = normalizedAnchorEval a weight := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [raw, normalizedAnchorValuationEval, normalizedAnchorEval] using hcF c
    · intro i
      rcases i with _ | (_ | i)
      · simpa [raw, normalizedAnchorValuationEval,
          normalizedAnchorValuationAssignment, normalizedAnchorEval,
          normalizedAnchorAssignment] using hsF
      · simpa [raw, normalizedAnchorValuationEval,
          normalizedAnchorValuationAssignment, normalizedAnchorEval,
          normalizedAnchorAssignment] using huF
      · simpa [raw, normalizedAnchorValuationEval,
          normalizedAnchorValuationAssignment, normalizedAnchorEval,
          normalizedAnchorAssignment] using htF i
  have hPraw : P ≤ RingHom.ker raw := by
    intro p hp
    rw [RingHom.mem_ker]
    apply (show Function.Injective (algebraMap V L) from
      fun x y h => Subtype.ext h)
    rw [map_zero]
    have hpzero : Ideal.Quotient.mk P p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have hpmap := DFunLike.congr_fun hrawL p
    rw [RingHom.comp_apply, RingHom.comp_apply, hpzero, map_zero] at hpmap
    exact hpmap
  let g : (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) →+* V :=
    Ideal.Quotient.lift P raw hPraw
  have hgmk : g.comp (Ideal.Quotient.mk P) = raw := by
    apply RingHom.ext
    intro p
    exact Ideal.Quotient.lift_mk P raw hPraw
  have hgL : (algebraMap V L).comp g =
      algebraMap (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) L := by
    apply Ideal.Quotient.ringHom_ext
    rw [RingHom.comp_assoc, hgmk]
    exact hrawL
  let anchorLift :
      (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P) →+* F :=
    Ideal.Quotient.lift P (normalizedAnchorEval a weight) hPq
  have hgF : specialize.comp g = anchorLift := by
    apply Ideal.Quotient.ringHom_ext
    rw [RingHom.comp_assoc, hgmk]
    change specialize.comp raw = normalizedAnchorEval a weight
    exact hrawF
  have hcenterKer : (IsLocalRing.maximalIdeal V).comap g =
      RingHom.ker (specialize.comp g) := by
    ext d
    rw [RingHom.mem_ker]
    change g d ∈ IsLocalRing.maximalIdeal V ↔ specialize (g d) = 0
    constructor
    · intro hnonunit
      by_contra hne
      exact hnonunit (isUnit_of_map_unit specialize (g d)
        ((isUnit_iff_ne_zero).2 hne))
    · intro hzero hunit
      exact (isUnit_iff_ne_zero.mp (hunit.map specialize)) hzero
  have hanchorKer : RingHom.ker anchorLift =
      (RingHom.ker (normalizedAnchorEval a weight)).map
        (Ideal.Quotient.mk P) := by
    exact Ideal.ker_quotient_lift (normalizedAnchorEval a weight) hPq
  refine ⟨g, hgL, ?_, ?_⟩
  · rw [hcenterKer, hgF, hanchorKer]
  · intro c
    have h := DFunLike.congr_fun hrawF (MvPolynomial.C c)
    rw [RingHom.comp_apply] at h
    change specialize
      (g (Ideal.Quotient.mk P (MvPolynomial.C c))) = c
    rw [Ideal.Quotient.lift_mk]
    simpa [normalizedAnchorEval] using h

end MatrixSubspace

