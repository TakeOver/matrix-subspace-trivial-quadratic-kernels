import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v

theorem mvPolynomial_sub_C_eval_mem_span_X_sub_C
    {F : Type u} [Field F] {α : Type v} (b : α → F)
    (p : MvPolynomial α F) :
    p - MvPolynomial.C (MvPolynomial.eval b p) ∈
      Ideal.span (Set.range (fun i : α =>
        MvPolynomial.X i - MvPolynomial.C (b i))) := by
  let I : Ideal (MvPolynomial α F) :=
    Ideal.span (Set.range (fun i : α =>
      MvPolynomial.X i - MvPolynomial.C (b i)))
  induction p using MvPolynomial.induction_on with
  | C r => simp [I]
  | add p q hp hq =>
      have h := I.add_mem hp hq
      convert h using 1 <;> simp <;> ring
  | mul_X p i hp =>
      have hXi : MvPolynomial.X i - MvPolynomial.C (b i) ∈ I :=
        Ideal.subset_span (Set.mem_range_self i)
      have h := I.add_mem (I.mul_mem_left p hXi)
        (I.mul_mem_right (MvPolynomial.C (b i)) hp)
      convert h using 1 <;> simp <;> ring

theorem mvPolynomial_evalKernel_eq_span_X_sub_C
    {F : Type u} [Field F] {α : Type v} (b : α → F) :
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) b) =
      Ideal.span (Set.range (fun i : α =>
        MvPolynomial.X i - MvPolynomial.C (b i))) := by
  apply le_antisymm
  · intro p hp
    have hp0 : MvPolynomial.eval b p = 0 := by
      simpa [MvPolynomial.eval₂_id] using RingHom.mem_ker.mp hp
    simpa [hp0] using mvPolynomial_sub_C_eval_mem_span_X_sub_C b p
  · apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    simp [RingHom.mem_ker, MvPolynomial.eval₂Hom_X']

abbrev NormalizedAnchorIndex (σ : Type v) := Option (Option σ)

noncomputable def normalizedAnchorParameter
    {F : Type u} [Field F] {σ : Type v} :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  MvPolynomial.X none

noncomputable def normalizedAnchorAux
    {F : Type u} [Field F] {σ : Type v} :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  MvPolynomial.X (some none)

noncomputable def normalizedAnchorCoord
    {F : Type u} [Field F] {σ : Type v} (i : σ) :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  MvPolynomial.X (some (some i))

noncomputable def normalizedAnchorLift
    {F : Type u} [Field F] {σ : Type v}
    (p : MvPolynomial σ F) :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  MvPolynomial.rename (fun i => some (some i)) p

noncomputable def normalizedAnchorNorm
    {F : Type u} [Field F] {σ : Type v} [Fintype σ] :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  ∑ i : σ, normalizedAnchorCoord i ^ 2

noncomputable def normalizedAnchorDot
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) : MvPolynomial (NormalizedAnchorIndex σ) F :=
  ∑ i : σ, MvPolynomial.C (a i) * normalizedAnchorCoord i

noncomputable def normalizedAnchorResidual
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (i : σ) :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  MvPolynomial.C (a i) * normalizedAnchorNorm -
    normalizedAnchorDot a * normalizedAnchorCoord i

theorem normalizedAnchorResidual_euler
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) :
    (∑ i : σ, normalizedAnchorCoord i *
      normalizedAnchorResidual a i) = 0 := by
  classical
  have hleft :
      (∑ i : σ, normalizedAnchorCoord i *
        (MvPolynomial.C (a i) * normalizedAnchorNorm)) =
      normalizedAnchorDot a * normalizedAnchorNorm := by
    rw [normalizedAnchorDot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hright :
      (∑ i : σ, normalizedAnchorCoord i *
        (normalizedAnchorDot a * normalizedAnchorCoord i)) =
      normalizedAnchorDot a * normalizedAnchorNorm := by
    rw [normalizedAnchorNorm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp only [normalizedAnchorResidual, mul_sub, Finset.sum_sub_distrib]
  rw [hleft, hright, sub_self]

noncomputable def normalizedAnchorHomotopy
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) (i : σ) :
    MvPolynomial (NormalizedAnchorIndex σ) F :=
  normalizedAnchorParameter * normalizedAnchorLift weight *
      normalizedAnchorResidual a i +
    (1 - normalizedAnchorParameter) * target i

noncomputable def normalizedAnchorRelation
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Option (Option {i : σ // i ≠ pivot}) →
      MvPolynomial (NormalizedAnchorIndex σ) F
  | none => normalizedAnchorAux *
      (normalizedAnchorNorm * normalizedAnchorLift weight) - 1
  | some none => normalizedAnchorCoord pivot - 1
  | some (some i) => normalizedAnchorHomotopy a weight target i.1

noncomputable def normalizedAnchorIdeal
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Ideal (MvPolynomial (NormalizedAnchorIndex σ) F) :=
  Ideal.span (Set.range (normalizedAnchorRelation pivot a weight target))

noncomputable def normalizedAnchorGeneratorFinset
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Finset (MvPolynomial (NormalizedAnchorIndex σ) F) :=
  by
    classical
    exact Finset.univ.image (normalizedAnchorRelation pivot a weight target)

theorem normalizedAnchorIdeal_eq_span_generatorFinset
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    normalizedAnchorIdeal pivot a weight target =
      Ideal.span (normalizedAnchorGeneratorFinset pivot a weight target :
        Set (MvPolynomial (NormalizedAnchorIndex σ) F)) := by
  classical
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, rfl⟩)
  · intro hp
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp
      (Finset.mem_coe.mp hp)
    exact ⟨i, hip⟩

theorem normalizedAnchorRelationIndex_card
    {σ : Type v} [Fintype σ] [DecidableEq σ] (pivot : σ) :
    Fintype.card (Option (Option {i : σ // i ≠ pivot})) =
      Fintype.card σ + 1 := by
  classical
  have hsub : Fintype.card {i : σ // i ≠ pivot} =
      Fintype.card σ - 1 := by
    rw [Fintype.card_subtype_compl (fun i : σ => i = pivot)]
    simp
  simp only [Fintype.card_option, hsub]
  have hpos : 0 < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨pivot⟩
  omega

theorem normalizedAnchorGeneratorFinset_card_le
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    (normalizedAnchorGeneratorFinset pivot a weight target).card ≤
      Fintype.card σ + 1 := by
  classical
  calc
    (normalizedAnchorGeneratorFinset pivot a weight target).card ≤
        Fintype.card (Option (Option {i : σ // i ≠ pivot})) := by
      exact Finset.card_image_le
    _ = Fintype.card σ + 1 := normalizedAnchorRelationIndex_card pivot

noncomputable def normalizedAnchorNormValue
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) : F :=
  ∑ i : σ, a i ^ 2

noncomputable def normalizedAnchorAuxValue
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) : F :=
  (normalizedAnchorNormValue a * MvPolynomial.eval a weight)⁻¹

noncomputable def normalizedAnchorFiberIdeal
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Ideal (MvPolynomial (NormalizedAnchorIndex σ) F) :=
  normalizedAnchorIdeal pivot a weight target ⊔
    Ideal.span {normalizedAnchorParameter - 1}

noncomputable abbrev NormalizedAnchorFiberQuotient
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :=
  MvPolynomial (NormalizedAnchorIndex σ) F ⧸
    normalizedAnchorFiberIdeal pivot a weight target

theorem normalizedAnchorRelation_mem_fiberIdeal
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (r : Option (Option {i : σ // i ≠ pivot})) :
    normalizedAnchorRelation pivot a weight target r ∈
      normalizedAnchorFiberIdeal pivot a weight target := by
  exact (le_sup_left : normalizedAnchorIdeal pivot a weight target ≤
    normalizedAnchorFiberIdeal pivot a weight target)
      (Ideal.subset_span (Set.mem_range_self r))

theorem normalizedAnchorParameter_sub_one_mem_fiberIdeal
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    normalizedAnchorParameter - 1 ∈
      normalizedAnchorFiberIdeal pivot a weight target := by
  exact (le_sup_right : Ideal.span {normalizedAnchorParameter - 1} ≤
    normalizedAnchorFiberIdeal pivot a weight target)
      (Ideal.mem_span_singleton_self _)

theorem normalizedAnchorFiberQuotient_parameter
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        normalizedAnchorParameter = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
    (normalizedAnchorParameter - 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact normalizedAnchorParameter_sub_one_mem_fiberIdeal
    pivot a weight target

theorem normalizedAnchorFiberQuotient_chart
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (normalizedAnchorCoord pivot) = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
    (normalizedAnchorCoord pivot - 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact normalizedAnchorRelation_mem_fiberIdeal pivot a weight target (some none)

theorem normalizedAnchorFiberQuotient_inverse
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
          normalizedAnchorAux *
        (Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
            normalizedAnchorNorm *
          Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
            (normalizedAnchorLift weight)) = 1 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
    (normalizedAnchorAux * (normalizedAnchorNorm *
      normalizedAnchorLift weight) - 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact normalizedAnchorRelation_mem_fiberIdeal pivot a weight target none

theorem normalizedAnchorFiberQuotient_tail_homotopy
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (i : {i : σ // i ≠ pivot}) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
      (normalizedAnchorHomotopy a weight target i.1) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact normalizedAnchorRelation_mem_fiberIdeal pivot a weight target
    (some (some i))

theorem normalizedAnchorFiberQuotient_coord
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (i : σ) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (normalizedAnchorCoord i) =
      Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (MvPolynomial.C (a i)) := by
  classical
  let K := normalizedAnchorFiberIdeal pivot a weight target
  let q := Ideal.Quotient.mk K
  have hs : q normalizedAnchorParameter = 1 := by
    simpa [q, K] using
      normalizedAnchorFiberQuotient_parameter pivot a weight target
  have hchart : q (normalizedAnchorCoord pivot) = 1 := by
    simpa [q, K] using
      normalizedAnchorFiberQuotient_chart pivot a weight target
  have hinv : q normalizedAnchorAux *
      (q normalizedAnchorNorm * q (normalizedAnchorLift weight)) = 1 := by
    simpa [q, K] using
      normalizedAnchorFiberQuotient_inverse pivot a weight target
  have htail : ∀ j : {j : σ // j ≠ pivot},
      q (normalizedAnchorResidual a j.1) = 0 := by
    intro j
    have hH : q (normalizedAnchorHomotopy a weight target j.1) = 0 := by
      simpa [q, K] using
        normalizedAnchorFiberQuotient_tail_homotopy
          pivot a weight target j
    have hWR : q (normalizedAnchorLift weight) *
        q (normalizedAnchorResidual a j.1) = 0 := by
      rw [normalizedAnchorHomotopy, map_add, map_mul, map_mul,
        map_mul, map_sub, map_one, hs] at hH
      simpa using hH
    calc
      q (normalizedAnchorResidual a j.1) =
          1 * q (normalizedAnchorResidual a j.1) := by rw [one_mul]
      _ = (q normalizedAnchorAux *
            (q normalizedAnchorNorm * q (normalizedAnchorLift weight))) *
          q (normalizedAnchorResidual a j.1) := by rw [hinv]
      _ = (q normalizedAnchorAux * q normalizedAnchorNorm) *
          (q (normalizedAnchorLift weight) *
            q (normalizedAnchorResidual a j.1)) := by ring
      _ = 0 := by rw [hWR, mul_zero]
  have hpivotResidual : q (normalizedAnchorResidual a pivot) = 0 := by
    have heuler := congrArg q (normalizedAnchorResidual_euler a)
    simp only [map_sum, map_mul, map_zero] at heuler
    have hsum :
        (∑ j : σ, q (normalizedAnchorCoord j) *
          q (normalizedAnchorResidual a j)) =
        q (normalizedAnchorCoord pivot) *
          q (normalizedAnchorResidual a pivot) := by
      apply Finset.sum_eq_single pivot
      · intro j hj hjne
        rw [htail ⟨j, hjne⟩, mul_zero]
      · intro hpnot
        exact (hpnot (Finset.mem_univ pivot)).elim
    rw [hsum, hchart, one_mul] at heuler
    exact heuler
  by_cases hi : i = pivot
  · subst i
    rw [hchart, hpivot]
    simp [q]
  · have hiResidual := htail ⟨i, hi⟩
    have hnormDiff : q normalizedAnchorNorm *
        (q (MvPolynomial.C (a i)) - q (normalizedAnchorCoord i)) = 0 := by
      rw [normalizedAnchorResidual, map_sub, map_mul, map_mul] at hiResidual hpivotResidual
      rw [hpivot, hchart] at hpivotResidual
      simp only [map_one, one_mul, mul_one] at hpivotResidual
      have hdot : q (normalizedAnchorDot a) = q normalizedAnchorNorm :=
        (sub_eq_zero.mp hpivotResidual).symm
      rw [hdot] at hiResidual
      calc
        q normalizedAnchorNorm *
            (q (MvPolynomial.C (a i)) - q (normalizedAnchorCoord i)) =
          q (MvPolynomial.C (a i)) * q normalizedAnchorNorm -
            q normalizedAnchorNorm * q (normalizedAnchorCoord i) := by ring
        _ = 0 := hiResidual
    change q (normalizedAnchorCoord i) = q (MvPolynomial.C (a i))
    apply sub_eq_zero.mp
    calc
      q (normalizedAnchorCoord i) - q (MvPolynomial.C (a i)) =
          -(q (MvPolynomial.C (a i)) - q (normalizedAnchorCoord i)) := by ring
      _ = -(1 * (q (MvPolynomial.C (a i)) -
          q (normalizedAnchorCoord i))) := by rw [one_mul]
      _ = -((q normalizedAnchorAux *
            (q normalizedAnchorNorm * q (normalizedAnchorLift weight))) *
          (q (MvPolynomial.C (a i)) -
            q (normalizedAnchorCoord i))) := by rw [hinv]
      _ = -((q normalizedAnchorAux * q (normalizedAnchorLift weight)) *
          (q normalizedAnchorNorm *
            (q (MvPolynomial.C (a i)) -
              q (normalizedAnchorCoord i)))) := by ring
      _ = 0 := by rw [hnormDiff, mul_zero, neg_zero]

theorem normalizedAnchorFiberQuotient_lift
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1) (p : MvPolynomial σ F) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (normalizedAnchorLift p) =
      Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (MvPolynomial.C (MvPolynomial.eval a p)) := by
  let K := normalizedAnchorFiberIdeal pivot a weight target
  let q := Ideal.Quotient.mk K
  have hhom :
      q.comp (MvPolynomial.rename (fun i : σ => some (some i))).toRingHom =
        (q.comp MvPolynomial.C).comp
          (MvPolynomial.eval₂Hom (RingHom.id F) a) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [q]
    · intro i
      simpa [q, K, normalizedAnchorCoord] using
        normalizedAnchorFiberQuotient_coord
          pivot a weight target hpivot i
  have hp := DFunLike.congr_fun hhom p
  change q (normalizedAnchorLift p) =
    q (MvPolynomial.C (MvPolynomial.eval a p))
  calc
    q (normalizedAnchorLift p) =
        MvPolynomial.eval₂ (q.comp MvPolynomial.C)
          (fun i => q (MvPolynomial.C (a i))) p := by
      simpa [q, K, normalizedAnchorLift] using hp
    _ = q (MvPolynomial.C (MvPolynomial.eval a p)) := by
      simpa [Function.comp_def, MvPolynomial.eval₂_id,
        MvPolynomial.map_id] using
        (MvPolynomial.eval₂_comp_right (q.comp MvPolynomial.C)
          (RingHom.id F) a p).symm

theorem normalizedAnchorFiberQuotient_norm
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        normalizedAnchorNorm =
      Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (MvPolynomial.C (normalizedAnchorNormValue a)) := by
  classical
  simp only [normalizedAnchorNorm, normalizedAnchorNormValue, map_sum, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  rw [normalizedAnchorFiberQuotient_coord pivot a weight target hpivot i,
    ← map_pow, ← MvPolynomial.C_pow]

theorem normalizedAnchorFiberQuotient_aux
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        normalizedAnchorAux =
      Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (MvPolynomial.C (normalizedAnchorAuxValue a weight)) := by
  let K := normalizedAnchorFiberIdeal pivot a weight target
  let q := Ideal.Quotient.mk K
  let c : F := normalizedAnchorNormValue a * MvPolynomial.eval a weight
  have hc : c ≠ 0 := mul_ne_zero hnorm hweight
  have hinv : q normalizedAnchorAux *
      (q normalizedAnchorNorm * q (normalizedAnchorLift weight)) = 1 := by
    simpa [q, K] using
      normalizedAnchorFiberQuotient_inverse pivot a weight target
  have hnormQ : q normalizedAnchorNorm =
      q (MvPolynomial.C (normalizedAnchorNormValue a)) := by
    simpa [q, K] using normalizedAnchorFiberQuotient_norm
      pivot a weight target hpivot
  have hweightQ : q (normalizedAnchorLift weight) =
      q (MvPolynomial.C (MvPolynomial.eval a weight)) := by
    simpa [q, K] using normalizedAnchorFiberQuotient_lift
      pivot a weight target hpivot weight
  have hmul : q normalizedAnchorAux * q (MvPolynomial.C c) = 1 := by
    rw [hnormQ, hweightQ, ← map_mul, ← MvPolynomial.C_mul] at hinv
    exact hinv
  change q normalizedAnchorAux =
    q (MvPolynomial.C (normalizedAnchorAuxValue a weight))
  change q normalizedAnchorAux = q (MvPolynomial.C c⁻¹)
  calc
    q normalizedAnchorAux = q normalizedAnchorAux * 1 := by rw [mul_one]
    _ = q normalizedAnchorAux *
        (q (MvPolynomial.C c) * q (MvPolynomial.C c⁻¹)) := by
      rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1,
        map_one]
    _ = (q normalizedAnchorAux * q (MvPolynomial.C c)) *
        q (MvPolynomial.C c⁻¹) := by ring
    _ = q (MvPolynomial.C c⁻¹) := by rw [hmul, one_mul]

noncomputable def normalizedAnchorAssignment
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) :
    NormalizedAnchorIndex σ → F
  | none => 1
  | some none => normalizedAnchorAuxValue a weight
  | some (some i) => a i

noncomputable def normalizedAnchorEval
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) :
    MvPolynomial (NormalizedAnchorIndex σ) F →+* F :=
  MvPolynomial.eval₂Hom (RingHom.id F) (normalizedAnchorAssignment a weight)

theorem normalizedAnchorEval_parameter
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) :
    normalizedAnchorEval a weight normalizedAnchorParameter = 1 := by
  simp [normalizedAnchorEval, normalizedAnchorParameter,
    normalizedAnchorAssignment]

theorem normalizedAnchorEval_aux
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) :
    normalizedAnchorEval a weight normalizedAnchorAux =
      normalizedAnchorAuxValue a weight := by
  simp [normalizedAnchorEval, normalizedAnchorAux,
    normalizedAnchorAssignment]

theorem normalizedAnchorEval_coord
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) (i : σ) :
    normalizedAnchorEval a weight (normalizedAnchorCoord i) = a i := by
  simp [normalizedAnchorEval, normalizedAnchorCoord,
    normalizedAnchorAssignment]

theorem normalizedAnchorEval_lift
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight p : MvPolynomial σ F) :
    normalizedAnchorEval a weight (normalizedAnchorLift p) =
      MvPolynomial.eval a p := by
  change MvPolynomial.eval₂ (RingHom.id F)
    (normalizedAnchorAssignment a weight)
    (MvPolynomial.rename (fun i => some (some i)) p) = _
  rw [MvPolynomial.eval₂_id, MvPolynomial.eval_rename]
  rfl

theorem normalizedAnchorEval_norm
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) :
    normalizedAnchorEval a weight normalizedAnchorNorm =
      normalizedAnchorNormValue a := by
  classical
  simp [normalizedAnchorNorm, normalizedAnchorNormValue,
    normalizedAnchorEval_coord]

theorem normalizedAnchorEval_residual
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) (i : σ) :
    normalizedAnchorEval a weight (normalizedAnchorResidual a i) = 0 := by
  classical
  simp only [normalizedAnchorResidual, map_sub, map_mul, map_sum,
    normalizedAnchorEval_norm, normalizedAnchorEval_coord,
    normalizedAnchorDot]
  simp only [normalizedAnchorEval, MvPolynomial.eval₂Hom_C,
    RingHom.id_apply]
  change a i * normalizedAnchorNormValue a -
    (∑ x : σ, a x * a x) * a i = 0
  simp only [normalizedAnchorNormValue]
  ring

theorem normalizedAnchorFiberQuotient_generator
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (x : NormalizedAnchorIndex σ) :
    Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (MvPolynomial.X x) =
      Ideal.Quotient.mk (normalizedAnchorFiberIdeal pivot a weight target)
        (MvPolynomial.C (normalizedAnchorAssignment a weight x)) := by
  rcases x with _ | (_ | i)
  · simpa [normalizedAnchorParameter, normalizedAnchorAssignment] using
      normalizedAnchorFiberQuotient_parameter pivot a weight target
  · simpa [normalizedAnchorAux, normalizedAnchorAssignment] using
      normalizedAnchorFiberQuotient_aux pivot a weight target
        hpivot hnorm hweight
  · simpa [normalizedAnchorCoord, normalizedAnchorAssignment] using
      normalizedAnchorFiberQuotient_coord pivot a weight target hpivot i

theorem normalizedAnchorRelation_mem_evalKernel
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (r : Option (Option {i : σ // i ≠ pivot})) :
    normalizedAnchorEval a weight
      (normalizedAnchorRelation pivot a weight target r) = 0 := by
  classical
  rcases r with _ | (_ | i)
  · simp only [normalizedAnchorRelation, map_sub, map_mul, map_one,
      normalizedAnchorEval_aux, normalizedAnchorEval_norm,
      normalizedAnchorEval_lift, normalizedAnchorAuxValue]
    rw [inv_mul_cancel₀ (mul_ne_zero hnorm hweight)]
    ring
  · simp [normalizedAnchorRelation, normalizedAnchorEval_coord, hpivot]
  · simp [normalizedAnchorRelation, normalizedAnchorHomotopy,
      normalizedAnchorEval_parameter, normalizedAnchorEval_lift,
      normalizedAnchorEval_residual]

theorem normalizedAnchorIdeal_le_evalKernel
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    normalizedAnchorIdeal pivot a weight target ≤
      RingHom.ker (normalizedAnchorEval a weight) := by
  apply Ideal.span_le.mpr
  rintro p ⟨r, rfl⟩
  exact RingHom.mem_ker.mpr
    (normalizedAnchorRelation_mem_evalKernel pivot a weight target
      hpivot hnorm hweight r)

theorem normalizedAnchorFiberIdeal_eq_evalKernel
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    normalizedAnchorFiberIdeal pivot a weight target =
      RingHom.ker (normalizedAnchorEval a weight) := by
  apply le_antisymm
  · apply sup_le
    · exact normalizedAnchorIdeal_le_evalKernel pivot a weight target
        hpivot hnorm hweight
    · apply Ideal.span_le.mpr
      intro p hp
      simp only [Set.mem_singleton_iff] at hp
      subst p
      exact RingHom.mem_ker.mpr (by
        simp [normalizedAnchorEval_parameter])
  · change RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F)
      (normalizedAnchorAssignment a weight)) ≤
        normalizedAnchorFiberIdeal pivot a weight target
    rw [mvPolynomial_evalKernel_eq_span_X_sub_C]
    apply Ideal.span_le.mpr
    rintro p ⟨x, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,
      normalizedAnchorFiberQuotient_generator pivot a weight target
        hpivot hnorm hweight x,
      sub_self]

noncomputable abbrev NormalizedAnchorAlgebra
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :=
  MvPolynomial (NormalizedAnchorIndex σ) F ⧸
    normalizedAnchorIdeal pivot a weight target

noncomputable def normalizedAnchorQuotientEval
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    NormalizedAnchorAlgebra pivot a weight target →+* F :=
  Ideal.Quotient.lift (normalizedAnchorIdeal pivot a weight target)
    (normalizedAnchorEval a weight)
    (normalizedAnchorIdeal_le_evalKernel pivot a weight target
      hpivot hnorm hweight)

theorem normalizedAnchorQuotientEval_surjective
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    Function.Surjective
      (normalizedAnchorQuotientEval pivot a weight target
        hpivot hnorm hweight) := by
  intro c
  refine ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), ?_⟩
  simp [normalizedAnchorQuotientEval, normalizedAnchorEval]

noncomputable def normalizedAnchorPrime
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    Ideal (NormalizedAnchorAlgebra pivot a weight target) :=
  RingHom.ker (normalizedAnchorQuotientEval pivot a weight target
    hpivot hnorm hweight)

instance normalizedAnchorPrime_isPrime
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    (normalizedAnchorPrime pivot a weight target
      hpivot hnorm hweight).IsPrime :=
  RingHom.ker_isPrime _

end MatrixSubspace

