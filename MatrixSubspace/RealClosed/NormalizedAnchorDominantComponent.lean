import MatrixSubspace.RealClosed.NormalizedAnchorHeight
import MatrixSubspace.RealClosed.HeightSelectedDominantComponent
import MatrixSubspace.RealClosed.DominantComponentAnchorDVR

set_option autoImplicit false

namespace MatrixSubspace

universe u v

noncomputable instance normalizedAnchorPolynomialAlgebra
    {F : Type u} [Field F] {σ : Type v} :
    Algebra (Polynomial F)
      (MvPolynomial (NormalizedAnchorIndex σ) F) :=
  (Polynomial.eval₂RingHom MvPolynomial.C
    (normalizedAnchorParameter (F := F) (σ := σ))).toAlgebra

noncomputable instance normalizedAnchorScalarTower
    {F : Type u} [Field F] {σ : Type v} :
    IsScalarTower F (Polynomial F)
      (MvPolynomial (NormalizedAnchorIndex σ) F) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change MvPolynomial.C c =
      Polynomial.eval₂ MvPolynomial.C normalizedAnchorParameter
        (Polynomial.C c)
    simp

noncomputable instance normalizedAnchorFiniteType
    {F : Type u} [Field F] {σ : Type v} [Finite σ] :
    Algebra.FiniteType (Polynomial F)
      (MvPolynomial (NormalizedAnchorIndex σ) F) :=
  Algebra.FiniteType.of_restrictScalars_finiteType F (Polynomial F)
    (MvPolynomial (NormalizedAnchorIndex σ) F)

theorem normalizedAnchor_algebraMap_X
    {F : Type u} [Field F] {σ : Type v} :
    algebraMap (Polynomial F) (MvPolynomial (NormalizedAnchorIndex σ) F)
        Polynomial.X =
      normalizedAnchorParameter := by
  change Polynomial.eval₂ MvPolynomial.C normalizedAnchorParameter
    Polynomial.X = normalizedAnchorParameter
  simp

@[simp]
theorem normalizedAnchor_algebraMap_C
    {F : Type u} [Field F] {σ : Type v} (c : F) :
    algebraMap (Polynomial F) (MvPolynomial (NormalizedAnchorIndex σ) F)
        (Polynomial.C c) = MvPolynomial.C c := by
  change Polynomial.eval₂ MvPolynomial.C normalizedAnchorParameter
    (Polynomial.C c) = MvPolynomial.C c
  simp

theorem normalizedAnchor_algebraMap_X_sub_one
    {F : Type u} [Field F] {σ : Type v} :
    algebraMap (Polynomial F) (MvPolynomial (NormalizedAnchorIndex σ) F)
        (Polynomial.X - Polynomial.C 1) =
      normalizedAnchorParameter - 1 := by
  rw [map_sub, normalizedAnchor_algebraMap_X]
  change normalizedAnchorParameter -
    Polynomial.eval₂ MvPolynomial.C normalizedAnchorParameter
      (Polynomial.C 1) = normalizedAnchorParameter - 1
  simp

theorem normalizedAnchorEvalKernel_height
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (a : σ → F) (weight : MvPolynomial σ F) :
    (RingHom.ker (normalizedAnchorEval a weight)).height =
      Fintype.card σ + 2 := by
  change (RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F)
    (normalizedAnchorAssignment a weight))).height = _
  rw [mvPolynomial_evalKernel_height]
  exact_mod_cast (show Nat.card (NormalizedAnchorIndex σ) =
    Fintype.card σ + 2 by
      simp [NormalizedAnchorIndex, Nat.card_eq_fintype_card])

theorem normalizedAnchorEvalKernel_height_not_le_generatorCard
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F) :
    ¬(RingHom.ker (normalizedAnchorEval a weight)).height ≤
      (normalizedAnchorGeneratorFinset pivot a weight target).card := by
  intro h
  rw [normalizedAnchorEvalKernel_height a weight] at h
  have hnat : Fintype.card σ + 2 ≤
      (normalizedAnchorGeneratorFinset pivot a weight target).card := by
    exact_mod_cast h
  have hgen := normalizedAnchorGeneratorFinset_card_le
    pivot a weight target
  omega

theorem exists_normalizedAnchor_dominantComponent
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0) :
    ∃ P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F),
      P ∈ (normalizedAnchorIdeal pivot a weight target).minimalPrimes ∧
      P ≤ RingHom.ker (normalizedAnchorEval a weight) ∧
      normalizedAnchorParameter - 1 ∉ P ∧
      P.height ≤
        (normalizedAnchorGeneratorFinset pivot a weight target).card ∧
      P.under (Polynomial F) = ⊥ := by
  let G := normalizedAnchorGeneratorFinset pivot a weight target
  let q : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F) :=
    RingHom.ker (normalizedAnchorEval a weight)
  have hqprime : q.IsPrime := RingHom.ker_isPrime _
  letI : q.IsPrime := hqprime
  have hIq : Ideal.span (G : Set _) ≤ q := by
    rw [← normalizedAnchorIdeal_eq_span_generatorFinset]
    exact normalizedAnchorIdeal_le_evalKernel pivot a weight target
      hpivot hnorm hweight
  have hfiber : Ideal.span (G : Set _) ⊔
      Ideal.span {algebraMap (Polynomial F)
        (MvPolynomial (NormalizedAnchorIndex σ) F)
        (Polynomial.X - Polynomial.C 1)} = q := by
    rw [← normalizedAnchorIdeal_eq_span_generatorFinset,
      normalizedAnchor_algebraMap_X_sub_one,
      ← normalizedAnchorFiberIdeal]
    exact normalizedAnchorFiberIdeal_eq_evalKernel
      pivot a weight target hpivot hnorm hweight
  obtain ⟨P, hPmin, hPq, huP, hPheight, hunder⟩ :=
    HeightSelectedDominantComponent.exists_minimalPrime_dominant
      G (Polynomial.X - Polynomial.C 1) q hIq hfiber
      (normalizedAnchorEvalKernel_height_not_le_generatorCard
        pivot a weight target)
  exact ⟨P, by
    rw [normalizedAnchorIdeal_eq_span_generatorFinset]
    simpa [G] using hPmin, hPq, by
      rw [normalizedAnchor_algebraMap_X_sub_one] at huP
      exact huP,
    by simpa [G] using hPheight, hunder⟩

theorem normalizedAnchorComponent_localization_DVR
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a weight target).minimalPrimes)
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight))
    (huP : normalizedAnchorParameter - 1 ∉ P) :
    letI : P.IsPrime := hPmin.isPrime
    let q : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F) :=
      RingHom.ker (normalizedAnchorEval a weight)
    letI : q.IsPrime := RingHom.ker_isPrime _
    letI : (q.map (Ideal.Quotient.mk P)).IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    IsDiscreteValuationRing
      (Localization.AtPrime (q.map (Ideal.Quotient.mk P))) := by
  letI : P.IsPrime := hPmin.isPrime
  let q : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F) :=
    RingHom.ker (normalizedAnchorEval a weight)
  letI : q.IsPrime := RingHom.ker_isPrime _
  letI : (q.map (Ideal.Quotient.mk P)).IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  have hqeq : q = normalizedAnchorIdeal pivot a weight target ⊔
      Ideal.span {normalizedAnchorParameter - 1} := by
    exact (normalizedAnchorFiberIdeal_eq_evalKernel
      pivot a weight target hpivot hnorm hweight).symm
  have hDVR : IsDiscreteValuationRing
      (Localization.AtPrime (q.map (Ideal.Quotient.mk P))) :=
    DominantComponentAnchorDVR.quotientComponent_localization_isDiscreteValuationRing
        (MvPolynomial (NormalizedAnchorIndex σ) F)
        (normalizedAnchorIdeal pivot a weight target) P q
        (normalizedAnchorParameter - 1) hPmin.le hPq hqeq huP
  exact hDVR

end MatrixSubspace

