import MatrixSubspace.RealClosed.NormalizedAnchorComponentFunctionField
import MatrixSubspace.RealClosed.FiniteFreeNormalization

set_option autoImplicit false

namespace MatrixSubspace

universe u v

abbrev NormalizedAnchorComponent
    (F : Type u) [Field F] (sigma : Type v)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F)) :=
  MvPolynomial (NormalizedAnchorIndex sigma) F ⧸ P

abbrev NormalizedAnchorBaseFunctionField
    (F : Type u) [Field F] :=
  (⊥ : Ideal (Polynomial F)).ResidueField

abbrev NormalizedAnchorFunctionField
    (F : Type u) [Field F] (sigma : Type v)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F)) [P.IsPrime] :=
  (⊥ : Ideal (NormalizedAnchorComponent F sigma P)).ResidueField

theorem normalizedAnchorComponent_algebraMap_injective
    {F : Type u} [Field F] {sigma : Type v}
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hunder : P.under (Polynomial F) = ⊥) :
    Function.Injective
      (algebraMap (Polynomial F) (NormalizedAnchorComponent F sigma P)) := by
  intro f g hfg
  apply sub_eq_zero.mp
  have hzero : algebraMap (Polynomial F)
      (NormalizedAnchorComponent F sigma P) (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  have hmem : algebraMap (Polynomial F)
      (MvPolynomial (NormalizedAnchorIndex sigma) F) (f - g) ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact hzero
  have hsubmem : f - g ∈ P.under (Polynomial F) := hmem
  rw [hunder] at hsubmem
  exact Ideal.mem_bot.mp hsubmem

theorem normalizedAnchorComponent_under_bot
    {F : Type u} [Field F] {sigma : Type v}
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hunder : P.under (Polynomial F) = ⊥) :
    (⊥ : Ideal (NormalizedAnchorComponent F sigma P)).under
      (Polynomial F) = ⊥ := by
  exact Ideal.comap_bot_of_injective
    (algebraMap (Polynomial F) (NormalizedAnchorComponent F sigma P))
    (normalizedAnchorComponent_algebraMap_injective P hunder)

theorem normalizedAnchorFunctionField_finite
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (pivot : sigma) (a : sigma → F) (weight : MvPolynomial sigma F)
    (target : sigma → MvPolynomial (NormalizedAnchorIndex sigma) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a weight target).minimalPrimes)
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight))
    (hunder : P.under (Polynomial F) = ⊥) :
    letI : P.IsPrime := hPmin.isPrime
    let D := NormalizedAnchorComponent F sigma P
    let K := NormalizedAnchorBaseFunctionField F
    let L := NormalizedAnchorFunctionField F sigma P
    letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
      ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
    letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
        (Localization.AtPrime (⊥ : Ideal D)) :=
      Localization.AtPrime.algebraOfLiesOver
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
    letI : Localization.AtPrime.IsLiesOverAlgebra
        (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
    letI : Algebra K L := inferInstance
    Module.Finite K L := by
  letI : P.IsPrime := hPmin.isPrime
  let D := NormalizedAnchorComponent F sigma P
  let K := NormalizedAnchorBaseFunctionField F
  let L := NormalizedAnchorFunctionField F sigma P
  let q := (RingHom.ker (normalizedAnchorEval a weight)).map
    (Ideal.Quotient.mk P)
  letI : (RingHom.ker (normalizedAnchorEval a weight)).IsPrime :=
    RingHom.ker_isPrime _
  letI : q.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P _ hPq
  haveI hqfinite : Algebra.QuasiFiniteAt (Polynomial F) q :=
    normalizedAnchorComponent_quasiFiniteAt pivot a weight target
      hpivot hnorm hweight P hPmin hPq
  haveI hbotfinite : Algebra.QuasiFiniteAt (Polynomial F) (⊥ : Ideal D) :=
    Algebra.QuasiFiniteAt.of_le (show (⊥ : Ideal D) ≤ q from bot_le)
  letI : (⊥ : Ideal D).LiesOver (⊥ : Ideal (Polynomial F)) :=
    ⟨(normalizedAnchorComponent_under_bot P hunder).symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal (Polynomial F)))
      (Localization.AtPrime (⊥ : Ideal D)) :=
    Localization.AtPrime.algebraOfLiesOver
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D)
  letI : Localization.AtPrime.IsLiesOverAlgebra
      (⊥ : Ideal (Polynomial F)) (⊥ : Ideal D) := inferInstance
  letI : Algebra K L := inferInstance
  exact AnchorBranchDominance.finite_residueField_of_under_eq_bot
    (Polynomial F) D (⊥ : Ideal D)
      (normalizedAnchorComponent_under_bot P hunder)

end MatrixSubspace

