import MatrixSubspace.RealClosed.NormalizedAnchorFunctionFieldData
import MatrixSubspace.RealClosed.LocalizationFractionField
import MatrixSubspace.RealClosed.IntegralClosureToDVR
import MatrixSubspace.RealClosed.FiberPlaceInjectivity

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

universe u v

noncomputable def normalizedAnchorComponentEval
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    NormalizedAnchorComponent F sigma P →+* F :=
  Ideal.Quotient.lift P (normalizedAnchorEval a weight) hPq

theorem normalizedAnchorComponentEval_surjective
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    Function.Surjective (normalizedAnchorComponentEval a weight P hPq) := by
  intro c
  refine ⟨Ideal.Quotient.mk P (MvPolynomial.C c), ?_⟩
  simp [normalizedAnchorComponentEval, normalizedAnchorEval]

theorem normalizedAnchorComponentEval_ker
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    RingHom.ker (normalizedAnchorComponentEval a weight P hPq) =
      (RingHom.ker (normalizedAnchorEval a weight)).map
        (Ideal.Quotient.mk P) := by
  exact Ideal.ker_quotient_lift _ hPq

@[simp]
theorem normalizedAnchorComponentEval_algebraMap
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F))
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight))
    (f : Polynomial F) :
    normalizedAnchorComponentEval a weight P hPq
        (algebraMap (Polynomial F)
          (NormalizedAnchorComponent F sigma P) f) =
      f.eval 1 := by
  change normalizedAnchorEval a weight
      (algebraMap (Polynomial F)
        (MvPolynomial (NormalizedAnchorIndex sigma) F) f) = f.eval 1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [normalizedAnchor_algebraMap_C, normalizedAnchor_algebraMap_X,
        normalizedAnchorEval, normalizedAnchorParameter,
        normalizedAnchorAssignment]

noncomputable def normalizedAnchorComponentLocalEval
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F)) [P.IsPrime]
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    let q := RingHom.ker (normalizedAnchorEval a weight)
    letI : q.IsPrime := RingHom.ker_isPrime _
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    Localization.AtPrime qbar →+* F := by
  let q := RingHom.ker (normalizedAnchorEval a weight)
  letI : q.IsPrime := RingHom.ker_isPrime _
  let qbar := q.map (Ideal.Quotient.mk P)
  letI : qbar.IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
  let e := normalizedAnchorComponentEval a weight P hPq
  exact IsLocalization.lift fun y : qbar.primeCompl ↦ by
    rw [isUnit_iff_ne_zero]
    intro hy
    apply y.2
    change (y.1 : NormalizedAnchorComponent F sigma P) ∈
      (RingHom.ker (normalizedAnchorEval a weight)).map
        (Ideal.Quotient.mk P)
    rw [← normalizedAnchorComponentEval_ker a weight P hPq]
    change e y.1 = 0 at hy
    exact RingHom.mem_ker.mpr hy

@[simp]
theorem normalizedAnchorComponentLocalEval_comp
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F)) [P.IsPrime]
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    let q := RingHom.ker (normalizedAnchorEval a weight)
    letI : q.IsPrime := RingHom.ker_isPrime _
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    (normalizedAnchorComponentLocalEval a weight P hPq).comp
        (algebraMap (NormalizedAnchorComponent F sigma P)
          (Localization.AtPrime qbar)) =
      normalizedAnchorComponentEval a weight P hPq := by
  dsimp only
  letI : (RingHom.ker (normalizedAnchorEval a weight)).IsPrime :=
    RingHom.ker_isPrime _
  letI : ((RingHom.ker (normalizedAnchorEval a weight)).map
      (Ideal.Quotient.mk P)).IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P _ hPq
  apply RingHom.ext
  intro d
  rw [RingHom.comp_apply]
  change IsLocalization.lift _
      (algebraMap (NormalizedAnchorComponent F sigma P)
        (Localization.AtPrime
          ((RingHom.ker (normalizedAnchorEval a weight)).map
            (Ideal.Quotient.mk P))) d) =
    normalizedAnchorComponentEval a weight P hPq d
  rw [IsLocalization.lift_eq]

theorem normalizedAnchorComponentLocalEval_surjective
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F)) [P.IsPrime]
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    let q := RingHom.ker (normalizedAnchorEval a weight)
    letI : q.IsPrime := RingHom.ker_isPrime _
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    Function.Surjective
      (normalizedAnchorComponentLocalEval a weight P hPq) := by
  dsimp only
  letI : (RingHom.ker (normalizedAnchorEval a weight)).IsPrime :=
    RingHom.ker_isPrime _
  letI : ((RingHom.ker (normalizedAnchorEval a weight)).map
      (Ideal.Quotient.mk P)).IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P _ hPq
  intro c
  obtain ⟨d, hd⟩ := normalizedAnchorComponentEval_surjective a weight P hPq c
  refine ⟨algebraMap (NormalizedAnchorComponent F sigma P)
    (Localization.AtPrime
      ((RingHom.ker (normalizedAnchorEval a weight)).map
        (Ideal.Quotient.mk P))) d, ?_⟩
  rw [← RingHom.comp_apply,
    normalizedAnchorComponentLocalEval_comp a weight P hPq, hd]

@[simp]
theorem normalizedAnchorComponentLocalEval_algebraMap
    {F : Type u} [Field F] {sigma : Type v} [Fintype sigma]
    (a : sigma → F) (weight : MvPolynomial sigma F)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex sigma) F)) [P.IsPrime]
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight))
    (f : Polynomial F) :
    let q := RingHom.ker (normalizedAnchorEval a weight)
    letI : q.IsPrime := RingHom.ker_isPrime _
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    normalizedAnchorComponentLocalEval a weight P hPq
        (algebraMap (Polynomial F) (Localization.AtPrime qbar) f) =
      f.eval 1 := by
  dsimp only
  letI : (RingHom.ker (normalizedAnchorEval a weight)).IsPrime :=
    RingHom.ker_isPrime _
  letI : ((RingHom.ker (normalizedAnchorEval a weight)).map
      (Ideal.Quotient.mk P)).IsPrime :=
    DominantComponentAnchorDVR.quotientComponent_map_isPrime P _ hPq
  rw [IsScalarTower.algebraMap_apply (Polynomial F)
    (NormalizedAnchorComponent F sigma P)]
  rw [← RingHom.comp_apply,
    normalizedAnchorComponentLocalEval_comp a weight P hPq,
    normalizedAnchorComponentEval_algebraMap]

end MatrixSubspace

