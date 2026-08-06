import MatrixSubspace.RealClosed.NormalizedAnchorDominantComponent
import MatrixSubspace.RealClosed.MappedFiberQuasiFinite
import MatrixSubspace.RealClosed.AnchorBranchDominance
import MatrixSubspace.RealClosed.PolynomialPoint

set_option autoImplicit false

namespace MatrixSubspace

universe u v

theorem normalizedAnchor_quotient_algebraMap_X_sub_one
    {F : Type u} [Field F] {σ : Type v}
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F)) :
    algebraMap (Polynomial F)
        (MvPolynomial (NormalizedAnchorIndex σ) F ⧸ P)
        (Polynomial.X - Polynomial.C 1) =
      Ideal.Quotient.mk P (normalizedAnchorParameter - 1) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial F)
    (MvPolynomial (NormalizedAnchorIndex σ) F)]
  rw [normalizedAnchor_algebraMap_X_sub_one]
  rw [Ideal.Quotient.algebraMap_eq]

theorem normalizedAnchorComponent_quasiFiniteAt
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (hpivot : a pivot = 1)
    (hnorm : normalizedAnchorNormValue a ≠ 0)
    (hweight : MvPolynomial.eval a weight ≠ 0)
    (P : Ideal (MvPolynomial (NormalizedAnchorIndex σ) F))
    (hPmin : P ∈ (normalizedAnchorIdeal pivot a weight target).minimalPrimes)
    (hPq : P ≤ RingHom.ker (normalizedAnchorEval a weight)) :
    letI : P.IsPrime := hPmin.isPrime
    let q := RingHom.ker (normalizedAnchorEval a weight)
    letI : q.IsPrime := RingHom.ker_isPrime _
    let qbar := q.map (Ideal.Quotient.mk P)
    letI : qbar.IsPrime :=
      DominantComponentAnchorDVR.quotientComponent_map_isPrime P q hPq
    Algebra.QuasiFiniteAt (Polynomial F) qbar := by
  let A := MvPolynomial (NormalizedAnchorIndex σ) F
  let J : Ideal A := normalizedAnchorIdeal pivot a weight target
  let q : Ideal A := RingHom.ker (normalizedAnchorEval a weight)
  let B := A ⧸ P
  let f : A →+* B := Ideal.Quotient.mk P
  let qbar : Ideal B := q.map f
  haveI : P.IsPrime := hPmin.isPrime
  letI : q.IsPrime := RingHom.ker_isPrime _
  have hqmax : q.IsMaximal := mvPolynomial_evalKernel_isMaximal
    (normalizedAnchorAssignment a weight)
  letI : q.IsMaximal := hqmax
  haveI : qbar.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective (by simpa [A, B, f, q] using hPq)
  have hqeq : q = J ⊔ Ideal.span {normalizedAnchorParameter - 1} := by
    simpa [A, q, J, normalizedAnchorFiberIdeal] using
      (normalizedAnchorFiberIdeal_eq_evalKernel
        pivot a weight target hpivot hnorm hweight).symm
  have hqbar : qbar = Ideal.span {f (normalizedAnchorParameter - 1)} := by
    simpa [A, B, qbar, q, J, f] using
      DominantComponentAnchorDVR.map_eq_span_of_eq_sup_span_of_le
        J P q (normalizedAnchorParameter - 1) hPmin.le hqeq
  let p := polynomialPointIdeal F 1
  have hpmap : p.map (algebraMap (Polynomial F) B) = qbar := by
    change (Ideal.span {Polynomial.X - Polynomial.C 1}).map
      (algebraMap (Polynomial F) B) = qbar
    rw [Ideal.map_span, Set.image_singleton,
      normalizedAnchor_quotient_algebraMap_X_sub_one]
    exact hqbar.symm
  have hpmax : p.IsMaximal := inferInstance
  have hpunder : p = qbar.under (Polynomial F) := by
    apply hpmax.eq_of_le
      (inferInstance : (qbar.under (Polynomial F)).IsPrime).ne_top
    exact Ideal.le_comap_of_map_le hpmap.le
  have hmapUnder : qbar =
      (qbar.under (Polynomial F)).map (algebraMap (Polynomial F) B) := by
    rw [← hpunder, hpmap]
  exact MappedFiberQuasiFinite.quasiFiniteAt_of_eq_map_under qbar hmapUnder

end MatrixSubspace

