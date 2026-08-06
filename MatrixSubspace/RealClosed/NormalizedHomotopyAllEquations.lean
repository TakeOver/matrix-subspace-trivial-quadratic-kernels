import MatrixSubspace.RealClosed.NormalizedAnchorChart

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v

theorem normalizedAnchorHomotopy_mem_ideal_of_euler
    {F : Type u} [Field F] {σ : Type v} [Fintype σ]
    (pivot : σ) (a : σ → F) (weight : MvPolynomial σ F)
    (target : σ → MvPolynomial (NormalizedAnchorIndex σ) F)
    (heuler : (∑ i : σ, normalizedAnchorCoord i *
      normalizedAnchorHomotopy a weight target i) = 0)
    (i : σ) :
    normalizedAnchorHomotopy a weight target i ∈
      normalizedAnchorIdeal pivot a weight target := by
  classical
  by_cases hi : i = pivot
  · subst i
    let I := normalizedAnchorIdeal pivot a weight target
    let q := Ideal.Quotient.mk I
    have hchart : q (normalizedAnchorCoord pivot) = 1 := by
      apply sub_eq_zero.mp
      change q (normalizedAnchorCoord pivot - 1) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_range.mpr ⟨some none, rfl⟩)
    have htail : ∀ j : σ, j ≠ pivot →
        q (normalizedAnchorHomotopy a weight target j) = 0 := by
      intro j hj
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span
        (Set.mem_range.mpr ⟨some (some ⟨j, hj⟩), rfl⟩)
    have hmapped := congrArg q heuler
    simp only [map_sum, map_mul, map_zero] at hmapped
    have hsum :
        (∑ j : σ, q (normalizedAnchorCoord j) *
          q (normalizedAnchorHomotopy a weight target j)) =
        q (normalizedAnchorCoord pivot) *
          q (normalizedAnchorHomotopy a weight target pivot) := by
      apply Finset.sum_eq_single pivot
      · intro j _ hj
        rw [htail j hj, mul_zero]
      · intro hp
        exact (hp (Finset.mem_univ pivot)).elim
    rw [hsum, hchart, one_mul] at hmapped
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmapped
  · exact Ideal.subset_span
      (Set.mem_range.mpr ⟨some (some ⟨i, hi⟩), rfl⟩)

end MatrixSubspace

