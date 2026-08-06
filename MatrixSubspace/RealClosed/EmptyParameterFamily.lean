import MatrixSubspace.PolynomialMatrix

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem exists_nonzero_function_of_nonempty
    {F : Type u} [Zero F] [One F] [NeZero (1 : F)]
    {ι : Type v} [DecidableEq ι] [Nonempty ι] :
    ∃ z : ι → F, z ≠ 0 := by
  let j : ι := Classical.choice inferInstance
  let z : ι → F := fun i => if i = j then 1 else 0
  refine ⟨z, ?_⟩
  intro hzero
  have hj := congrFun hzero j
  have hzj : z j = 1 := by simp [z]
  rw [hzj] at hj
  exact (NeZero.ne (1 : F)) (by simpa using hj)

theorem exists_common_quadratic_zero_of_empty_matrixFamily
    {F : Type u} [Field F]
    {σ : Type v} {ι : Type w}
    [Fintype σ] [IsEmpty σ] [Fintype ι] [DecidableEq ι]
    (B : σ → Matrix ι ι F)
    (hsing : ∀ t : σ → F,
      Matrix.det (∑ i : σ, t i • B i) = 0) :
    ∃ z : ι → F, z ≠ 0 ∧
      ∀ i : σ, dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  classical
  have hι : Nonempty ι := by
    by_contra hnone
    letI : IsEmpty ι := not_nonempty_iff.mp hnone
    have hzero := hsing (0 : σ → F)
    simpa using hzero
  letI : Nonempty ι := hι
  obtain ⟨z, hz⟩ := exists_nonzero_function_of_nonempty (F := F) (ι := ι)
  refine ⟨z, hz, ?_⟩
  intro i
  exact isEmptyElim i

end MatrixSubspace

