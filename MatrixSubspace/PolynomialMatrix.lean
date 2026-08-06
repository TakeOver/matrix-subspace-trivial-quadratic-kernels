import MatrixSubspace.CoordinateBridge
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

   
                                                 
  

open scoped BigOperators

namespace MatrixSubspace

universe u v w

variable {K : Type u} [Field K]
variable {σ : Type v} [Fintype σ]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

                                                                             
                 
noncomputable def universalMatrix (A : σ → Matrix ι ι K) :
    Matrix ι ι (MvPolynomial σ K) :=
  fun r c => ∑ i : σ, MvPolynomial.C (A i r c) * MvPolynomial.X i

theorem eval_universalMatrix (A : σ → Matrix ι ι K) (t : σ → K) :
    (MvPolynomial.eval t).mapMatrix (universalMatrix A) =
      ∑ i : σ, t i • A i := by
  ext r c
  simp [universalMatrix, Matrix.sum_apply, Matrix.smul_apply, mul_comm]

                                                           
noncomputable def universalDeterminant (A : σ → Matrix ι ι K) :
    MvPolynomial σ K :=
  (universalMatrix A).det

theorem eval_universalDeterminant (A : σ → Matrix ι ι K) (t : σ → K) :
    MvPolynomial.eval t (universalDeterminant A) =
      Matrix.det (∑ i : σ, t i • A i) := by
  rw [universalDeterminant, RingHom.map_det, eval_universalMatrix]

omit [Fintype σ] in
theorem exists_eval_ne_zero_iff [Infinite K] (p : MvPolynomial σ K) :
    (∃ t : σ → K, MvPolynomial.eval t p ≠ 0) ↔ p ≠ 0 := by
  constructor
  · rintro ⟨t, ht⟩ rfl
    exact ht (map_zero _)
  · intro hp
    by_contra h
    apply hp
    apply MvPolynomial.funext
    intro t
    by_contra ht
    exact h ⟨t, ht⟩

theorem universalDeterminant_ne_zero_iff [Infinite K]
    (A : σ → Matrix ι ι K) :
    universalDeterminant A ≠ 0 ↔
      ∃ t : σ → K, Matrix.det (∑ i : σ, t i • A i) ≠ 0 := by
  rw [← exists_eval_ne_zero_iff (universalDeterminant A)]
  apply exists_congr
  intro t
  rw [eval_universalDeterminant]

theorem universalDeterminant_eq_zero_iff [Infinite K]
    (A : σ → Matrix ι ι K) :
    universalDeterminant A = 0 ↔
      ∀ t : σ → K, Matrix.det (∑ i : σ, t i • A i) = 0 := by
  constructor
  · intro h t
    rw [← eval_universalDeterminant A t, h]
    exact map_zero _
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := (universalDeterminant_ne_zero_iff A).mp hne
    exact ht (h t)

end MatrixSubspace
