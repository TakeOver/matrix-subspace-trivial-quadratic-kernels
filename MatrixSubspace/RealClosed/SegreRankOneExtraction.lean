import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem sum_sq_ne_zero_of_ne_zero
    {F : Type u} [Field F] [IsSemireal F]
    {ι : Type v} [Fintype ι] (x : ι → F) (hx : x ≠ 0) :
    (∑ i : ι, x i ^ 2) ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  intro hsum
  have hj2 : x j ^ 2 ≠ 0 := pow_ne_zero 2 hj
  let s : F := ∑ i ∈ (Finset.univ.erase j), (x i / x j) ^ 2
  have hs : IsSumSq s := by
    exact IsSumSq.sum_sq (Finset.univ.erase j) (fun i => x i / x j)
  apply IsSemireal.one_add_ne_zero hs
  rw [show s = (∑ i ∈ (Finset.univ.erase j), x i ^ 2) / x j ^ 2 by
    simp only [s, div_pow]
    rw [Finset.sum_div]]
  have hdecomp := Finset.add_sum_erase (Finset.univ : Finset ι)
    (fun i => x i ^ 2) (Finset.mem_univ j)
  rw [hsum] at hdecomp
  calc
    1 + (∑ i ∈ Finset.univ.erase j, x i ^ 2) / x j ^ 2 =
        x j ^ 2 / x j ^ 2 +
          (∑ i ∈ Finset.univ.erase j, x i ^ 2) / x j ^ 2 := by
      rw [div_self hj2]
    _ = (x j ^ 2 + ∑ i ∈ Finset.univ.erase j, x i ^ 2) / x j ^ 2 := by
      rw [add_div]
    _ = 0 := by rw [hdecomp, zero_div]

def SegreMinorRelations
    {F : Type u} {σ : Type v} {ι : Type w} [CommRing F]
    (Y : σ → ι → F) : Prop :=
  ∀ b c j k, Y b j * Y c k = Y b k * Y c j

theorem exists_rankOne_factorization_of_segreMinors
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (Y : σ → ι → F) (hY : Y ≠ 0) (hminor : SegreMinorRelations Y) :
    ∃ t : σ → F, ∃ z : ι → F,
      t ≠ 0 ∧ z ≠ 0 ∧ ∀ b j, Y b j = t b * z j := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hY
  obtain ⟨j, hbj⟩ := Function.ne_iff.mp hb
  have hbj' : Y b j ≠ 0 := by simpa using hbj
  let t : σ → F := fun c => Y c j
  let z : ι → F := fun k => Y b k / Y b j
  have ht : t ≠ 0 := by
    intro ht0
    exact hbj (congrFun ht0 b)
  have hzj : z j = 1 := by
    exact div_self hbj'
  have hz : z ≠ 0 := by
    intro hz0
    exact one_ne_zero (hzj.symm.trans (congrFun hz0 j))
  refine ⟨t, z, ht, hz, ?_⟩
  intro c k
  have hm := hminor c b k j
  dsimp [t, z]
  rw [← mul_div_assoc]
  exact (eq_div_iff hbj').2 hm

noncomputable def matrixQuadraticValue
    {F : Type u} {ι : Type v} [Field F] [Fintype ι]
    (B : Matrix ι ι F) (z : ι → F) : F :=
  ∑ j : ι, ∑ k : ι, B j k * z j * z k

theorem target_sum_factorization
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (B : Matrix ι ι F) (Y : σ → ι → F) (t : σ → F) (z : ι → F)
    (hY : ∀ b j, Y b j = t b * z j) :
    (∑ b : σ, ∑ j : ι, ∑ k : ι, B j k * Y b j * Y b k) =
      (∑ b : σ, t b ^ 2) * matrixQuadraticValue B z := by
  classical
  simp_rw [hY]
  simp only [matrixQuadraticValue]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem exists_common_quadratic_zero_of_segre_target
    {F : Type u} [Field F] [IsSemireal F]
    {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (Y : σ → ι → F)
    (hY : Y ≠ 0) (hminor : SegreMinorRelations Y)
    (htarget : ∀ i : σ,
      (∑ b : σ, ∑ j : ι, ∑ k : ι,
        B i j k * Y b j * Y b k) = 0) :
    ∃ z : ι → F, z ≠ 0 ∧
      ∀ i : σ, matrixQuadraticValue (B i) z = 0 := by
  obtain ⟨t, z, ht, hz, hfactor⟩ :=
    exists_rankOne_factorization_of_segreMinors Y hY hminor
  refine ⟨z, hz, ?_⟩
  have hnorm : (∑ b : σ, t b ^ 2) ≠ 0 :=
    sum_sq_ne_zero_of_ne_zero t ht
  intro i
  have hi := htarget i
  rw [target_sum_factorization (B i) Y t z hfactor] at hi
  exact (mul_eq_zero.mp hi).resolve_left hnorm

end MatrixSubspace

