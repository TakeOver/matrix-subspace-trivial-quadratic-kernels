import MatrixSubspace.PolynomialMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open scoped BigOperators

namespace MatrixSubspace

universe u v w

variable {F : Type u} [Field F]
variable {σ : Type v} [Fintype σ]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

theorem homogeneousComponent_succ_X_mul
    (i : σ) (d : ℕ) (p : MvPolynomial σ F) :
    MvPolynomial.homogeneousComponent (d + 1) (MvPolynomial.X i * p) =
      MvPolynomial.X i * MvPolynomial.homogeneousComponent d p := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  rw [MvPolynomial.coeff_X_mul' m i
    (MvPolynomial.homogeneousComponent d p)]
  rw [MvPolynomial.coeff_X_mul' m i p]
  by_cases hi : i ∈ m.support
  · rw [if_pos hi, if_pos hi, MvPolynomial.coeff_homogeneousComponent]
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hm : Finsupp.single i 1 + (m - Finsupp.single i 1) = m :=
      add_tsub_cancel_of_le hle
    have hdmap := congrArg Finsupp.degree hm
    rw [map_add, Finsupp.degree_single] at hdmap
    have hdeg : Finsupp.degree m =
        1 + Finsupp.degree (m - Finsupp.single i 1) := hdmap.symm
    have hiff : Finsupp.degree m = d + 1 ↔
        Finsupp.degree (m - Finsupp.single i 1) = d := by
      omega
    simp only [hiff]
  · simp [hi]

theorem exists_universal_polynomial_kernel
    (A : σ → Matrix ι ι F) (hdet : universalDeterminant A = 0) :
    ∃ y : ι → MvPolynomial σ F, y ≠ 0 ∧
      Matrix.mulVec (universalMatrix A) y = 0 := by
  exact Matrix.exists_mulVec_eq_zero_iff.mpr hdet

theorem exists_homogeneous_universal_polynomial_kernel
    (A : σ → Matrix ι ι F) (hdet : universalDeterminant A = 0) :
    ∃ d : ℕ, ∃ y : ι → MvPolynomial σ F, y ≠ 0 ∧
      (∀ j, (y j).IsHomogeneous d) ∧
      Matrix.mulVec (universalMatrix A) y = 0 := by
  classical
  obtain ⟨y, hy, hker⟩ := exists_universal_polynomial_kernel A hdet
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hj
  let d : ℕ := m.degree
  let z : ι → MvPolynomial σ F :=
    fun k ↦ MvPolynomial.homogeneousComponent d (y k)
  have hzj : z j ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (MvPolynomial.coeff m) hzero
    have hmcoeff : MvPolynomial.coeff m (y j) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    simp only [z, MvPolynomial.coeff_homogeneousComponent, d,
      MvPolynomial.coeff_zero] at hcoeff
    exact hmcoeff hcoeff
  have hz : z ≠ 0 := by
    intro hzero
    exact hzj (congrFun hzero j)
  have hzhom : ∀ k, (z k).IsHomogeneous d := by
    intro k
    exact MvPolynomial.homogeneousComponent_isHomogeneous d (y k)
  have hzker : Matrix.mulVec (universalMatrix A) z = 0 := by
    funext row
    have hrow := congrFun hker row
    have hc := congrArg (MvPolynomial.homogeneousComponent (d + 1)) hrow
    simp only [Matrix.mulVec, Pi.zero_apply, map_zero, map_sum] at hc ⊢
    simp only [universalMatrix] at hc ⊢
    simp only [dotProduct] at hc ⊢
    have hterm (col : ι) (param : σ) :
        MvPolynomial.homogeneousComponent (d + 1)
          ((MvPolynomial.C (A param row col) * MvPolynomial.X param) * y col) =
        (MvPolynomial.C (A param row col) * MvPolynomial.X param) * z col := by
      rw [mul_assoc, MvPolynomial.homogeneousComponent_C_mul,
        homogeneousComponent_succ_X_mul]
      simp only [z, mul_assoc]
    have hcol (col : ι) :
        MvPolynomial.homogeneousComponent (d + 1)
          ((∑ param : σ,
            MvPolynomial.C (A param row col) * MvPolynomial.X param) * y col) =
        ∑ param : σ,
          (MvPolynomial.C (A param row col) * MvPolynomial.X param) * z col := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro param _
      exact hterm col param
    rw [map_sum] at hc
    simp_rw [hcol] at hc
    simp_rw [Finset.sum_mul] at ⊢
    exact hc
  exact ⟨d, z, hz, hzhom, hzker⟩

theorem universalMatrix_eq_sum_smul (A : σ → Matrix ι ι F) :
    universalMatrix A =
      ∑ i : σ, (MvPolynomial.X i : MvPolynomial σ F) •
        (A i).map MvPolynomial.C := by
  apply Matrix.ext
  intro row col
  simp [universalMatrix, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.map_apply, mul_comm]

theorem universal_polynomial_kernel_relation
    (A : σ → Matrix ι ι F) (y : ι → MvPolynomial σ F)
    (hy : Matrix.mulVec (universalMatrix A) y = 0) :
    ∑ i : σ, MvPolynomial.X i *
      dotProduct y (Matrix.mulVec ((A i).map MvPolynomial.C) y) = 0 := by
  have hmatrix : Matrix.mulVec (universalMatrix A) y =
      ∑ i : σ, (MvPolynomial.X i : MvPolynomial σ F) •
        Matrix.mulVec ((A i).map MvPolynomial.C) y := by
    rw [universalMatrix_eq_sum_smul, Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_mulVec]
  have hdot : dotProduct y (Matrix.mulVec (universalMatrix A) y) =
      ∑ i : σ, MvPolynomial.X i *
        dotProduct y (Matrix.mulVec ((A i).map MvPolynomial.C) y) := by
    rw [hmatrix, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_smul]
    rfl
  rw [← hdot, hy]
  simp

theorem matrixQuadratic_isHomogeneous
    (B : Matrix ι ι F) (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) :
    (dotProduct y (Matrix.mulVec (B.map MvPolynomial.C) y)).IsHomogeneous
      (d + d) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro row _
  apply (hy row).mul
  apply MvPolynomial.IsHomogeneous.sum
  intro col _
  exact (hy col).C_mul (B row col)

theorem exists_homogeneous_universal_polynomial_kernel_with_relation
    (A : σ → Matrix ι ι F) (hdet : universalDeterminant A = 0) :
    ∃ d : ℕ, ∃ y : ι → MvPolynomial σ F, y ≠ 0 ∧
      (∀ j, (y j).IsHomogeneous d) ∧
      Matrix.mulVec (universalMatrix A) y = 0 ∧
      (∀ i, (dotProduct y
        (Matrix.mulVec ((A i).map MvPolynomial.C) y)).IsHomogeneous (d + d)) ∧
      ∑ i : σ, MvPolynomial.X i *
        dotProduct y (Matrix.mulVec ((A i).map MvPolynomial.C) y) = 0 := by
  obtain ⟨d, y, hy, hhom, hker⟩ :=
    exists_homogeneous_universal_polynomial_kernel A hdet
  exact ⟨d, y, hy, hhom, hker,
    fun i ↦ matrixQuadratic_isHomogeneous (A i) d y hhom,
    universal_polynomial_kernel_relation A y hker⟩

end MatrixSubspace

