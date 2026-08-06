import MatrixSubspace.RealClosed.EmptyParameterFamily
import MatrixSubspace.RealClosed.CoordinateBridge
import MatrixSubspace.RealClosed
import MatrixSubspace.RealClosed.NonemptyMatrixFamily

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed_of_nonempty_case
    {F : Type u} [Field F] [IsRealClosed F]
    {sigma : Type v} {iota : Type w}
    [Fintype sigma] [Fintype iota] [DecidableEq iota]
    (B : sigma → Matrix iota iota F)
    (hsing : ∀ t : sigma → F,
      Matrix.det (∑ i : sigma, t i • B i) = 0)
    (hnonempty : Nonempty sigma →
      ∃ z : iota → F, z ≠ 0 ∧
        ∀ i : sigma,
          dotProduct z (Matrix.mulVec (B i) z) = 0) :
    ∃ z : iota → F, z ≠ 0 ∧
      ∀ i : sigma,
        dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  classical
  cases isEmpty_or_nonempty sigma with
  | inl hempty =>
      letI : IsEmpty sigma := hempty
      exact exists_common_quadratic_zero_of_empty_matrixFamily B hsing
  | inr hnon =>
      exact hnonempty hnon

theorem exists_common_quadratic_zero_of_all_singular_realClosed_of_matrix_case
    {F : Type u} [Field F] [IsRealClosed F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (matrixCase : ∀ (m n : Nat)
      (B : Fin m → Matrix (Fin n) (Fin n) F),
      (∀ t : Fin m → F,
        Matrix.det (∑ i : Fin m, t i • B i) = 0) →
      ∃ z : Fin n → F, z ≠ 0 ∧
        ∀ i : Fin m,
          dotProduct z (Matrix.mulVec (B i) z) = 0)
    (M : Submodule F (V →ₗ[F] Module.Dual F V))
    (hsing : ∀ A : V →ₗ[F] Module.Dual F V,
      A ∈ M → ¬ Function.Bijective A) :
    ∃ h : V, h ≠ 0 ∧
      ∀ A : V →ₗ[F] Module.Dual F V, A ∈ M → (A h) h = 0 := by
  let d : Nat := Module.finrank F V
  let b : Module.Basis (Fin d) F V := Module.finBasis F V
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup F
  letI : Module.Free F M := Module.Free.of_divisionRing F M
  let m : Nat := Module.finrank F M
  let c : Module.Basis (Fin m) F M := Module.finBasis F M
  let B : Fin m → Matrix (Fin d) (Fin d) F :=
    fun i => operatorMatrix b (c i).1
  have hsingB : ∀ t : Fin m → F,
      Matrix.det (∑ i : Fin m, t i • B i) = 0 :=
    basisMatrixFamily_all_singular b M c hsing
  obtain ⟨z, hz, hq⟩ := matrixCase m d B hsingB
  exact exists_common_quadratic_zero_of_basisMatrixFamily
    b M c z hz hq

theorem exists_bijective_mem_of_quadraticKernel_eq_singleton_realClosed_of_matrix_case
    {F : Type u} [Field F] [IsRealClosed F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (matrixCase : ∀ (m n : Nat)
      (B : Fin m → Matrix (Fin n) (Fin n) F),
      (∀ t : Fin m → F,
        Matrix.det (∑ i : Fin m, t i • B i) = 0) →
      ∃ z : Fin n → F, z ≠ 0 ∧
        ∀ i : Fin m,
          dotProduct z (Matrix.mulVec (B i) z) = 0)
    (M : Submodule F (V →ₗ[F] Module.Dual F V))
    (hq : quadraticKernel M = ({0} : Set V)) :
    ∃ A : V →ₗ[F] Module.Dual F V,
      A ∈ M ∧ Function.Bijective A := by
  by_contra hnone
  have hsing : ∀ A : V →ₗ[F] Module.Dual F V,
      A ∈ M → ¬ Function.Bijective A := by
    intro A hA hbij
    exact hnone ⟨A, hA, hbij⟩
  obtain ⟨h, hh, hquad⟩ :=
    exists_common_quadratic_zero_of_all_singular_realClosed_of_matrix_case
      matrixCase M hsing
  exact hh ((quadraticKernel_eq_singleton_iff M).mp hq h hquad)

theorem exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed
    {F : Type u} [Field F] [IsRealClosed F]
    {sigma : Type v} {iota : Type w}
    [Fintype sigma] [Fintype iota] [DecidableEq iota]
    (B : sigma → Matrix iota iota F)
    (hsing : ∀ t : sigma → F,
      Matrix.det (∑ i : sigma, t i • B i) = 0) :
    ∃ z : iota → F, z ≠ 0 ∧
      ∀ i : sigma,
        dotProduct z (Matrix.mulVec (B i) z) = 0 := by
  apply exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed_of_nonempty_case
    B hsing
  intro hnonempty
  letI : Nonempty sigma := hnonempty
  exact exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed_nonempty
    B hsing

theorem exists_common_quadratic_zero_of_all_singular_realClosed
    {F : Type u} [Field F] [IsRealClosed F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (M : Submodule F (V →ₗ[F] Module.Dual F V))
    (hsing : ∀ A : V →ₗ[F] Module.Dual F V,
      A ∈ M → ¬ Function.Bijective A) :
    ∃ h : V, h ≠ 0 ∧
      ∀ A : V →ₗ[F] Module.Dual F V, A ∈ M → (A h) h = 0 := by
  exact exists_common_quadratic_zero_of_all_singular_realClosed_of_matrix_case
    (fun m n B hsingB ↦
      exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed
        B hsingB)
    M hsing

theorem exists_bijective_mem_of_quadraticKernel_eq_singleton_realClosed
    {F : Type u} [Field F] [IsRealClosed F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (M : Submodule F (V →ₗ[F] Module.Dual F V))
    (hq : quadraticKernel M = ({0} : Set V)) :
    ∃ A : V →ₗ[F] Module.Dual F V,
      A ∈ M ∧ Function.Bijective A := by
  exact exists_bijective_mem_of_quadraticKernel_eq_singleton_realClosed_of_matrix_case
    (fun m n B hsingB ↦
      exists_common_quadratic_zero_of_all_singular_matrixFamily_realClosed
        B hsingB)
    M hq

end MatrixSubspace

