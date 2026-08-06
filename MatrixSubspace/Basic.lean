import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

   
                                     

                                                                           
                                                                           
  

namespace MatrixSubspace

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

                                                                             
                                                 
def diagonalEvaluation (x : V) :
    (V →ₗ[K] Module.Dual K V) →ₗ[K] K where
  toFun A := (A x) x
  map_add' A B := by simp
  map_smul' c A := by simp

@[simp]
theorem diagonalEvaluation_apply (x : V)
    (A : V →ₗ[K] Module.Dual K V) :
    diagonalEvaluation x A = (A x) x :=
  rfl

                                                       
def commonRightKernel
    (M : Submodule K (V →ₗ[K] Module.Dual K V)) : Submodule K V :=
  ⨅ A : M, LinearMap.ker A.1

@[simp]
theorem mem_commonRightKernel_iff
    {M : Submodule K (V →ₗ[K] Module.Dual K V)} {x : V} :
    x ∈ commonRightKernel M ↔ ∀ A ∈ M, A x = 0 := by
  simp only [commonRightKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    Subtype.forall]

end MatrixSubspace
