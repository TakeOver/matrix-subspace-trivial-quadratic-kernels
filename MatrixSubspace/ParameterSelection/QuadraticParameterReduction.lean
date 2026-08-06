import MatrixSubspace.ParameterSelection.LocalizedParameterSelection
import Mathlib.RingTheory.Nullstellensatz

set_option autoImplicit false

   
                                                           

                                                                                           
                                                                                             
                                                                                          
                                                                   
  

namespace MatrixSubspace.ParameterSelection.QuadraticParameterReduction

open scoped BigOperators
open MatrixSubspace.ParameterSelection.LocalizedParameterSelection
open MatrixSubspace.HomogeneousVertexDimension

universe u v

variable {K : Type u} {ι : Type v} [Field K]
variable [Fintype ι] [DecidableEq ι]

                                                     
noncomputable def matrixQuadraticPolynomial (A : Matrix ι ι K) : MvPolynomial ι K :=
  ∑ i : ι, ∑ j : ι,
    MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j

theorem eval_matrixQuadraticPolynomial (A : Matrix ι ι K) (x : ι → K) :
    MvPolynomial.eval x (matrixQuadraticPolynomial A) =
      dotProduct x (Matrix.mulVec A x) := by
  classical
  simp only [matrixQuadraticPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp]
theorem matrixQuadraticPolynomial_add (A B : Matrix ι ι K) :
    matrixQuadraticPolynomial (A + B) =
      matrixQuadraticPolynomial A + matrixQuadraticPolynomial B := by
  classical
  simp only [matrixQuadraticPolynomial, Matrix.add_apply, map_add]
  simp_rw [add_mul]
  simp only [Finset.sum_add_distrib]

@[simp]
theorem matrixQuadraticPolynomial_smul (a : K) (A : Matrix ι ι K) :
    matrixQuadraticPolynomial (a • A) = a • matrixQuadraticPolynomial A := by
  classical
  simp only [matrixQuadraticPolynomial, Matrix.smul_apply, smul_eq_mul, map_mul,
    MvPolynomial.smul_eq_C_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]

                                                                         
noncomputable def matrixQuadraticPolynomialLinear :
    Matrix ι ι K →ₗ[K] MvPolynomial ι K where
  toFun := matrixQuadraticPolynomial
  map_add' := matrixQuadraticPolynomial_add
  map_smul' := matrixQuadraticPolynomial_smul

@[simp]
theorem matrixQuadraticPolynomialLinear_apply (A : Matrix ι ι K) :
    matrixQuadraticPolynomialLinear A = matrixQuadraticPolynomial A :=
  rfl

                                                           
noncomputable def quadraticPolynomialSubmodule (N : Submodule K (Matrix ι ι K)) :
    Submodule K (MvPolynomial ι K) :=
  N.map matrixQuadraticPolynomialLinear

theorem mem_quadraticPolynomialSubmodule_iff
    (N : Submodule K (Matrix ι ι K)) (p : MvPolynomial ι K) :
    p ∈ quadraticPolynomialSubmodule N ↔
      ∃ A : Matrix ι ι K, A ∈ N ∧ matrixQuadraticPolynomial A = p := by
  simp [quadraticPolynomialSubmodule, matrixQuadraticPolynomialLinear]

                                                                       
theorem mem_zeroLocus_span_quadraticPolynomialSubmodule_iff
    (N : Submodule K (Matrix ι ι K)) (x : ι → K) :
    x ∈ MvPolynomial.zeroLocus K
        (Ideal.span (quadraticPolynomialSubmodule N : Set (MvPolynomial ι K))) ↔
      ∀ A : Matrix ι ι K, A ∈ N → dotProduct x (Matrix.mulVec A x) = 0 := by
  rw [MvPolynomial.zeroLocus_span]
  constructor
  · intro hx A hAN
    have hq := hx (matrixQuadraticPolynomial A)
      ((mem_quadraticPolynomialSubmodule_iff N _).mpr ⟨A, hAN, rfl⟩)
    simpa [eval_matrixQuadraticPolynomial] using hq
  · intro hx p hp
    obtain ⟨A, hAN, rfl⟩ := (mem_quadraticPolynomialSubmodule_iff N p).mp hp
    simpa [eval_matrixQuadraticPolynomial] using hx A hAN

                                                                                                
                       
theorem zeroLocus_span_quadraticPolynomialSubmodule_eq_singleton
    (N : Submodule K (Matrix ι ι K))
    (hbase : ∀ x : ι → K,
      (∀ A : Matrix ι ι K, A ∈ N → dotProduct x (Matrix.mulVec A x) = 0) → x = 0) :
    MvPolynomial.zeroLocus K
        (Ideal.span (quadraticPolynomialSubmodule N : Set (MvPolynomial ι K))) = {0} := by
  ext x
  rw [mem_zeroLocus_span_quadraticPolynomialSubmodule_iff]
  constructor
  · exact fun hx => hbase x hx
  · intro hx
    subst x
    intro A hAN
    simp

                                                                                        
theorem vanishingIdeal_singleton_zero_eq_vertexIdeal :
    MvPolynomial.vanishingIdeal K ({0} : Set (ι → K)) =
      vertexIdeal (ι := ι) (K := K) := by
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff,
    mem_vertexIdeal_iff_coeff_zero]
  simp [MvPolynomial.aeval_def, MvPolynomial.constantCoeff_eq]

                                                                                              
                                    
theorem radical_span_quadraticPolynomialSubmodule_eq_vertexIdeal
    [IsAlgClosed K]
    (N : Submodule K (Matrix ι ι K))
    (hbase : ∀ x : ι → K,
      (∀ A : Matrix ι ι K, A ∈ N → dotProduct x (Matrix.mulVec A x) = 0) → x = 0) :
    (Ideal.span (quadraticPolynomialSubmodule N : Set (MvPolynomial ι K))).radical =
      vertexIdeal (ι := ι) (K := K) := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := K) (K := K)]
  rw [zeroLocus_span_quadraticPolynomialSubmodule_eq_singleton N hbase]
  exact vanishingIdeal_singleton_zero_eq_vertexIdeal

                                                                                              
theorem exists_matrix_list_of_forall_mem_quadraticPolynomialSubmodule
    (N : Submodule K (Matrix ι ι K)) :
    ∀ ps : List (MvPolynomial ι K),
      (∀ p ∈ ps, p ∈ quadraticPolynomialSubmodule N) →
      ∃ As : List (Matrix ι ι K),
        As.length = ps.length ∧
        (∀ A ∈ As, A ∈ N) ∧
        As.map matrixQuadraticPolynomial = ps := by
  intro ps hps
  induction ps with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons p ps ih =>
      obtain ⟨A, hAN, hAp⟩ :=
        (mem_quadraticPolynomialSubmodule_iff N p).mp
          (hps p List.mem_cons_self)
      obtain ⟨As, hAsLength, hAsN, hAsMap⟩ := ih fun q hq =>
        hps q (List.mem_cons_of_mem p hq)
      refine ⟨A :: As, by simp [hAsLength], ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hAN
        · exact hAsN B hB
      · simp only [List.map_cons, hAsMap]
        rw [hAp]

                                                                                          
                                                                                                
theorem exists_matrix_parameter_list_of_basepoint_free
    [IsAlgClosed K]
    (N : Submodule K (Matrix ι ι K))
    (hbase : ∀ x : ι → K,
      (∀ A : Matrix ι ι K, A ∈ N → dotProduct x (Matrix.mulVec A x) = 0) → x = 0) :
    ∃ As : List (Matrix ι ι K),
      As.length = Fintype.card ι ∧
      (∀ A ∈ As, A ∈ N) ∧
      (Ideal.ofList ((As.map matrixQuadraticPolynomial).map
        (algebraMap (MvPolynomial ι K)
          (VertexLocalization (K := K) (ι := ι))))).radical =
        IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι)) := by
  obtain ⟨ps, hpsLength, hpsN, hpsRadical⟩ :=
    exists_parameter_list_in_original_submodule
      (quadraticPolynomialSubmodule N)
      (radical_span_quadraticPolynomialSubmodule_eq_vertexIdeal N hbase)
  obtain ⟨As, hAsLength, hAsN, hAsMap⟩ :=
    exists_matrix_list_of_forall_mem_quadraticPolynomialSubmodule N ps hpsN
  refine ⟨As, ?_, hAsN, ?_⟩
  · calc
      As.length = ps.length := hAsLength
      _ = Nat.card ι := hpsLength
      _ = Fintype.card ι := Nat.card_eq_fintype_card
  · rw [hAsMap]
    exact hpsRadical

end MatrixSubspace.ParameterSelection.QuadraticParameterReduction
