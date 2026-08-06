import MatrixSubspace.Geometry.CodimensionExchange
import Mathlib.LinearAlgebra.Basis.Bilinear

set_option autoImplicit false

   
                                                          

                                                                                           
                                                                       
                                                    

                                

                                                              
                                                                                        
                                                                                    
                                                

                                                                                          
                                                                                          
                                                                                           
                                                                                          
                                                                        
  

open scoped BigOperators

namespace MatrixSubspace.Geometry.TrilinearIncidenceExchange

noncomputable section

open MatrixSubspace.Geometry.RectangularIncidenceExchange

universe u v w z

variable {K : Type u} [Field K]

                                                                               
abbrev ParameterRing (K : Type u) [CommSemiring K] (r : ℕ) :=
  MvPolynomial (Fin r) K

                                                                                       
                              
abbrev XYAmbientRing (K : Type u) [CommSemiring K] (q r : ℕ) :=
  MvPolynomial (Fin q) (ParameterRing K r)

                                                                                       
                              
abbrev EYAmbientRing (K : Type u) [CommSemiring K] (p r : ℕ) :=
  MvPolynomial (Fin p) (ParameterRing K r)

                                                                             
def matrixAtParameter {p q r : ℕ} (T : Fin p → Fin q → Fin r → K)
    (y : Fin r → K) : Matrix (Fin p) (Fin q) K :=
  fun i j ↦ ∑ a : Fin r, T i j a * y a

                                                                             
def parameterMatrix {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :
    Matrix (Fin p) (Fin q) (ParameterRing K r) :=
  fun i j ↦ ∑ a : Fin r, MvPolynomial.C (T i j a) * MvPolynomial.X a

                                                                
                                       
def trilinearEval {p q r : ℕ} (T : Fin p → Fin q → Fin r → K)
    (e : Fin p → K) (x : Fin q → K) (y : Fin r → K) : K :=
  dotProduct e (Matrix.mulVec (matrixAtParameter T y) x)

                                                              
def parameterEvalHom {r : ℕ} (y : Fin r → K) : ParameterRing K r →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) y

                                                                                           
                          
def nestedEvalHom {n r : ℕ} (z : Fin n → K) (y : Fin r → K) :
    MvPolynomial (Fin n) (ParameterRing K r) →+* K :=
  MvPolynomial.eval₂Hom (parameterEvalHom y) z

@[simp]
theorem parameterEvalHom_parameterMatrix {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K) (y : Fin r → K) (i : Fin p) (j : Fin q) :
    parameterEvalHom y (parameterMatrix T i j) = matrixAtParameter T y i j := by
  simp [parameterEvalHom, parameterMatrix, matrixAtParameter]

@[simp]
theorem nestedEvalHom_rowLinearForm_xy {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K)
    (x : Fin q → K) (y : Fin r → K) (i : Fin p) :
    nestedEvalHom x y (rowLinearFormRect (parameterMatrix T) i) =
      Matrix.mulVec (matrixAtParameter T y) x i := by
  simp [nestedEvalHom, rowLinearFormRect, Matrix.mulVec, dotProduct]

@[simp]
theorem nestedEvalHom_rowLinearForm_ey {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K)
    (e : Fin p → K) (y : Fin r → K) (j : Fin q) :
    nestedEvalHom e y (rowLinearFormRect (parameterMatrix T).transpose j) =
      Matrix.mulVec (matrixAtParameter T y).transpose e j := by
  simp [nestedEvalHom, rowLinearFormRect, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

                                                         
abbrev XYIncidenceIdeal {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :
    Ideal (XYAmbientRing K q r) :=
  rowIdealRect (parameterMatrix T)

                                                         
abbrev EYIncidenceIdeal {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :
    Ideal (EYAmbientRing K p r) :=
  rowIdealRect (parameterMatrix T).transpose

                                                      
abbrev XYIncidenceRing {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :=
  XYAmbientRing K q r ⧸ XYIncidenceIdeal T

                                                      
abbrev EYIncidenceRing {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :=
  EYAmbientRing K p r ⧸ EYIncidenceIdeal T

                                                                                 
def nestedZeroLocus {n r : ℕ} (I : Ideal (MvPolynomial (Fin n) (ParameterRing K r))) :
    Set ((Fin n → K) × (Fin r → K)) :=
  {zy | I ≤ RingHom.ker (nestedEvalHom zy.1 zy.2)}

                                                     
abbrev XYIncidenceZeroLocus {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :=
  nestedZeroLocus (XYIncidenceIdeal T)

                                                     
abbrev EYIncidenceZeroLocus {p q r : ℕ} (T : Fin p → Fin q → Fin r → K) :=
  nestedZeroLocus (EYIncidenceIdeal T)

theorem rowIdealRect_le_evalKernel_iff {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) (ParameterRing K r))
    (z : Fin n → K) (y : Fin r → K) :
    rowIdealRect M ≤ RingHom.ker (nestedEvalHom z y) ↔
      ∀ i : Fin m, nestedEvalHom z y (rowLinearFormRect M i) = 0 := by
  rw [rowIdealRect, Ideal.span_le]
  constructor
  · intro h i
    simpa [RingHom.mem_ker] using h (Set.mem_range_self i)
  · intro h f hf
    obtain ⟨i, rfl⟩ := hf
    simpa [RingHom.mem_ker] using h i

theorem forall_dotProduct_eq_zero_iff {n : ℕ} (v : Fin n → K) :
    (∀ z : Fin n → K, dotProduct z v = 0) ↔ v = 0 := by
  constructor
  · intro h
    funext i
    simpa [dotProduct, Pi.single_apply] using h (Pi.single i 1)
  · rintro rfl z
    simp

theorem trilinearEval_eq_transpose {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K)
    (e : Fin p → K) (x : Fin q → K) (y : Fin r → K) :
    trilinearEval T e x y =
      dotProduct x (Matrix.mulVec (matrixAtParameter T y).transpose e) := by
  exact (Matrix.dotProduct_transpose_mulVec (matrixAtParameter T y) x e).symm

                                                                                       
                                                               
theorem mem_XYIncidenceZeroLocus_iff_forall_e {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K)
    (x : Fin q → K) (y : Fin r → K) :
    (x, y) ∈ XYIncidenceZeroLocus T ↔
      ∀ e : Fin p → K, trilinearEval T e x y = 0 := by
  rw [show ((x, y) ∈ XYIncidenceZeroLocus T) =
      (rowIdealRect (parameterMatrix T) ≤ RingHom.ker (nestedEvalHom x y)) by rfl,
    rowIdealRect_le_evalKernel_iff]
  simp only [nestedEvalHom_rowLinearForm_xy]
  constructor
  · intro h
    have hv : Matrix.mulVec (matrixAtParameter T y) x = 0 := funext h
    intro e
    simp [trilinearEval, hv]
  · intro h i
    have hi := h (Pi.single i 1)
    simpa [trilinearEval, dotProduct, Pi.single_apply] using hi

                                                                                       
                                                                          
theorem mem_EYIncidenceZeroLocus_iff_forall_x {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K)
    (e : Fin p → K) (y : Fin r → K) :
    (e, y) ∈ EYIncidenceZeroLocus T ↔
      ∀ x : Fin q → K, trilinearEval T e x y = 0 := by
  rw [show ((e, y) ∈ EYIncidenceZeroLocus T) =
      (rowIdealRect (parameterMatrix T).transpose ≤
        RingHom.ker (nestedEvalHom e y)) by rfl,
    rowIdealRect_le_evalKernel_iff]
  simp only [nestedEvalHom_rowLinearForm_ey]
  constructor
  · intro h
    have hv : Matrix.mulVec (matrixAtParameter T y).transpose e = 0 := funext h
    intro x
    rw [trilinearEval_eq_transpose, hv]
    simp
  · intro h j
    have hj := h (Pi.single j 1)
    rw [trilinearEval_eq_transpose] at hj
    simpa [dotProduct, Pi.single_apply] using hj

                                                                                       
                                                                       
theorem incidence_ringKrullDim_add_eq {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K) :
    ringKrullDim (XYIncidenceRing T) + p =
      ringKrullDim (EYIncidenceRing T) + q := by
  exact MatrixSubspace.Geometry.codim_incidence_swap
    (K := K) (parameterMatrix T)

theorem ringKrullDim_XYAmbientRing (q r : ℕ) :
    ringKrullDim (XYAmbientRing K q r) = (q + r : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp [Nat.cast_add, add_comm]

theorem ringKrullDim_EYAmbientRing (p r : ℕ) :
    ringKrullDim (EYAmbientRing K p r) = (p + r : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp [Nat.cast_add, add_comm]

                                                                         

                                                

                                                                                            
                                              
theorem trilinear_codim_incidence_swap {p q r : ℕ}
    (T : Fin p → Fin q → Fin r → K) :
    ringKrullDim (XYIncidenceRing T) + ringKrullDim (EYAmbientRing K p r) =
      ringKrullDim (EYIncidenceRing T) + ringKrullDim (XYAmbientRing K q r) := by
  rw [ringKrullDim_EYAmbientRing, ringKrullDim_XYAmbientRing]
  have h : ringKrullDim (XYIncidenceRing T) + (p : WithBot ENat) =
      ringKrullDim (EYIncidenceRing T) + (q : WithBot ENat) :=
    incidence_ringKrullDim_add_eq T
  calc
    ringKrullDim (XYIncidenceRing T) + (p + r : ℕ) =
        (ringKrullDim (XYIncidenceRing T) + p) + r := by
      simp [Nat.cast_add, add_assoc]
    _ = (ringKrullDim (EYIncidenceRing T) + q) + r :=
      congrArg (fun d : WithBot ENat ↦ d + (r : WithBot ENat)) h
    _ = ringKrullDim (EYIncidenceRing T) + (q + r : ℕ) := by
      simp [Nat.cast_add, add_assoc]

                                                                                  
                                 
theorem trilinear_codim_incidence_swap_p_zero {q r : ℕ}
    (T : Fin 0 → Fin q → Fin r → K) :
    ringKrullDim (XYIncidenceRing T) + ringKrullDim (EYAmbientRing K 0 r) =
      ringKrullDim (EYIncidenceRing T) + ringKrullDim (XYAmbientRing K q r) :=
  trilinear_codim_incidence_swap T

                                
theorem trilinear_codim_incidence_swap_q_zero {p r : ℕ}
    (T : Fin p → Fin 0 → Fin r → K) :
    ringKrullDim (XYIncidenceRing T) + ringKrullDim (EYAmbientRing K p r) =
      ringKrullDim (EYIncidenceRing T) + ringKrullDim (XYAmbientRing K 0 r) :=
  trilinear_codim_incidence_swap T

                                
theorem trilinear_codim_incidence_swap_r_zero {p q : ℕ}
    (T : Fin p → Fin q → Fin 0 → K) :
    ringKrullDim (XYIncidenceRing T) + ringKrullDim (EYAmbientRing K p 0) =
      ringKrullDim (EYIncidenceRing T) + ringKrullDim (XYAmbientRing K q 0) :=
  trilinear_codim_incidence_swap T

section CoordinateFree

variable {E : Type v} {X : Type w} {Y : Type z}
variable [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

                                                                                       
                                           
def finBasisTensor (τ : E →ₗ[K] X →ₗ[K] Module.Dual K Y) :
    Fin (Module.finrank K E) → Fin (Module.finrank K X) →
      Fin (Module.finrank K Y) → K :=
  fun i j a ↦
    τ ((Module.finBasis K E) i) ((Module.finBasis K X) j) ((Module.finBasis K Y) a)

                                                                                               
theorem trilinearEval_finBasisTensor (τ : E →ₗ[K] X →ₗ[K] Module.Dual K Y)
    (e : E) (x : X) (y : Y) :
    trilinearEval (finBasisTensor τ)
        ((Module.finBasis K E).equivFun e)
        ((Module.finBasis K X).equivFun x)
        ((Module.finBasis K Y).equivFun y) =
      τ e x y := by
  let bE : Module.Basis (Fin (Module.finrank K E)) K E := Module.finBasis K E
  let bX : Module.Basis (Fin (Module.finrank K X)) K X := Module.finBasis K X
  let bY : Module.Basis (Fin (Module.finrank K Y)) K Y := Module.finBasis K Y
  calc
    trilinearEval (finBasisTensor τ) (bE.equivFun e) (bX.equivFun x) (bY.equivFun y) =
        ∑ i, bE.equivFun e i *
          ∑ j, (∑ a, τ (bE i) (bX j) (bY a) * bY.equivFun y a) *
            bX.equivFun x j := by
      simp [trilinearEval, finBasisTensor, matrixAtParameter, Matrix.mulVec, dotProduct,
        bE, bX, bY]
    _ = τ (∑ i, bE.equivFun e i • bE i)
        (∑ j, bX.equivFun x j • bX j)
        (∑ a, bY.equivFun y a • bY a) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      have sum_reverse {n₁ n₂ n₃ : ℕ} (f : Fin n₁ → Fin n₂ → Fin n₃ → K) :
          (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ j, ∑ i, f i j a := by
        calc
          (∑ i, ∑ j, ∑ a, f i j a) = ∑ j, ∑ i, ∑ a, f i j a :=
            Finset.sum_comm
          _ = ∑ j, ∑ a, ∑ i, f i j a := by
            apply Finset.sum_congr rfl
            intro j _
            exact Finset.sum_comm
          _ = ∑ a, ∑ j, ∑ i, f i j a := Finset.sum_comm
      rw [sum_reverse]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = τ e x y := by
      rw [bE.sum_equivFun, bX.sum_equivFun, bY.sum_equivFun]

                                                                                      
theorem mem_XYIncidenceZeroLocus_finBasis_iff
    (τ : E →ₗ[K] X →ₗ[K] Module.Dual K Y) (x : X) (y : Y) :
    ((Module.finBasis K X).equivFun x, (Module.finBasis K Y).equivFun y) ∈
        XYIncidenceZeroLocus (finBasisTensor τ) ↔
      ∀ e : E, τ e x y = 0 := by
  rw [mem_XYIncidenceZeroLocus_iff_forall_e]
  constructor
  · intro h e
    rw [← trilinearEval_finBasisTensor τ e x y]
    exact h ((Module.finBasis K E).equivFun e)
  · intro h ec
    let e := (Module.finBasis K E).equivFun.symm ec
    have he : (Module.finBasis K E).equivFun e = ec :=
      (Module.finBasis K E).equivFun.apply_symm_apply ec
    rw [← he, trilinearEval_finBasisTensor]
    exact h e

                                                                                      
theorem mem_EYIncidenceZeroLocus_finBasis_iff
    (τ : E →ₗ[K] X →ₗ[K] Module.Dual K Y) (e : E) (y : Y) :
    ((Module.finBasis K E).equivFun e, (Module.finBasis K Y).equivFun y) ∈
        EYIncidenceZeroLocus (finBasisTensor τ) ↔
      ∀ x : X, τ e x y = 0 := by
  rw [mem_EYIncidenceZeroLocus_iff_forall_x]
  constructor
  · intro h x
    rw [← trilinearEval_finBasisTensor τ e x y]
    exact h ((Module.finBasis K X).equivFun x)
  · intro h xc
    let x := (Module.finBasis K X).equivFun.symm xc
    have hx : (Module.finBasis K X).equivFun x = xc :=
      (Module.finBasis K X).equivFun.apply_symm_apply xc
    rw [← hx, trilinearEval_finBasisTensor]
    exact h x

                                                                                      
                                                                               
theorem finiteDimensional_trilinear_codim_incidence_swap
    (τ : E →ₗ[K] X →ₗ[K] Module.Dual K Y) :
    ringKrullDim (XYIncidenceRing (finBasisTensor τ)) +
        ringKrullDim (EYAmbientRing K (Module.finrank K E) (Module.finrank K Y)) =
      ringKrullDim (EYIncidenceRing (finBasisTensor τ)) +
        ringKrullDim (XYAmbientRing K (Module.finrank K X) (Module.finrank K Y)) :=
  trilinear_codim_incidence_swap (finBasisTensor τ)

end CoordinateFree

end

end MatrixSubspace.Geometry.TrilinearIncidenceExchange
