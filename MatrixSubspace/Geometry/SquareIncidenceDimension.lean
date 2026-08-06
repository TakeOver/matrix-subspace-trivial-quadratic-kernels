import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

   
                                   

                                                                                
                                                                          
                                                                      
                                                                            
                                                                           
                                                                   
  

open scoped BigOperators

namespace MatrixSubspace.Geometry.SquareIncidenceDimension

noncomputable section

universe u v w

variable {K : Type u} {ι : Type v} {κ : Type w}

                                                           
abbrev ParameterRing (K : Type u) [CommSemiring K] (κ : Type w) := MvPolynomial κ K

                                                                             
                                                                          
                            
abbrev AmbientRing (K : Type u) [CommSemiring K] (ι : Type v) (κ : Type w) :=
  MvPolynomial (ι ⊕ κ) K

                                                                       
def transposeTensor (T : ι → ι → κ → K) : ι → ι → κ → K :=
  fun i j a ↦ T j i a

@[simp]
theorem transposeTensor_apply (T : ι → ι → κ → K) (i j : ι) (a : κ) :
    transposeTensor T i j a = T j i a :=
  rfl

@[simp]
theorem transposeTensor_transpose (T : ι → ι → κ → K) :
    transposeTensor (transposeTensor T) = T := by
  funext i j a
  rfl

section Encoding

variable [Field K] [Fintype ι] [Fintype κ]

                                                                            
                             
def parameterLinearForm (T : ι → ι → κ → K) (i j : ι) : AmbientRing K ι κ :=
  ∑ a : κ, MvPolynomial.C (T i j a) * MvPolynomial.X (Sum.inr a)

                                        
def rightEquation (T : ι → ι → κ → K) (i : ι) : AmbientRing K ι κ :=
  ∑ j : ι, parameterLinearForm T i j * MvPolynomial.X (Sum.inl j)

                                         
def leftEquation (T : ι → ι → κ → K) (j : ι) : AmbientRing K ι κ :=
  ∑ i : ι, parameterLinearForm T i j * MvPolynomial.X (Sum.inl i)

                                                          
def rightIdeal (T : ι → ι → κ → K) : Ideal (AmbientRing K ι κ) :=
  Ideal.span (Set.range (rightEquation T))

                                                           
def leftIdeal (T : ι → ι → κ → K) : Ideal (AmbientRing K ι κ) :=
  Ideal.span (Set.range (leftEquation T))

                                                  
abbrev RightRing (T : ι → ι → κ → K) := AmbientRing K ι κ ⧸ rightIdeal T

                                                 
abbrev LeftRing (T : ι → ι → κ → K) := AmbientRing K ι κ ⧸ leftIdeal T

                                                         
def pointAssignment (z : ι → K) (y : κ → K) : ι ⊕ κ → K
  | Sum.inl i => z i
  | Sum.inr a => y a

omit [Fintype ι] in
theorem eval_parameterLinearForm (T : ι → ι → κ → K) (z : ι → K) (y : κ → K)
    (i j : ι) :
    MvPolynomial.eval₂Hom (RingHom.id K) (pointAssignment z y)
        (parameterLinearForm T i j) =
      ∑ a : κ, T i j a * y a := by
  simp [parameterLinearForm, pointAssignment]

theorem eval_rightEquation (T : ι → ι → κ → K) (z : ι → K) (y : κ → K) (i : ι) :
    MvPolynomial.eval₂Hom (RingHom.id K) (pointAssignment z y) (rightEquation T i) =
      ∑ j : ι, (∑ a : κ, T i j a * y a) * z j := by
  simp [rightEquation, parameterLinearForm, pointAssignment]

theorem eval_leftEquation (T : ι → ι → κ → K) (z : ι → K) (y : κ → K) (j : ι) :
    MvPolynomial.eval₂Hom (RingHom.id K) (pointAssignment z y) (leftEquation T j) =
      ∑ i : ι, (∑ a : κ, T i j a * y a) * z i := by
  simp [leftEquation, parameterLinearForm, pointAssignment]

omit [Fintype ι] in
theorem parameterLinearForm_isHomogeneous (T : ι → ι → κ → K) (i j : ι) :
    MvPolynomial.IsHomogeneous (parameterLinearForm T i j) 1 := by
  classical
  unfold parameterLinearForm
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  exact (MvPolynomial.isHomogeneous_X K (Sum.inr a)).C_mul _

theorem rightEquation_isHomogeneous (T : ι → ι → κ → K) (i : ι) :
    MvPolynomial.IsHomogeneous (rightEquation T i) 2 := by
  classical
  unfold rightEquation
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (parameterLinearForm_isHomogeneous T i j).mul
    (MvPolynomial.isHomogeneous_X K (Sum.inl j))

theorem leftEquation_isHomogeneous (T : ι → ι → κ → K) (j : ι) :
    MvPolynomial.IsHomogeneous (leftEquation T j) 2 := by
  classical
  unfold leftEquation
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  simpa using (parameterLinearForm_isHomogeneous T i j).mul
    (MvPolynomial.isHomogeneous_X K (Sum.inl i))

theorem leftEquation_eq_rightEquation_transpose (T : ι → ι → κ → K) (j : ι) :
    leftEquation T j = rightEquation (transposeTensor T) j := by
  simp [leftEquation, rightEquation, parameterLinearForm, transposeTensor]

theorem rightIdeal_transpose (T : ι → ι → κ → K) :
    rightIdeal (transposeTensor T) = leftIdeal T := by
  unfold rightIdeal leftIdeal
  congr 2

                                                                            
                                    
def rightTransposeEquivLeft (T : ι → ι → κ → K) :
    RightRing (transposeTensor T) ≃+* LeftRing T :=
  (Ideal.quotientEquivAlgOfEq K (rightIdeal_transpose T)).toRingEquiv

theorem right_transpose_ringKrullDim_eq_left (T : ι → ι → κ → K) :
    ringKrullDim (RightRing (transposeTensor T)) = ringKrullDim (LeftRing T) :=
  ringKrullDim_eq_of_ringEquiv (rightTransposeEquivLeft T)

                                                                           
@[simp]
theorem rightIdeal_zero :
    rightIdeal (fun (_ _ : ι) (_ : κ) ↦ (0 : K)) = ⊥ := by
  simp [rightIdeal, rightEquation, parameterLinearForm]

                                                                          
@[simp]
theorem leftIdeal_zero :
    leftIdeal (fun (_ _ : ι) (_ : κ) ↦ (0 : K)) = ⊥ := by
  simp [leftIdeal, leftEquation, parameterLinearForm]

end Encoding

section OriginAndFiniteness

variable [Field K] [Fintype ι] [Fintype κ]

                                            
def originHom : AmbientRing K ι κ →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun _ ↦ 0)

omit [Fintype ι] [Fintype κ] in
theorem originHom_surjective : Function.Surjective (originHom (K := K) (ι := ι) (κ := κ)) := by
  intro c
  refine ⟨MvPolynomial.C c, ?_⟩
  simp [originHom]

theorem rightEquation_origin (T : ι → ι → κ → K) (i : ι) :
    originHom (K := K) (ι := ι) (κ := κ) (rightEquation T i) = 0 := by
  simp [originHom, rightEquation, parameterLinearForm]

theorem leftEquation_origin (T : ι → ι → κ → K) (j : ι) :
    originHom (K := K) (ι := ι) (κ := κ) (leftEquation T j) = 0 := by
  simp [originHom, leftEquation, parameterLinearForm]

theorem rightIdeal_le_originKer (T : ι → ι → κ → K) :
    rightIdeal T ≤ RingHom.ker (originHom (K := K) (ι := ι) (κ := κ)) := by
  rw [rightIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simpa [RingHom.mem_ker] using rightEquation_origin T i

theorem leftIdeal_le_originKer (T : ι → ι → κ → K) :
    leftIdeal T ≤ RingHom.ker (originHom (K := K) (ι := ι) (κ := κ)) := by
  rw [leftIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  simpa [RingHom.mem_ker] using leftEquation_origin T j

theorem rightIdeal_ne_top (T : ι → ι → κ → K) : rightIdeal T ≠ ⊤ :=
  ne_top_of_le_ne_top (RingHom.ker_ne_top (originHom (K := K) (ι := ι) (κ := κ)))
    (rightIdeal_le_originKer T)

theorem leftIdeal_ne_top (T : ι → ι → κ → K) : leftIdeal T ≠ ⊤ :=
  ne_top_of_le_ne_top (RingHom.ker_ne_top (originHom (K := K) (ι := ι) (κ := κ)))
    (leftIdeal_le_originKer T)

instance rightRing_nontrivial (T : ι → ι → κ → K) : Nontrivial (RightRing T) :=
  Ideal.Quotient.nontrivial_iff.mpr (rightIdeal_ne_top T)

instance leftRing_nontrivial (T : ι → ι → κ → K) : Nontrivial (LeftRing T) :=
  Ideal.Quotient.nontrivial_iff.mpr (leftIdeal_ne_top T)

instance ambient_isNoetherianRing : IsNoetherianRing (AmbientRing K ι κ) := by
  infer_instance

instance rightRing_isNoetherianRing (T : ι → ι → κ → K) : IsNoetherianRing (RightRing T) := by
  infer_instance

instance leftRing_isNoetherianRing (T : ι → ι → κ → K) : IsNoetherianRing (LeftRing T) := by
  infer_instance

theorem rightIdeal_fg (T : ι → ι → κ → K) : (rightIdeal T).FG := by
  exact Ideal.fg_of_isNoetherianRing _

theorem leftIdeal_fg (T : ι → ι → κ → K) : (leftIdeal T).FG := by
  exact Ideal.fg_of_isNoetherianRing _

theorem ambient_ringKrullDim :
    ringKrullDim (AmbientRing K ι κ) = Nat.card ι + Nat.card κ := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem right_ringKrullDim_le_ambient (T : ι → ι → κ → K) :
    ringKrullDim (RightRing T) ≤ ringKrullDim (AmbientRing K ι κ) :=
  ringKrullDim_quotient_le (rightIdeal T)

theorem left_ringKrullDim_le_ambient (T : ι → ι → κ → K) :
    ringKrullDim (LeftRing T) ≤ ringKrullDim (AmbientRing K ι κ) :=
  ringKrullDim_quotient_le (leftIdeal T)

theorem right_ringKrullDim_ne_top (T : ι → ι → κ → K) :
    ringKrullDim (RightRing T) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ringKrullDim (AmbientRing K ι κ))
  · rw [ambient_ringKrullDim]
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_top]
    intro h
    exact (WithTop.add_ne_top.mpr
      ⟨ENat.coe_ne_top (Nat.card ι), ENat.coe_ne_top (Nat.card κ)⟩) (WithBot.coe_eq_coe.mp h)
  · exact right_ringKrullDim_le_ambient T

theorem left_ringKrullDim_ne_top (T : ι → ι → κ → K) :
    ringKrullDim (LeftRing T) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ringKrullDim (AmbientRing K ι κ))
  · rw [ambient_ringKrullDim]
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_top]
    intro h
    exact (WithTop.add_ne_top.mpr
      ⟨ENat.coe_ne_top (Nat.card ι), ENat.coe_ne_top (Nat.card κ)⟩) (WithBot.coe_eq_coe.mp h)
  · exact left_ringKrullDim_le_ambient T

theorem right_ringKrullDim_ne_bot (T : ι → ι → κ → K) :
    ringKrullDim (RightRing T) ≠ ⊥ := by
  intro h
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (RightRing T) :=
    ringKrullDim_nonneg_of_nontrivial
  rw [h] at hnonneg
  have : ¬ (0 : WithBot ℕ∞) ≤ ⊥ := by simp
  exact this hnonneg

theorem left_ringKrullDim_ne_bot (T : ι → ι → κ → K) :
    ringKrullDim (LeftRing T) ≠ ⊥ := by
  intro h
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (LeftRing T) :=
    ringKrullDim_nonneg_of_nontrivial
  rw [h] at hnonneg
  have : ¬ (0 : WithBot ℕ∞) ≤ ⊥ := by simp
  exact this hnonneg

instance right_finiteRingKrullDim (T : ι → ι → κ → K) : FiniteRingKrullDim (RightRing T) :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨right_ringKrullDim_ne_bot T, right_ringKrullDim_ne_top T⟩

instance left_finiteRingKrullDim (T : ι → ι → κ → K) : FiniteRingKrullDim (LeftRing T) :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨left_ringKrullDim_ne_bot T, left_ringKrullDim_ne_top T⟩

                                                                   
def rightOriginHom (T : ι → ι → κ → K) : RightRing T →+* K :=
  Ideal.Quotient.lift (rightIdeal T) (originHom (K := K) (ι := ι) (κ := κ))
    (fun _ hf ↦ rightIdeal_le_originKer T hf)

                                                                  
def leftOriginHom (T : ι → ι → κ → K) : LeftRing T →+* K :=
  Ideal.Quotient.lift (leftIdeal T) (originHom (K := K) (ι := ι) (κ := κ))
    (fun _ hf ↦ leftIdeal_le_originKer T hf)

theorem rightOriginHom_surjective (T : ι → ι → κ → K) :
    Function.Surjective (rightOriginHom T) := by
  intro c
  refine ⟨Ideal.Quotient.mk (rightIdeal T) (MvPolynomial.C c), ?_⟩
  simp [rightOriginHom, originHom]

theorem leftOriginHom_surjective (T : ι → ι → κ → K) :
    Function.Surjective (leftOriginHom T) := by
  intro c
  refine ⟨Ideal.Quotient.mk (leftIdeal T) (MvPolynomial.C c), ?_⟩
  simp [leftOriginHom, originHom]

                                                          
def rightVertexIdeal (T : ι → ι → κ → K) : Ideal (RightRing T) :=
  RingHom.ker (rightOriginHom T)

                                                         
def leftVertexIdeal (T : ι → ι → κ → K) : Ideal (LeftRing T) :=
  RingHom.ker (leftOriginHom T)

theorem rightVertexIdeal_isMaximal (T : ι → ι → κ → K) :
    (rightVertexIdeal T).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (rightOriginHom T) (rightOriginHom_surjective T)

theorem leftVertexIdeal_isMaximal (T : ι → ι → κ → K) :
    (leftVertexIdeal T).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (leftOriginHom T) (leftOriginHom_surjective T)

instance rightVertexIdeal_isPrime (T : ι → ι → κ → K) : (rightVertexIdeal T).IsPrime :=
  (rightVertexIdeal_isMaximal T).isPrime

instance leftVertexIdeal_isPrime (T : ι → ι → κ → K) : (leftVertexIdeal T).IsPrime :=
  (leftVertexIdeal_isMaximal T).isPrime

                                                      
abbrev RightVertexLocalRing (T : ι → ι → κ → K) := Localization.AtPrime (rightVertexIdeal T)

                                                     
abbrev LeftVertexLocalRing (T : ι → ι → κ → K) := Localization.AtPrime (leftVertexIdeal T)

theorem rightVertexLocal_ringKrullDim (T : ι → ι → κ → K) :
    ringKrullDim (RightVertexLocalRing T) = (rightVertexIdeal T).height :=
  IsLocalization.AtPrime.ringKrullDim_eq_height (rightVertexIdeal T) (RightVertexLocalRing T)

theorem leftVertexLocal_ringKrullDim (T : ι → ι → κ → K) :
    ringKrullDim (LeftVertexLocalRing T) = (leftVertexIdeal T).height :=
  IsLocalization.AtPrime.ringKrullDim_eq_height (leftVertexIdeal T) (LeftVertexLocalRing T)

theorem rightTransposeEquivLeft_origin (T : ι → ι → κ → K) :
    (leftOriginHom T).comp (rightTransposeEquivLeft T).toRingHom =
      rightOriginHom (transposeTensor T) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro f
  change leftOriginHom T
      (rightTransposeEquivLeft T (Ideal.Quotient.mk (rightIdeal (transposeTensor T)) f)) =
    rightOriginHom (transposeTensor T)
      (Ideal.Quotient.mk (rightIdeal (transposeTensor T)) f)
  rw [show rightTransposeEquivLeft T
      (Ideal.Quotient.mk (rightIdeal (transposeTensor T)) f) =
      Ideal.Quotient.mk (leftIdeal T) f by
    exact Ideal.quotientEquivAlgOfEq_mk K (rightIdeal_transpose T) _]
  rfl

theorem rightVertexIdeal_transpose (T : ι → ι → κ → K) :
    rightVertexIdeal (transposeTensor T) =
      (leftVertexIdeal T).comap (rightTransposeEquivLeft T) := by
  ext z
  change rightOriginHom (transposeTensor T) z = 0 ↔
    leftOriginHom T ((rightTransposeEquivLeft T).toRingHom z) = 0
  have hz := DFunLike.congr_fun (rightTransposeEquivLeft_origin T) z
  simp only [RingHom.comp_apply] at hz
  rw [hz]

                                                                     
                        
def rightTransposeLocalEquivLeft (T : ι → ι → κ → K) :
    RightVertexLocalRing (transposeTensor T) ≃+* LeftVertexLocalRing T :=
  Localization.localRingEquiv (rightVertexIdeal (transposeTensor T)) (leftVertexIdeal T)
    (rightTransposeEquivLeft T) (rightVertexIdeal_transpose T)

theorem right_transpose_local_ringKrullDim_eq_left (T : ι → ι → κ → K) :
    ringKrullDim (RightVertexLocalRing (transposeTensor T)) =
      ringKrullDim (LeftVertexLocalRing T) :=
  ringKrullDim_eq_of_ringEquiv (rightTransposeLocalEquivLeft T)

end OriginAndFiniteness

section MinorsAndReduction

variable [Field K] [Fintype ι] [Fintype κ]

                                               
def parameterMatrix (T : ι → ι → κ → K) : Matrix ι ι (ParameterRing K κ) :=
  fun i j ↦ ∑ a : κ, MvPolynomial.C (T i j a) * MvPolynomial.X a

omit [Fintype ι] in
theorem parameterMatrix_transpose (T : ι → ι → κ → K) :
    parameterMatrix (transposeTensor T) = (parameterMatrix T).transpose := by
  ext i j
  simp [parameterMatrix, transposeTensor]

                                                                              
                                                                          
                                                             
def minorGenerator (T : ι → ι → κ → K) (r : ℕ)
    (rc : (Fin r → ι) × (Fin r → ι)) : ParameterRing K κ :=
  ((parameterMatrix T).submatrix rc.1 rc.2).det

                                                               
def minorIdeal (T : ι → ι → κ → K) (r : ℕ) : Ideal (ParameterRing K κ) :=
  Ideal.span (Set.range (minorGenerator T r))

omit [Fintype ι] in
theorem minorGenerator_transpose (T : ι → ι → κ → K) (r : ℕ)
    (rc : (Fin r → ι) × (Fin r → ι)) :
    minorGenerator (transposeTensor T) r rc = minorGenerator T r (rc.2, rc.1) := by
  classical
  unfold minorGenerator
  rw [parameterMatrix_transpose, ← Matrix.transpose_submatrix, Matrix.det_transpose]

omit [Fintype ι] in
                                                                             
theorem minorIdeal_transpose (T : ι → ι → κ → K) (r : ℕ) :
    minorIdeal (transposeTensor T) r = minorIdeal T r := by
  unfold minorIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨rc, rfl⟩
    refine ⟨(rc.2, rc.1), ?_⟩
    exact (minorGenerator_transpose T r rc).symm
  · rintro ⟨rc, rfl⟩
    refine ⟨(rc.2, rc.1), ?_⟩
    simpa using minorGenerator_transpose T r (rc.2, rc.1)

                                                                      

                                                                          
                                                                             
                                                                          
                                                          
def expectedIncidenceDimension (T : ι → ι → κ → K) : WithBot ℕ∞ :=
  ⨆ r : Fin (Fintype.card ι + 1),
    ringKrullDim (ParameterRing K κ ⧸ minorIdeal T (r.1 + 1)) +
      ((Fintype.card ι - r.1 : ℕ) : WithBot ℕ∞)

theorem expectedIncidenceDimension_transpose (T : ι → ι → κ → K) :
    expectedIncidenceDimension (transposeTensor T) = expectedIncidenceDimension T := by
  unfold expectedIncidenceDimension
  apply iSup_congr
  intro r
  rw [minorIdeal_transpose]

                                                                          
                                                                        
                                                                              
                                                                          
                                               
def RankStratumVertexPrinciple (T : ι → ι → κ → K) : Prop :=
  ringKrullDim (RightRing T) = expectedIncidenceDimension T ∧
    ((rightVertexIdeal T).height : WithBot ℕ∞) = ringKrullDim (RightRing T)

theorem right_ringKrullDim_eq_transpose_of_principles (T : ι → ι → κ → K)
    (hT : RankStratumVertexPrinciple T)
    (hTt : RankStratumVertexPrinciple (transposeTensor T)) :
    ringKrullDim (RightRing T) = ringKrullDim (RightRing (transposeTensor T)) := by
  rw [hT.1, hTt.1, expectedIncidenceDimension_transpose]

                                                                         
                                                           
theorem global_square_incidence_dimension_eq_of_principles (T : ι → ι → κ → K)
    (hT : RankStratumVertexPrinciple T)
    (hTt : RankStratumVertexPrinciple (transposeTensor T)) :
    ringKrullDim (RightRing T) = ringKrullDim (LeftRing T) := by
  calc
    ringKrullDim (RightRing T) = ringKrullDim (RightRing (transposeTensor T)) :=
      right_ringKrullDim_eq_transpose_of_principles T hT hTt
    _ = ringKrullDim (LeftRing T) := right_transpose_ringKrullDim_eq_left T

                                                                              
theorem local_square_incidence_dimension_eq_of_principles (T : ι → ι → κ → K)
    (hT : RankStratumVertexPrinciple T)
    (hTt : RankStratumVertexPrinciple (transposeTensor T)) :
    ringKrullDim (RightVertexLocalRing T) = ringKrullDim (LeftVertexLocalRing T) := by
  calc
    ringKrullDim (RightVertexLocalRing T) =
        ((rightVertexIdeal T).height : WithBot ℕ∞) := rightVertexLocal_ringKrullDim T
    _ = ringKrullDim (RightRing T) := hT.2
    _ = ringKrullDim (RightRing (transposeTensor T)) :=
      right_ringKrullDim_eq_transpose_of_principles T hT hTt
    _ = ((rightVertexIdeal (transposeTensor T)).height : WithBot ℕ∞) := hTt.2.symm
    _ = ringKrullDim (RightVertexLocalRing (transposeTensor T)) :=
      (rightVertexLocal_ringKrullDim (transposeTensor T)).symm
    _ = ringKrullDim (LeftVertexLocalRing T) :=
      right_transpose_local_ringKrullDim_eq_left T

end MinorsAndReduction

end

end MatrixSubspace.Geometry.SquareIncidenceDimension
