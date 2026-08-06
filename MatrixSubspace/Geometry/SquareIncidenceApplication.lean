import MatrixSubspace.Geometry.AffineIdealHomogeneousVertexBridge
import MatrixSubspace.Geometry.SquareIncidenceVertexBridge

set_option autoImplicit false

   
                                                       

                                                                                      
                                                                                           
                                                
  

namespace MatrixSubspace.Geometry.SquareIncidenceApplication

open MatrixSubspace.Geometry.SquareIncidenceDimension
open MatrixSubspace.Geometry.SquareIncidenceVertexBridge

universe u v

variable {K : Type u} {ι : Type v}
variable [Field K] [Fintype ι] [DecidableEq ι]

attribute [local instance] MvPolynomial.gradedAlgebra

                                                                                           
def tensorOfFamily (A : ι → Matrix ι ι K) : ι → ι → ι → K :=
  fun i j a => A j i a

@[simp]
theorem tensorOfFamily_apply (A : ι → Matrix ι ι K) (i j a : ι) :
    tensorOfFamily A i j a = A j i a := rfl

                                                                                                
theorem leftEquation_tensorOfFamily_eq_bilinearPolynomial
    (A : ι → Matrix ι ι K) (j : ι) :
    leftEquation (tensorOfFamily A) j = bilinearPolynomial (A j) := by
  classical
  rw [leftEquation, bilinearPolynomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [parameterLinearForm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [tensorOfFamily_apply]
  ring

                                                                                                  
theorem leftIdeal_tensorOfFamily_eq_affineIncidenceIdeal
    (A : ι → Matrix ι ι K) :
    leftIdeal (tensorOfFamily A) = affineIncidenceIdeal A := by
  unfold leftIdeal affineIncidenceIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, (leftEquation_tensorOfFamily_eq_bilinearPolynomial A j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, leftEquation_tensorOfFamily_eq_bilinearPolynomial A j⟩

                                                              
noncomputable def leftTensorEquivAffineRing (A : ι → Matrix ι ι K) :
    LeftRing (tensorOfFamily A) ≃+*
      (MvPolynomial (BiconeIndex ι) K ⧸ affineIncidenceIdeal A) :=
  (Ideal.quotientEquivAlgOfEq K
    (leftIdeal_tensorOfFamily_eq_affineIncidenceIdeal A)).toRingEquiv

                                                                    
theorem family_bilinearPolynomial_isHomogeneous
    (A : ι → Matrix ι ι K) (a : ι) :
    (bilinearPolynomial (A a)).IsHomogeneous 2 := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa only [zero_add, one_add_one_eq_two] using
    ((MvPolynomial.isHomogeneous_C (σ := BiconeIndex ι) (A a i j)).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inl i))).mul
      (MvPolynomial.isHomogeneous_X K (Sum.inr j))

                                                        
theorem family_affineIncidenceIdeal_isHomogeneous
    (A : ι → Matrix ι ι K) :
    (affineIncidenceIdeal A).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (BiconeIndex ι) K) := by
  rw [affineIncidenceIdeal]
  apply Ideal.homogeneous_span
  rintro _ ⟨a, rfl⟩
  exact ⟨2, family_bilinearPolynomial_isHomogeneous A a⟩

                                                                       
theorem family_affineIncidenceIdeal_le_affineVertexIdeal
    (A : ι → Matrix ι ι K) :
    affineIncidenceIdeal A ≤ affineVertexIdeal (K := K) (ι := ι) := by
  rw [affineIncidenceIdeal, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  rw [affineVertexIdeal]
  change bilinearPolynomial (A a) ∈
    MvPolynomial.vanishingIdeal K
      ({affineVertex (K := K) (ι := ι)} : Set (BiconeIndex ι → K))
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  change MvPolynomial.eval (affineVertex (K := K) (ι := ι))
    (bilinearPolynomial (A a)) = 0
  rw [eval_bilinearPolynomial]
  change dotProduct (0 : ι → K) (Matrix.mulVec (A a) (0 : ι → K)) = 0
  simp

                                                                                  
noncomputable def familyAffineIdealAtVertex (A : ι → Matrix ι ι K) :
    AffineIdealAtVertex (K := K) (ι := ι) where
  ideal := affineIncidenceIdeal A
  le_vertex := family_affineIncidenceIdeal_le_affineVertexIdeal A

                                                                                   
                         
theorem familyAffineVertexLocal_ringKrullDim_eq_leftRing
    (A : ι → Matrix ι ι K) :
    ringKrullDim (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) =
      ringKrullDim (LeftRing (tensorOfFamily A)) := by
  calc
    ringKrullDim (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) =
        ringKrullDim
          (MvPolynomial (BiconeIndex ι) K ⧸ affineIncidenceIdeal A) :=
      affineIdealVertexLocal_ringKrullDim_eq_global
        (familyAffineIdealAtVertex A)
        (family_affineIncidenceIdeal_isHomogeneous A)
    _ = ringKrullDim (LeftRing (tensorOfFamily A)) :=
      (ringKrullDim_eq_of_ringEquiv (leftTensorEquivAffineRing A)).symm

                                                                                            
                                                                                       
theorem familyAffineVertexLocal_ringKrullDim_eq_rightRing_of_rankStrata
    (A : ι → Matrix ι ι K)
    (hT : ringKrullDim (RightRing (tensorOfFamily A)) =
      expectedIncidenceDimension (tensorOfFamily A))
    (hTt : ringKrullDim (RightRing (transposeTensor (tensorOfFamily A))) =
      expectedIncidenceDimension (transposeTensor (tensorOfFamily A))) :
    ringKrullDim (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) =
      ringKrullDim (RightRing (tensorOfFamily A)) := by
  rw [familyAffineVertexLocal_ringKrullDim_eq_leftRing]
  exact (global_square_incidence_dimension_eq_of_principles
    (tensorOfFamily A)
    ⟨hT, rightVertex_height_eq_global (tensorOfFamily A)⟩
    ⟨hTt, rightVertex_height_eq_global
      (transposeTensor (tensorOfFamily A))⟩).symm

end MatrixSubspace.Geometry.SquareIncidenceApplication
