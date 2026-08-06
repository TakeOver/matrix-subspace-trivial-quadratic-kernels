import MatrixSubspace.Geometry.SquareIncidenceApplication
import MatrixSubspace.Geometry.SquareIncidenceRowQuotient
import MatrixSubspace.Geometry.SquareIncidenceSingularBound

set_option autoImplicit false

   
                                                                           

                                                                                          
                                                                                               
                                                                                 
  

namespace MatrixSubspace.Geometry.SquareIncidenceUnconditional

open MatrixSubspace.Geometry.SquareIncidenceDimension
open MatrixSubspace.Geometry.SquareIncidenceApplication
open MatrixSubspace.Geometry.SquareIncidenceRowQuotient
open MatrixSubspace.Geometry.SquareIncidenceSingularBound

universe u

variable {K : Type u} [Field K]

                                                                                           
                                                  
theorem right_ringKrullDim_eq_left {m : ℕ}
    (T : Fin m → Fin m → Fin m → K) :
    ringKrullDim (RightRing T) = ringKrullDim (LeftRing T) := by
  calc
    ringKrullDim (RightRing T) =
        ringKrullDim (RightRing (transposeTensor T)) :=
      right_ringKrullDim_eq_transposeTensor T
    _ = ringKrullDim (LeftRing T) :=
      right_transpose_ringKrullDim_eq_left T

                                                                                             
                             
theorem familyAffineVertexLocal_ringKrullDim_eq_rightRing {m : ℕ}
    (A : Fin m → Matrix (Fin m) (Fin m) K) :
    ringKrullDim (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) =
      ringKrullDim (RightRing (tensorOfFamily A)) := by
  calc
    ringKrullDim (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) =
        ringKrullDim (LeftRing (tensorOfFamily A)) :=
      MatrixSubspace.Geometry.SquareIncidenceApplication.familyAffineVertexLocal_ringKrullDim_eq_leftRing A
    _ = ringKrullDim (RightRing (tensorOfFamily A)) :=
      (right_ringKrullDim_eq_left (tensorOfFamily A)).symm

                                                                                               
                                                                     
theorem card_succ_le_family_rightRing_of_all_singular {m : ℕ} [Infinite K]
    (A : Fin m → Matrix (Fin m) (Fin m) K)
    (hsingular : ∀ t : Fin m → K, Matrix.det (∑ i : Fin m, t i • A i) = 0) :
    (m + 1 : WithBot ENat) ≤
      ringKrullDim (RightRing (tensorOfFamily A)) := by
  have hdet :
      (parameterMatrix (swapLastTensor (tensorOfFamily A))).det = 0 := by
    rw [parameterMatrix_swapLast_tensorOfFamily]
    exact (MatrixSubspace.universalDeterminant_eq_zero_iff A).2 hsingular
  calc
    (m + 1 : WithBot ENat) ≤
        ringKrullDim (RightRing (swapLastTensor (tensorOfFamily A))) :=
      card_succ_le_right_ringKrullDim_of_parameterMatrix_det_eq_zero
        (swapLastTensor (tensorOfFamily A)) hdet
    _ = ringKrullDim (RightRing (tensorOfFamily A)) :=
      (rightRing_ringKrullDim_eq_swapLastTensor (tensorOfFamily A)).symm

                                                                                         
                        
theorem card_succ_le_familyAffineVertexLocal_of_all_singular {m : ℕ} [Infinite K]
    (A : Fin m → Matrix (Fin m) (Fin m) K)
    (hsingular : ∀ t : Fin m → K, Matrix.det (∑ i : Fin m, t i • A i) = 0) :
    (m + 1 : WithBot ENat) ≤
      ringKrullDim (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) := by
  calc
    (m + 1 : WithBot ENat) ≤
        ringKrullDim (RightRing (tensorOfFamily A)) :=
      card_succ_le_family_rightRing_of_all_singular A hsingular
    _ = ringKrullDim
        (AffineIdealVertexLocalRing (familyAffineIdealAtVertex A)) :=
      (familyAffineVertexLocal_ringKrullDim_eq_rightRing A).symm

end MatrixSubspace.Geometry.SquareIncidenceUnconditional
