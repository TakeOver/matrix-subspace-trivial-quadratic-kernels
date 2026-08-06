import MatrixSubspace.Geometry.HomogeneousVertexDimension
import MatrixSubspace.Geometry.SquareIncidenceDimension

set_option autoImplicit false

   
                                                         

                                                         
                                                                                         
                                   
  

namespace MatrixSubspace.Geometry.SquareIncidenceVertexBridge

open MatrixSubspace.HomogeneousVertexDimension
open MatrixSubspace.Geometry.SquareIncidenceDimension

universe u v w

variable {K : Type u} {ι : Type v} {κ : Type w}
variable [Field K] [Fintype ι] [Fintype κ]

attribute [local instance] MvPolynomial.gradedAlgebra

                                                                                    
theorem rightIdeal_isHomogeneous (T : ι → ι → κ → K) :
    (rightIdeal T).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (ι ⊕ κ) K) := by
  classical
  apply Ideal.homogeneous_span
  rintro p ⟨i, rfl⟩
  exact ⟨2, rightEquation_isHomogeneous T i⟩

                                                                                    
                                                                   
theorem rightVertexIdeal_eq_quotientVertexIdeal (T : ι → ι → κ → K) :
    rightVertexIdeal T = quotientVertexIdeal (rightIdeal T) := by
  classical
  have hI := rightIdeal_isHomogeneous T
  have hproper := rightIdeal_ne_top T
  apply Eq.symm
  apply (quotientVertexIdeal_isMaximal hI hproper).eq_of_le
    (rightVertexIdeal_isMaximal T).ne_top
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change rightOriginHom T (Ideal.Quotient.mk (rightIdeal T) p) = 0
  change originHom (K := K) (ι := ι) (κ := κ) p = 0
  have hcoeff : MvPolynomial.constantCoeff p = 0 := by
    rw [vertexIdeal_eq_ker_constantCoeff] at hp
    exact hp
  simpa [originHom, MvPolynomial.eval₂Hom_zero'] using hcoeff

                                                                                            
                  
theorem rightVertexLocal_ringKrullDim_eq_global (T : ι → ι → κ → K) :
    ringKrullDim (RightVertexLocalRing T) = ringKrullDim (RightRing T) := by
  classical
  have hI := rightIdeal_isHomogeneous T
  have hproper := rightIdeal_ne_top T
  letI : (quotientVertexIdeal (rightIdeal T)).IsPrime :=
    quotientVertexIdeal_isPrime hI hproper
  let e : RightVertexLocalRing T ≃+*
      Localization.AtPrime (quotientVertexIdeal (rightIdeal T)) :=
    Localization.localRingEquiv
      (rightVertexIdeal T)
      (quotientVertexIdeal (rightIdeal T))
      (RingEquiv.refl (RightRing T))
      (by
        change rightVertexIdeal T =
          (quotientVertexIdeal (rightIdeal T)).comap (RingHom.id (RightRing T))
        rw [Ideal.comap_id]
        exact rightVertexIdeal_eq_quotientVertexIdeal T)
  calc
    ringKrullDim (RightVertexLocalRing T) =
        ringKrullDim (Localization.AtPrime (quotientVertexIdeal (rightIdeal T))) :=
      ringKrullDim_eq_of_ringEquiv e
    _ = ringKrullDim (RightRing T) :=
      localizationAtVertex_ringKrullDim_eq_explicit hI hproper

                                                                          
theorem rightVertex_height_eq_global (T : ι → ι → κ → K) :
    ((rightVertexIdeal T).height : WithBot ℕ∞) = ringKrullDim (RightRing T) := by
  calc
    ((rightVertexIdeal T).height : WithBot ℕ∞) =
        ringKrullDim (RightVertexLocalRing T) :=
      (rightVertexLocal_ringKrullDim T).symm
    _ = ringKrullDim (RightRing T) := rightVertexLocal_ringKrullDim_eq_global T

                                                                                             
                                                             
theorem rankStratumVertexPrinciple_iff_rankStratum (T : ι → ι → κ → K) :
    RankStratumVertexPrinciple T ↔
      ringKrullDim (RightRing T) = expectedIncidenceDimension T := by
  unfold RankStratumVertexPrinciple
  exact and_iff_left (rightVertex_height_eq_global T)

end MatrixSubspace.Geometry.SquareIncidenceVertexBridge
