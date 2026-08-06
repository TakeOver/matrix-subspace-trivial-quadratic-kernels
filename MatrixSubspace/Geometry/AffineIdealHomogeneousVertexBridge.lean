import MatrixSubspace.Geometry.AffineIdealDiagonalHeight
import MatrixSubspace.Geometry.HomogeneousVertexDimension

set_option autoImplicit false

   
                                                                             

                                                                                              
                                                                                   
                      
  

namespace MatrixSubspace.Geometry

open MatrixSubspace.HomogeneousVertexDimension

universe u v

variable {K : Type u} [Field K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

attribute [local instance] MvPolynomial.gradedAlgebra

                                                                                                  
theorem affineVertexIdeal_eq_vertexIdeal :
    affineVertexIdeal (K := K) (ι := ι) =
      vertexIdeal (ι := BiconeIndex ι) (K := K) := by
  ext p
  rw [affineVertexIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff,
    mem_vertexIdeal_iff_coeff_zero]
  change MvPolynomial.eval (0 : BiconeIndex ι → K) p = 0 ↔ p.coeff 0 = 0
  rw [show MvPolynomial.eval (0 : BiconeIndex ι → K) p =
      MvPolynomial.constantCoeff p from
    DFunLike.congr_fun MvPolynomial.eval_zero p,
    MvPolynomial.constantCoeff_eq]

                                                                                                
theorem affineIdealVertexMod_eq_quotientVertexIdeal
    (D : AffineIdealAtVertex (K := K) (ι := ι)) :
    affineIdealVertexMod D = quotientVertexIdeal D.ideal := by
  rw [affineIdealVertexMod, quotientVertexIdeal, affineVertexIdeal_eq_vertexIdeal]

                                                                                            
                                                                   
theorem affineIdealVertexLocal_ringKrullDim_eq_global
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (hD : D.ideal.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (BiconeIndex ι) K)) :
    ringKrullDim (AffineIdealVertexLocalRing D) =
      ringKrullDim (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) := by
  classical
  have hproper : D.ideal ≠ ⊤ :=
    ne_top_of_le_ne_top
      (affineVertexIdeal_isMaximal (K := K) (ι := ι)).ne_top D.le_vertex
  letI : (quotientVertexIdeal D.ideal).IsPrime :=
    quotientVertexIdeal_isPrime hD hproper
  let e : AffineIdealVertexLocalRing D ≃+*
      Localization.AtPrime (quotientVertexIdeal D.ideal) :=
    Localization.localRingEquiv
      (affineIdealVertexMod D)
      (quotientVertexIdeal D.ideal)
      (RingEquiv.refl (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal))
      (by
        change affineIdealVertexMod D =
          (quotientVertexIdeal D.ideal).comap
            (RingHom.id (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal))
        rw [Ideal.comap_id]
        exact affineIdealVertexMod_eq_quotientVertexIdeal D)
  calc
    ringKrullDim (AffineIdealVertexLocalRing D) =
        ringKrullDim (Localization.AtPrime (quotientVertexIdeal D.ideal)) :=
      ringKrullDim_eq_of_ringEquiv e
    _ = ringKrullDim (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) :=
      localizationAtVertex_ringKrullDim_eq_explicit hD hproper

end MatrixSubspace.Geometry
