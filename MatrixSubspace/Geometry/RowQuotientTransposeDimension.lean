import MatrixSubspace.Geometry.PivotChart
import MatrixSubspace.Geometry.RowQuotientClosedFiber
import MatrixSubspace.Geometry.RowQuotientBaseChange
import MatrixSubspace.Geometry.AffineFiniteCoverDimension
import Mathlib.RingTheory.Localization.InvSubmonoid

set_option autoImplicit false

   
                                                       

                                                                                           
                                                                                               
                                                                                             
                                                                                               
  

namespace MatrixSubspace.Geometry.RowQuotientTransposeDimension

open MatrixSubspace.Geometry.PivotChart
open MatrixSubspace.Geometry.RowQuotientClosedFiber
open MatrixSubspace.Geometry.RowQuotientBaseChange
open MatrixSubspace.Geometry.AffineFiniteCoverDimension

universe u v

                                                                                           
                                                                                  
theorem ringKrullDim_rowQuotient_eq_transpose
    {K : Type u} {B : Type v}
    [Field K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (m : ℕ) (M : Matrix (Fin m) (Fin m) B) :
    ringKrullDim (RowQuotient M) = ringKrullDim (RowQuotient M.transpose) := by
  induction m using Nat.strong_induction_on generalizing K B with
  | h m ih =>
      cases m with
      | zero =>
          have hM : M.transpose = M := by
            ext i
            exact Fin.elim0 i
          rw [hM]
      | succ n =>
          apply ringKrullDim_eq_of_finite_principal_cover (K := K)
            (entryClass M) (transposeEntryClass M)
          · exact ringKrullDim_eq_of_ringEquiv (closedFiberTransposeEquiv M)
          · rintro ⟨i, j⟩
            let f : B := M i j
            let L := Localization.Away f
            let ML : Matrix (Fin (n + 1)) (Fin (n + 1)) L := localizedMatrix M f
            have hp : IsUnit (ML i j) := by
              change IsUnit (algebraMap B L f)
              exact IsLocalization.Away.algebraMap_isUnit f
            let A : Matrix (Fin n) (Fin n) L :=
              schurComplement (movePivotToZero ML i j) (by simpa using hp)
            have hMLtranspose :
                localizedMatrix M.transpose f = ML.transpose := by
              ext r c
              rfl
            have hschur :
                schurComplement (movePivotToZero ML.transpose j i) (by simpa using hp) =
                  A.transpose := by
              simpa only [A] using schurComplementAt_transpose ML i j hp
            calc
              ringKrullDim (Localization.Away (entryClass M (i, j))) =
                  ringKrullDim (RowQuotient ML) := by
                letI := (rowQuotientBaseChangeHom M f).toAlgebra
                exact ringKrullDim_eq_of_ringEquiv
                  (rowQuotientLocalizationEquiv M f).toRingEquiv
              _ = ringKrullDim (RowQuotient A) := by
                exact ringKrullDim_eq_of_ringEquiv
                  (quotientEquivSchurComplementAt ML i j hp).toRingEquiv
              _ = ringKrullDim (RowQuotient A.transpose) := by
                exact ih n (Nat.lt_succ_self n) (K := K) (B := L) A
              _ = ringKrullDim
                  (RowQuotient
                    (schurComplement (movePivotToZero ML.transpose j i)
                      (by simpa using hp))) := by
                rw [hschur]
              _ = ringKrullDim (RowQuotient ML.transpose) := by
                exact (ringKrullDim_eq_of_ringEquiv
                  (quotientEquivSchurComplementAt ML.transpose j i
                    (by simpa using hp)).toRingEquiv).symm
              _ = ringKrullDim (RowQuotient (localizedMatrix M.transpose f)) := by
                rw [hMLtranspose]
              _ = ringKrullDim
                  (Localization.Away (transposeEntryClass M (i, j))) := by
                letI := (rowQuotientBaseChangeHom M.transpose f).toAlgebra
                exact (ringKrullDim_eq_of_ringEquiv
                  (rowQuotientLocalizationEquiv M.transpose f).toRingEquiv).symm

end MatrixSubspace.Geometry.RowQuotientTransposeDimension
