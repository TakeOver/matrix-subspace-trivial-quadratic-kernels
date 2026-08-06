import MatrixSubspace.Geometry.SquareIncidenceApplication
import MatrixSubspace.PolynomialMatrix
import Mathlib.Algebra.MvPolynomial.Rename

set_option autoImplicit false

   
                                                        

                                                                                               
                                                                                         
                                                                                            
  

namespace MatrixSubspace.Geometry.SquareIncidenceSingularBound

open MatrixSubspace.Geometry.SquareIncidenceDimension
open MatrixSubspace.Geometry.SquareIncidenceApplication

universe u v

variable {K : Type u} {ι : Type v}
variable [Field K] [Fintype ι] [DecidableEq ι]

                                                                    
def swapLastTensor (T : ι → ι → ι → K) : ι → ι → ι → K :=
  fun i j a => T i a j

@[simp]
theorem swapLastTensor_apply (T : ι → ι → ι → K) (i j a : ι) :
    swapLastTensor T i j a = T i a j := rfl

@[simp]
theorem swapLastTensor_swap (T : ι → ι → ι → K) :
    swapLastTensor (swapLastTensor T) = T := by
  funext i j a
  rfl

                                                                                              
                      
theorem renameEquiv_rightEquation_swapLastTensor
    (T : ι → ι → ι → K) (i : ι) :
    MvPolynomial.renameEquiv K (Equiv.sumComm ι ι) (rightEquation T i) =
      rightEquation (swapLastTensor T) i := by
  classical
  simp only [rightEquation, parameterLinearForm, map_sum, map_mul,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Equiv.sumComm_apply, Sum.swap, swapLastTensor_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  simp [Sum.swap] <;> ring

                                                                                          
theorem map_rightIdeal_renameEquiv_eq_swapLastTensor
    (T : ι → ι → ι → K) :
    (rightIdeal T).map
      (MvPolynomial.renameEquiv K (Equiv.sumComm ι ι)).toRingHom =
        rightIdeal (swapLastTensor T) := by
  rw [rightIdeal, rightIdeal, Ideal.map_span]
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (renameEquiv_rightEquation_swapLastTensor T i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨rightEquation T i, ⟨i, rfl⟩,
      renameEquiv_rightEquation_swapLastTensor T i⟩

                                                                                          
noncomputable def rightRingSwapLastEquiv (T : ι → ι → ι → K) :
    RightRing T ≃+* RightRing (swapLastTensor T) :=
  (Ideal.quotientEquivAlg
    (rightIdeal T)
    (rightIdeal (swapLastTensor T))
    (MvPolynomial.renameEquiv K (Equiv.sumComm ι ι))
    (map_rightIdeal_renameEquiv_eq_swapLastTensor T).symm).toRingEquiv

theorem rightRing_ringKrullDim_eq_swapLastTensor (T : ι → ι → ι → K) :
    ringKrullDim (RightRing T) = ringKrullDim (RightRing (swapLastTensor T)) :=
  ringKrullDim_eq_of_ringEquiv (rightRingSwapLastEquiv T)

                                                                                      
                      
theorem parameterMatrix_swapLast_tensorOfFamily
    (A : ι → Matrix ι ι K) :
    parameterMatrix (swapLastTensor (tensorOfFamily A)) =
      MatrixSubspace.universalMatrix A := by
  ext i j
  simp [parameterMatrix, swapLastTensor, tensorOfFamily,
    MatrixSubspace.universalMatrix]

                                                                                           
                                                                                           
                                                                                 
theorem det_full_submatrix_eq_zero_of_det_eq_zero
    {R : Type*} [CommRing R] (M : Matrix ι ι R) (hdet : M.det = 0)
    (f g : Fin (Fintype.card ι) → ι) :
    (M.submatrix f g).det = 0 := by
  classical
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · have hfbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩
      have hgbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by simp⟩
      let ef : Fin (Fintype.card ι) ≃ ι := Equiv.ofBijective f hfbij
      let eg : Fin (Fintype.card ι) ≃ ι := Equiv.ofBijective g hgbij
      let σ : Equiv.Perm (Fin (Fintype.card ι)) := eg.trans ef.symm
      have hmatrix : M.submatrix f g =
          (M.submatrix ef ef).submatrix id σ := by
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply]
        change M (ef i) (eg j) = M (ef i) (ef (ef.symm (eg j)))
        rw [ef.apply_symm_apply]
      rw [hmatrix, Matrix.det_permute', Matrix.det_submatrix_equiv_self, hdet, mul_zero]
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hg
      apply Matrix.det_zero_of_column_eq hne
      intro k
      exact congrArg (fun j => M (f k) j) hab
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hf
    apply Matrix.det_zero_of_row_eq hne
    funext k
    exact congrArg (fun i => M i (g k)) hab

                                                                                            
theorem minorIdeal_card_eq_bot_of_parameterMatrix_det_eq_zero
    (T : ι → ι → ι → K) (hdet : (parameterMatrix T).det = 0) :
    minorIdeal T (Fintype.card ι) = ⊥ := by
  apply bot_unique
  rw [minorIdeal, Ideal.span_le]
  rintro _ ⟨rc, rfl⟩
  change minorGenerator T (Fintype.card ι) rc ∈ (⊥ : Ideal (ParameterRing K ι))
  rw [Ideal.mem_bot]
  exact det_full_submatrix_eq_zero_of_det_eq_zero
    (parameterMatrix T) hdet rc.1 rc.2

                                                                                          
                                              
theorem minorIdeal_swapLast_tensorOfFamily_card_eq_bot_of_all_singular
    [Infinite K] (A : ι → Matrix ι ι K)
    (hsingular : ∀ t : ι → K, Matrix.det (∑ i : ι, t i • A i) = 0) :
    minorIdeal (swapLastTensor (tensorOfFamily A)) (Fintype.card ι) = ⊥ := by
  apply minorIdeal_card_eq_bot_of_parameterMatrix_det_eq_zero
  rw [parameterMatrix_swapLast_tensorOfFamily]
  exact (MatrixSubspace.universalDeterminant_eq_zero_iff A).2 hsingular

                                                                                          
                                                                               
theorem card_succ_le_expectedIncidenceDimension_of_minorIdeal_card_eq_bot
    (T : ι → ι → ι → K) (hcard : 0 < Fintype.card ι)
    (hminor : minorIdeal T (Fintype.card ι) = ⊥) :
    (((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      expectedIncidenceDimension T) := by
  unfold expectedIncidenceDimension
  let r : Fin (Fintype.card ι + 1) :=
    ⟨Fintype.card ι - 1, by omega⟩
  have hr := le_iSup
    (fun s : Fin (Fintype.card ι + 1) ↦
      ringKrullDim (ParameterRing K ι ⧸ minorIdeal T (s.1 + 1)) +
        ((Fintype.card ι - s.1 : ℕ) : WithBot ℕ∞)) r
  have hr_succ : r.1 + 1 = Fintype.card ι := by
    dsimp [r]
    omega
  have hr_fiber : Fintype.card ι - r.1 = 1 := by
    dsimp [r]
    omega
  rw [hr_succ, hminor, hr_fiber] at hr
  rw [ringKrullDim_eq_of_ringEquiv
    (RingEquiv.quotientBot (ParameterRing K ι))] at hr
  simpa [Nat.card_eq_fintype_card] using hr

                                                                                             
                                                                 
theorem card_succ_le_rightRing_of_swapLast_rankStrata
    (T : ι → ι → ι → K) (hcard : 0 < Fintype.card ι)
    (hminor : minorIdeal (swapLastTensor T) (Fintype.card ι) = ⊥)
    (hrank : ringKrullDim (RightRing (swapLastTensor T)) =
      expectedIncidenceDimension (swapLastTensor T)) :
    (((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (RightRing T)) := by
  calc
    ((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
        expectedIncidenceDimension (swapLastTensor T) :=
      card_succ_le_expectedIncidenceDimension_of_minorIdeal_card_eq_bot
        (swapLastTensor T) hcard hminor
    _ = ringKrullDim (RightRing (swapLastTensor T)) := hrank.symm
    _ = ringKrullDim (RightRing T) :=
      (rightRing_ringKrullDim_eq_swapLastTensor T).symm

                                                                   
theorem card_succ_le_rightRing_of_swapLast_principle
    (T : ι → ι → ι → K) (hcard : 0 < Fintype.card ι)
    (hminor : minorIdeal (swapLastTensor T) (Fintype.card ι) = ⊥)
    (hprinciple : RankStratumVertexPrinciple (swapLastTensor T)) :
    (((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (RightRing T)) :=
  card_succ_le_rightRing_of_swapLast_rankStrata T hcard hminor hprinciple.1

                                                                                 
                                                            
theorem card_succ_le_family_rightRing_of_all_singular_of_swapLast_rankStrata
    [Infinite K] (A : ι → Matrix ι ι K) (hcard : 0 < Fintype.card ι)
    (hsingular : ∀ t : ι → K, Matrix.det (∑ i : ι, t i • A i) = 0)
    (hrank : ringKrullDim
        (RightRing (swapLastTensor (tensorOfFamily A))) =
      expectedIncidenceDimension (swapLastTensor (tensorOfFamily A))) :
    (((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (RightRing (tensorOfFamily A))) :=
  card_succ_le_rightRing_of_swapLast_rankStrata
    (tensorOfFamily A) hcard
    (minorIdeal_swapLast_tensorOfFamily_card_eq_bot_of_all_singular A hsingular)
    hrank

end MatrixSubspace.Geometry.SquareIncidenceSingularBound
