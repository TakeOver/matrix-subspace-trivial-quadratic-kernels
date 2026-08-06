import MatrixSubspace.Geometry.RankChartBlockElimination
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

set_option autoImplicit false

   
                                                       

                                                                                        
                                                                                            
                                                                               

                                                                                             
                                                                         
  

namespace MatrixSubspace.Geometry.MinorIndexBlockReindex

open MatrixSubspace.Geometry.RankChartBlockElimination

noncomputable section

universe u

variable {R : Type u}

                                                                                   
theorem le_of_injective_fin {r p : ℕ} (f : Fin r → Fin p)
    (hf : Function.Injective f) : r ≤ p := by
  simpa using Fintype.card_le_of_injective f hf

                                                                                 

                                                                                         
                                        
noncomputable def finSumComplEquivOfInjective {r p : ℕ}
    (f : Fin r → Fin p) (hf : Function.Injective f) :
    Fin r ⊕ Fin (p - r) ≃ Fin p := by
  classical
  let s : Set (Fin p) := Set.range f
  have hrp : r ≤ p := le_of_injective_fin f hf
  have hcardRange : Fintype.card s = r := by
    simpa [s] using (Fintype.card_congr (Equiv.ofInjective f hf)).symm
  have hcardSplit : r + Fintype.card (sᶜ : Set (Fin p)) = p := by
    rw [Fintype.card_compl_set, hcardRange]
    simpa using Nat.add_sub_of_le hrp
  have hcardCompl : Fintype.card (sᶜ : Set (Fin p)) = p - r :=
    Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using hcardSplit)
  let eRange : Fin r ≃ s := Equiv.ofInjective f hf
  let eCompl : Fin (p - r) ≃ (sᶜ : Set (Fin p)) :=
    (Fintype.equivFinOfCardEq hcardCompl).symm
  exact (eRange.sumCongr eCompl).trans (Equiv.Set.sumCompl s)

                                                                                                
@[simp]
theorem finSumComplEquivOfInjective_inl {r p : ℕ}
    (f : Fin r → Fin p) (hf : Function.Injective f) (i : Fin r) :
    finSumComplEquivOfInjective f hf (Sum.inl i) = f i := by
  simp [finSumComplEquivOfInjective]

                                                                                            
noncomputable def reindexByMinorSelectors {r p q : ℕ}
    (rowSelector : Fin r → Fin p) (colSelector : Fin r → Fin q)
    (hrow : Function.Injective rowSelector)
    (hcol : Function.Injective colSelector)
    (M : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin r ⊕ Fin (p - r)) (Fin r ⊕ Fin (q - r)) R :=
  Matrix.reindex
    (finSumComplEquivOfInjective rowSelector hrow).symm
    (finSumComplEquivOfInjective colSelector hcol).symm M

                                                                                                   
@[simp]
theorem blockA_reindexByMinorSelectors {r p q : ℕ}
    (rowSelector : Fin r → Fin p) (colSelector : Fin r → Fin q)
    (hrow : Function.Injective rowSelector)
    (hcol : Function.Injective colSelector)
    (M : Matrix (Fin p) (Fin q) R) :
    blockA (reindexByMinorSelectors rowSelector colSelector hrow hcol M) =
      M.submatrix rowSelector colSelector := by
  ext i j
  simp [blockA, reindexByMinorSelectors, Matrix.reindex_apply]

                                                                                            
@[simp]
theorem det_blockA_reindexByMinorSelectors {r p q : ℕ}
    [CommRing R]
    (rowSelector : Fin r → Fin p) (colSelector : Fin r → Fin q)
    (hrow : Function.Injective rowSelector)
    (hcol : Function.Injective colSelector)
    (M : Matrix (Fin p) (Fin q) R) :
    (blockA (reindexByMinorSelectors rowSelector colSelector hrow hcol M)).det =
      (M.submatrix rowSelector colSelector).det := by
  rw [blockA_reindexByMinorSelectors]

end

end MatrixSubspace.Geometry.MinorIndexBlockReindex
