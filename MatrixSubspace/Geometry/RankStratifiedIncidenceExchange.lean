import MatrixSubspace.Geometry.RectangularIncidenceExchange
import MatrixSubspace.Geometry.AffineFiniteCoverDimension
import MatrixSubspace.Geometry.RectangularRowQuotientBaseChange
import MatrixSubspace.Geometry.RankChartBlockElimination
import MatrixSubspace.Geometry.MinorIndexBlockReindex
import MatrixSubspace.Geometry.FiniteMaximumRecurrence
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

   
                                                

                                                                                            
                                                                                          
                                                                                              
                                                                                                 
                                                                               

                                                                                              
                                                                                         
                                                                                      
                                                                                                
                                                                                         
  

open scoped BigOperators

namespace MatrixSubspace.Geometry.RankStratifiedIncidenceExchange

open MatrixSubspace.Geometry.RectangularIncidenceExchange
open MatrixSubspace.Geometry.AffineFiniteCoverDimension
open MatrixSubspace.Geometry.RectangularRowQuotientBaseChange
open MatrixSubspace.Geometry.RankChartBlockElimination
open MatrixSubspace.Geometry.MinorIndexBlockReindex
open MatrixSubspace.Geometry.FiniteMaximumRecurrence

noncomputable section

universe u v

variable {K : Type u} [Field K]

section PointwiseRankStrata

variable {κ : Type v} [Fintype κ]

                                                         
def evalMatrix {p q : ℕ} (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (y : κ → K) : Matrix (Fin p) (Fin q) K :=
  fun i j => MvPolynomial.eval y (M i j)

@[simp]
theorem evalMatrix_apply {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K)
    (i : Fin p) (j : Fin q) :
    evalMatrix M y i j = MvPolynomial.eval y (M i j) :=
  rfl

@[simp]
theorem evalMatrix_transpose {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K) :
    evalMatrix M.transpose y = (evalMatrix M y).transpose := by
  ext i j
  rfl

                                                               
def pointRank {p q : ℕ} (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (y : κ → K) : ℕ :=
  (evalMatrix M y).rank

                                                                           
def rankStratum {p q : ℕ} (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (r : ℕ) : Set (κ → K) :=
  {y | pointRank M y = r}

                                                       
def closedRankLocus {p q : ℕ} (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (r : ℕ) : Set (κ → K) :=
  {y | pointRank M y ≤ r}

theorem rankStratum_subset_closedRankLocus {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) :
    rankStratum M r ⊆ closedRankLocus M r := by
  intro y hy
  exact le_of_eq hy

                                                                                   
abbrev rightFiber {p q : ℕ} (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (y : κ → K) :=
  LinearMap.ker (evalMatrix M y).mulVecLin

                                                                                                 
abbrev leftFiber {p q : ℕ} (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (y : κ → K) :=
  LinearMap.ker (evalMatrix M.transpose y).mulVecLin

                                                                                               
theorem finrank_rightFiber {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K) :
    Module.finrank K (rightFiber M y) = q - pointRank M y := by
  have h : pointRank M y + Module.finrank K (rightFiber M y) = q := by
    simpa [pointRank, Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      (evalMatrix M y).mulVecLin.finrank_range_add_finrank_ker
  omega

                                                                                                    
@[simp]
theorem pointRank_transpose {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K) :
    pointRank M.transpose y = pointRank M y := by
  simp [pointRank, evalMatrix_transpose]

                                                              
theorem finrank_leftFiber {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K) :
    Module.finrank K (leftFiber M y) = p - pointRank M y := by
  simpa only [leftFiber, pointRank_transpose] using finrank_rightFiber M.transpose y

                                                                            
theorem finrank_rightFiber_on_rankStratum {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    {y : κ → K} (hy : y ∈ rankStratum M r) :
    Module.finrank K (rightFiber M y) = q - r := by
  rw [finrank_rightFiber, hy]

                                                                                
theorem finrank_leftFiber_on_rankStratum {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    {y : κ → K} (hy : y ∈ rankStratum M r) :
    Module.finrank K (leftFiber M y) = p - r := by
  rw [finrank_leftFiber, hy]

                                             
theorem pointRank_le_rows {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K) :
    pointRank M y ≤ p := by
  simpa [pointRank] using (evalMatrix M y).rank_le_card_height

                                                
theorem pointRank_le_cols {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K) :
    pointRank M y ≤ q := by
  simpa [pointRank] using (evalMatrix M y).rank_le_card_width

                                                                                                  
theorem rankStratum_eq_empty_of_min_lt {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (hr : min p q < r) :
    rankStratum M r = ∅ := by
  ext y
  constructor
  · intro hy
    have hp : pointRank M y ≤ p := pointRank_le_rows M y
    have hq : pointRank M y ≤ q := pointRank_le_cols M y
    rw [show pointRank M y = r from hy] at hp hq
    simp only [Set.mem_empty_iff_false]
    omega
  · simp

                                                          
def rightIncidenceAt {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (z : Fin q → K) (y : κ → K) : Prop :=
  ∀ i : Fin p, ∑ j : Fin q, MvPolynomial.eval y (M i j) * z j = 0

                                                         
def leftIncidenceAt {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (x : Fin p → K) (y : κ → K) : Prop :=
  ∀ j : Fin q, ∑ i : Fin p, MvPolynomial.eval y (M i j) * x i = 0

theorem rightIncidenceAt_iff_mem_rightFiber {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (z : Fin q → K) (y : κ → K) :
    rightIncidenceAt M z y ↔ z ∈ rightFiber M y := by
  rw [LinearMap.mem_ker]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalMatrix_apply]
  exact funext_iff.symm

theorem leftIncidenceAt_iff_mem_leftFiber {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K))
    (x : Fin p → K) (y : κ → K) :
    leftIncidenceAt M x y ↔ x ∈ leftFiber M y := by
  rw [LinearMap.mem_ker]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalMatrix_apply,
    Matrix.transpose_apply]
  exact funext_iff.symm

end PointwiseRankStrata

section DeterminantalClosedStrata

variable {B : Type v} [CommRing B]

                                                                                           
def minorGeneratorRect {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ)
    (rc : (Fin r → Fin p) × (Fin r → Fin q)) : B :=
  (M.submatrix rc.1 rc.2).det

                                         
def minorIdealRect {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ) : Ideal B :=
  Ideal.span (Set.range (minorGeneratorRect M r))

                                                                                           
theorem minorGeneratorRect_succ_mem_minorIdealRect {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B)
    (rc : (Fin (r + 1) → Fin p) × (Fin (r + 1) → Fin q)) :
    minorGeneratorRect M (r + 1) rc ∈ minorIdealRect M r := by
  classical
  rw [minorGeneratorRect, Matrix.det_succ_row_zero]
  apply Ideal.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  apply Ideal.subset_span
  refine ⟨(rc.1 ∘ Fin.succ, rc.2 ∘ j.succAbove), ?_⟩
  simp [minorGeneratorRect, Matrix.submatrix_submatrix, Function.comp_def]

                                                                                      
theorem minorIdealRect_succ_le {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    minorIdealRect M (r + 1) ≤ minorIdealRect M r := by
  rw [minorIdealRect, Ideal.span_le]
  rintro _ ⟨rc, rfl⟩
  exact minorGeneratorRect_succ_mem_minorIdealRect M rc

                                                                           
theorem minorGeneratorRect_min_succ_eq_zero {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B)
    (rc : (Fin (min p q + 1) → Fin p) ×
      (Fin (min p q + 1) → Fin q)) :
    minorGeneratorRect M (min p q + 1) rc = 0 := by
  classical
  by_cases hpq : p ≤ q
  · have hmin : min p q = p := min_eq_left hpq
    have hnoninj : ¬ Function.Injective rc.1 :=
      Fintype.not_injective_of_card_lt rc.1 (by simp [hmin])
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnoninj
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [minorGeneratorRect, hij]
  · have hqp : q ≤ p := Nat.le_of_lt (lt_of_not_ge hpq)
    have hmin : min p q = q := min_eq_right hqp
    have hnoninj : ¬ Function.Injective rc.2 :=
      Fintype.not_injective_of_card_lt rc.2 (by simp [hmin])
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnoninj
    apply Matrix.det_zero_of_column_eq hne
    intro k
    simp [minorGeneratorRect, hij]

                                                                                         
theorem minorIdealRect_min_succ_eq_bot {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    minorIdealRect M (min p q + 1) = ⊥ := by
  rw [minorIdealRect, Ideal.span_eq_bot]
  rintro _ ⟨rc, rfl⟩
  exact minorGeneratorRect_min_succ_eq_zero M rc

theorem minorGeneratorRect_transpose {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B)
    (rc : (Fin r → Fin q) × (Fin r → Fin p)) :
    minorGeneratorRect M.transpose r rc = minorGeneratorRect M r (rc.2, rc.1) := by
  classical
  unfold minorGeneratorRect
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

                                                                            
theorem minorIdealRect_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ) :
    minorIdealRect M.transpose r = minorIdealRect M r := by
  unfold minorIdealRect
  congr 1
  ext a
  constructor
  · rintro ⟨rc, rfl⟩
    exact ⟨(rc.2, rc.1), (minorGeneratorRect_transpose M rc).symm⟩
  · rintro ⟨rc, rfl⟩
    exact ⟨(rc.2, rc.1), by simpa using minorGeneratorRect_transpose M (rc.2, rc.1)⟩

section PolynomialVanishing

variable {κ : Type*} [Fintype κ]

                                                        
theorem eval_minorGeneratorRect {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K)
    (rc : (Fin r → Fin p) × (Fin r → Fin q)) :
    MvPolynomial.eval y (minorGeneratorRect M r rc) =
      ((evalMatrix M y).submatrix rc.1 rc.2).det := by
  rw [minorGeneratorRect, (MvPolynomial.eval y).map_det]
  rfl

                                                                     
theorem rank_eq_card_of_det_ne_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (hdet : A.det ≠ 0) : A.rank = r := by
  rw [Matrix.rank_eq_finrank_span_cols,
    finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hdet)]
  simp

                                                                                                 
theorem eval_minorGeneratorRect_eq_zero_of_pointRank_le {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K)
    (hrank : pointRank M y ≤ r)
    (rc : (Fin (r + 1) → Fin p) × (Fin (r + 1) → Fin q)) :
    MvPolynomial.eval y (minorGeneratorRect M (r + 1) rc) = 0 := by
  rw [eval_minorGeneratorRect]
  by_contra hdet
  have hfull : ((evalMatrix M y).submatrix rc.1 rc.2).rank = r + 1 :=
    rank_eq_card_of_det_ne_zero _ hdet
  have hle := (evalMatrix M y).rank_submatrix_le rc.1 rc.2
  rw [hfull] at hle
  change (evalMatrix M y).rank ≤ r at hrank
  omega

                                                                                          
                                                                                              
                                                                        
theorem minorIdealRect_le_eval_ker_of_pointRank_le {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) (MvPolynomial κ K)) (y : κ → K)
    (hrank : pointRank M y ≤ r) :
    minorIdealRect M (r + 1) ≤ RingHom.ker (MvPolynomial.eval y) := by
  rw [minorIdealRect, Ideal.span_le]
  rintro _ ⟨rc, rfl⟩
  change MvPolynomial.eval y (minorGeneratorRect M (r + 1) rc) = 0
  exact eval_minorGeneratorRect_eq_zero_of_pointRank_le M y hrank rc

end PolynomialVanishing

                                                                                                
                                                      
abbrev ClosedRankRing {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ) :=
  B ⧸ minorIdealRect M (r + 1)

                                                                                  
theorem closedRankRing_ringKrullDim_eq_bot_of_minorIdeal_eq_top {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (h : minorIdealRect M (r + 1) = ⊤) :
    ringKrullDim (ClosedRankRing M r) = ⊥ := by
  letI : Subsingleton (ClosedRankRing M r) := by
    change Subsingleton (B ⧸ minorIdealRect M (r + 1))
    rw [h]
    infer_instance
  exact ringKrullDim_eq_bot_of_subsingleton

section IncidenceClosedFiltration

                                                                                              
def incidenceAtMostIdeal {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ) :
    Ideal (MvPolynomial (Fin q) B) :=
  rowIdealRect M ⊔ Ideal.map MvPolynomial.C (minorIdealRect M (r + 1))

                                                                                         
abbrev IncidenceAtMostRing {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ) :=
  MvPolynomial (Fin q) B ⧸ incidenceAtMostIdeal M r

                                         
theorem entry_mem_minorIdealRect_one {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (i : Fin p) (j : Fin q) : M i j ∈ minorIdealRect M 1 := by
  apply Ideal.subset_span
  refine ⟨((fun _ : Fin 1 => i), (fun _ : Fin 1 => j)), ?_⟩
  simp [minorGeneratorRect]

                                                                     
theorem rowIdealRect_le_map_minorIdealRect_one {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    rowIdealRect M ≤ Ideal.map MvPolynomial.C (minorIdealRect M 1) := by
  rw [rowIdealRect, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  unfold rowLinearFormRect
  apply Ideal.sum_mem
  intro j _
  apply Ideal.mul_mem_right
  exact Ideal.mem_map_of_mem MvPolynomial.C (entry_mem_minorIdealRect_one M i j)

                                                                                        
                   
theorem incidenceAtMostIdeal_zero {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    incidenceAtMostIdeal M 0 = Ideal.map MvPolynomial.C (minorIdealRect M 1) := by
  rw [incidenceAtMostIdeal, Nat.zero_add]
  exact sup_eq_right.mpr (rowIdealRect_le_map_minorIdealRect_one M)

                                                                                             
                         
noncomputable def incidenceAtMostZeroEquiv {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    IncidenceAtMostRing M 0 ≃ₐ[B] MvPolynomial (Fin q) (ClosedRankRing M 0) :=
  (Ideal.quotientEquivAlgOfEq B (incidenceAtMostIdeal_zero M)).trans
    (mvPolynomialQuotientEquiv q (minorIdealRect M 1))

                                                                                           
theorem ringKrullDim_incidenceAtMost_zero
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (IncidenceAtMostRing M 0) =
      ringKrullDim (ClosedRankRing M 0) + q := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  letI : IsNoetherianRing (ClosedRankRing M 0) := inferInstance
  calc
    ringKrullDim (IncidenceAtMostRing M 0) =
        ringKrullDim (MvPolynomial (Fin q) (ClosedRankRing M 0)) :=
      ringKrullDim_eq_of_ringEquiv (incidenceAtMostZeroEquiv M).toRingEquiv
    _ = ringKrullDim (ClosedRankRing M 0) + q := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp

                                                                                        
                                                                                   
theorem incidenceAtMostIdeal_succ_sup_minor {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    incidenceAtMostIdeal M (r + 1) ⊔
        Ideal.map MvPolynomial.C (minorIdealRect M (r + 1)) =
      incidenceAtMostIdeal M r := by
  unfold incidenceAtMostIdeal
  rw [sup_assoc]
  congr 1
  exact sup_eq_right.mpr (Ideal.map_mono (minorIdealRect_succ_le M))

                                      
abbrev MinorIndex (p q r : ℕ) :=
  (Fin r → Fin p) × (Fin r → Fin q)

                                                                                  
def minorClassInIncidence {p q : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (s r : ℕ) (rc : MinorIndex p q r) : IncidenceAtMostRing M s :=
  Ideal.Quotient.mk (incidenceAtMostIdeal M s)
    (MvPolynomial.C (minorGeneratorRect M r rc))

                                                                                        
                                                          
theorem span_range_minorClassInIncidence {p q s r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    Ideal.span (Set.range (minorClassInIncidence M s r)) =
      Ideal.map (Ideal.Quotient.mk (incidenceAtMostIdeal M s))
        (Ideal.map MvPolynomial.C (minorIdealRect M r)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨rc, rfl⟩
    exact Ideal.mem_map_of_mem _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self rc)))
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      minorIdealRect, Ideal.span_le]
    rintro _ ⟨rc, rfl⟩
    exact Ideal.subset_span (Set.mem_range_self rc)

                                                                                          
                                                                  
noncomputable def incidenceAtMostClosedPieceEquiv {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    (IncidenceAtMostRing M (r + 1) ⧸
        Ideal.span (Set.range (minorClassInIncidence M (r + 1) (r + 1)))) ≃+*
      IncidenceAtMostRing M r := by
  let A := MvPolynomial (Fin q) B
  let I : Ideal A := incidenceAtMostIdeal M (r + 1)
  let J : Ideal A := Ideal.map MvPolynomial.C (minorIdealRect M (r + 1))
  exact
    (Ideal.quotEquivOfEq (span_range_minorClassInIncidence M)).trans
      ((DoubleQuot.quotQuotEquivQuotSup I J).trans
        (Ideal.quotEquivOfEq (incidenceAtMostIdeal_succ_sup_minor M)))

end IncidenceClosedFiltration

                                                                                            
                                                  
def rightShiftedRankMaximum {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) : WithBot ℕ∞ :=
  ⨆ r : Fin (min p q + 1),
    ringKrullDim (ClosedRankRing M r.1) +
      (((q - r.1) + p : ℕ) : WithBot ℕ∞)

                                                                                              
                                                                       
                                  
theorem rightShiftedRankMaximum_transpose {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    rightShiftedRankMaximum M.transpose = rightShiftedRankMaximum M := by
  unfold rightShiftedRankMaximum
  rw [min_comm q p]
  apply iSup_congr
  intro r
  have hdim : ringKrullDim (ClosedRankRing M.transpose r.1) =
      ringKrullDim (ClosedRankRing M r.1) :=
    ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquivAlgOfEq B (minorIdealRect_transpose M (r.1 + 1))).toRingEquiv
  rw [hdim]
  congr 1
  have hr : r.1 ≤ min p q := Nat.le_of_lt_succ r.isLt
  have hrp : r.1 ≤ p := hr.trans (min_le_left p q)
  have hrq : r.1 ≤ q := hr.trans (min_le_right p q)
  have hnat : p - r.1 + q = q - r.1 + p := by omega
  exact_mod_cast hnat

end DeterminantalClosedStrata

section FiniteClosedOpenMaximum

variable {B : Type v} [CommRing B]

                                                                                               
                                                                                    
                                                              
theorem ringKrullDim_eq_max_closed_iSup_principal
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {α : Type*} [Fintype α] (f : α → B) :
    ringKrullDim B =
      max (ringKrullDim (B ⧸ Ideal.span (Set.range f)))
        (⨆ a : α, ringKrullDim (Localization.Away (f a))) := by
  classical
  apply le_antisymm
  · apply ringKrullDim_le_of_quotient_span_and_localizationAway_le
      (K := K) (Finset.univ.image f)
    · have hrange : (Finset.univ.image f : Set B) = Set.range f := by
        ext x
        simp
      rw [hrange]
      exact le_max_left _ _
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx
      exact (le_iSup (fun b : α => ringKrullDim (Localization.Away (f b))) a).trans
        (le_max_right _ _)
  · apply max_le
    · exact ringKrullDim_quotient_le (Ideal.span (Set.range f))
    · apply iSup_le
      intro a
      exact ringKrullDim_localizationAway_le (f a)

end FiniteClosedOpenMaximum

section RankFiltrationRecurrence

variable {B : Type v} [CommRing B]

                                                                                                 
                                                                                                  
theorem ringKrullDim_incidenceAtMost_succ_eq_max
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (IncidenceAtMostRing M (r + 1)) =
      max (ringKrullDim (IncidenceAtMostRing M r))
        (⨆ rc : MinorIndex p q (r + 1),
          ringKrullDim
            (Localization.Away (minorClassInIncidence M (r + 1) (r + 1) rc))) := by
  rw [ringKrullDim_eq_max_closed_iSup_principal (K := K)
    (minorClassInIncidence M (r + 1) (r + 1))]
  congr 1
  exact ringKrullDim_eq_of_ringEquiv (incidenceAtMostClosedPieceEquiv M)

                                                                      
def minorClassInClosedRank {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (rc : MinorIndex p q r) : ClosedRankRing M r :=
  Ideal.Quotient.mk (minorIdealRect M (r + 1)) (minorGeneratorRect M r rc)

                                                                       
def lowerMinorClassInClosedRankSucc {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (rc : MinorIndex p q (r + 1)) : ClosedRankRing M (r + 1) :=
  Ideal.Quotient.mk (minorIdealRect M (r + 2))
    (minorGeneratorRect M (r + 1) rc)

                                                                                         
                       
theorem span_range_lowerMinorClassInClosedRankSucc {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    Ideal.span (Set.range (lowerMinorClassInClosedRankSucc M (r := r))) =
      Ideal.map (Ideal.Quotient.mk (minorIdealRect M (r + 2)))
        (minorIdealRect M (r + 1)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨rc, rfl⟩
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self rc))
  · rw [Ideal.map_le_iff_le_comap, minorIdealRect, Ideal.span_le]
    rintro _ ⟨rc, rfl⟩
    exact Ideal.subset_span (Set.mem_range_self rc)

                                                                                         
noncomputable def closedRankClosedPieceEquiv {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    (ClosedRankRing M (r + 1) ⧸
        Ideal.span (Set.range (lowerMinorClassInClosedRankSucc M (r := r)))) ≃+*
      ClosedRankRing M r := by
  let I : Ideal B := minorIdealRect M (r + 2)
  let J : Ideal B := minorIdealRect M (r + 1)
  have hIJ : I ⊔ J = J := sup_eq_right.mpr (by
    simpa [I, J, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (minorIdealRect_succ_le (M := M) (r := r + 1)))
  exact
    (Ideal.quotEquivOfEq (span_range_lowerMinorClassInClosedRankSucc M)).trans
      ((DoubleQuot.quotQuotEquivQuotSup I J).trans (Ideal.quotEquivOfEq hIJ))

                                                                        
abbrev ExactRankBaseChart {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (rc : MinorIndex p q r) :=
  Localization.Away (minorClassInClosedRank M rc)

                                                                                               
                                                              
def exactRankBaseDimension {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    WithBot ℕ∞ :=
  ⨆ rc : MinorIndex p q r, ringKrullDim (ExactRankBaseChart M rc)

                                                                                              
                                                                                                   
theorem ringKrullDim_closedRankRing_succ_eq_max_exactRankBaseDimension
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (ClosedRankRing M (r + 1)) =
      max (ringKrullDim (ClosedRankRing M r))
        (exactRankBaseDimension M (r := r + 1)) := by
  rw [ringKrullDim_eq_max_closed_iSup_principal (K := K)
    (lowerMinorClassInClosedRankSucc M (r := r))]
  congr 1
  exact ringKrullDim_eq_of_ringEquiv (closedRankClosedPieceEquiv M)

                                                                                          
abbrev ExactRankIncidenceChart {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B)
    (rc : MinorIndex p q r) :=
  Localization.Away (minorClassInIncidence M r r rc)

                                                                 
theorem minorGeneratorRect_eq_zero_of_not_injective_fst {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q r)
    (h : ¬ Function.Injective rc.1) : minorGeneratorRect M r rc = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [minorGeneratorRect, hij]

                                                                    
theorem minorGeneratorRect_eq_zero_of_not_injective_snd {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q r)
    (h : ¬ Function.Injective rc.2) : minorGeneratorRect M r rc = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp [minorGeneratorRect, hij]

                                                                            
theorem localizationAway_subsingleton_of_eq_zero
    {R : Type*} [CommRing R] {a : R} (ha : a = 0) :
    Subsingleton (Localization.Away a) := by
  apply subsingleton_of_zero_eq_one
  apply isUnit_zero_iff.mp
  have hu : IsUnit (algebraMap R (Localization.Away a) a) :=
    IsLocalization.Away.algebraMap_isUnit a
  simpa [ha] using hu

                                                                              
def subsingletonRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Subsingleton R] [Subsingleton S] : R ≃+* S where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ 0
  left_inv := fun _ ↦ Subsingleton.elim _ _
  right_inv := fun _ ↦ Subsingleton.elim _ _
  map_mul' := fun _ _ ↦ Subsingleton.elim _ _
  map_add' := fun _ _ ↦ Subsingleton.elim _ _

                                                                                     
def exactRankChartPolynomialEquiv_of_minor_eq_zero {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q r)
    (hzero : minorGeneratorRect M r rc = 0) :
    ExactRankIncidenceChart M rc ≃+*
      MvPolynomial (Fin (q - r)) (ExactRankBaseChart M rc) := by
  have hbase : minorClassInClosedRank M rc = 0 := by
    simp [minorClassInClosedRank, hzero]
  have hinc : minorClassInIncidence M r r rc = 0 := by
    simp [minorClassInIncidence, hzero]
  letI : Subsingleton (ExactRankBaseChart M rc) :=
    localizationAway_subsingleton_of_eq_zero hbase
  letI : Subsingleton (ExactRankIncidenceChart M rc) :=
    localizationAway_subsingleton_of_eq_zero hinc
  exact subsingletonRingEquiv

                                                                                       
def matrixOnClosedRank {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    Matrix (Fin p) (Fin q) (ClosedRankRing M r) :=
  quotientRectMatrix M (minorIdealRect M (r + 1))

@[simp]
theorem minorGeneratorRect_matrixOnClosedRank {p q r s : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q s) :
    minorGeneratorRect (matrixOnClosedRank (r := r) M) s rc =
      Ideal.Quotient.mk (minorIdealRect M (r + 1))
        (minorGeneratorRect M s rc) := by
  rw [minorGeneratorRect, minorGeneratorRect,
    (Ideal.Quotient.mk (minorIdealRect M (r + 1))).map_det]
  rfl

@[simp]
theorem minorGeneratorRect_matrixOnClosedRank_succ_eq_zero {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q (r + 1)) :
    minorGeneratorRect (matrixOnClosedRank (r := r) M) (r + 1) rc = 0 := by
  rw [minorGeneratorRect_matrixOnClosedRank]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self rc))

@[simp]
theorem minorGeneratorRect_localizedRectMatrix {p q s : ℕ}
    {C : Type*} [CommRing C] (N : Matrix (Fin p) (Fin q) C) (f : C)
    (rc : MinorIndex p q s) :
    minorGeneratorRect (localizedRectMatrix N f) s rc =
      algebraMap C (Localization.Away f) (minorGeneratorRect N s rc) := by
  rw [minorGeneratorRect, minorGeneratorRect,
    (algebraMap C (Localization.Away f)).map_det]
  rfl

@[simp]
theorem exactRankLocalizedMatrix_succ_minor_eq_zero {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (pivot : MinorIndex p q r)
    (rc : MinorIndex p q (r + 1)) :
    minorGeneratorRect
        (localizedRectMatrix (matrixOnClosedRank (r := r) M)
          (minorClassInClosedRank M pivot))
        (r + 1) rc = 0 := by
  rw [minorGeneratorRect_localizedRectMatrix,
    minorGeneratorRect_matrixOnClosedRank_succ_eq_zero, map_zero]

                                                                                         
                              
noncomputable def incidenceAtMostEquivRectRowQuotientClosedRank {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    IncidenceAtMostRing M r ≃+* RectRowQuotient (matrixOnClosedRank (r := r) M) := by
  change (MvPolynomial (Fin q) B ⧸
      (rowIdealRect M ⊔ Ideal.map MvPolynomial.C (minorIdealRect M (r + 1)))) ≃+*
    RectRowQuotient (quotientRectMatrix M (minorIdealRect M (r + 1)))
  exact rectRowQuotientOverQuotientEquiv M (minorIdealRect M (r + 1))

@[simp]
theorem incidenceAtMostEquiv_minorClass {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q r) :
    incidenceAtMostEquivRectRowQuotientClosedRank M
        (minorClassInIncidence M r r rc) =
      Ideal.Quotient.mk (rowIdealRect (matrixOnClosedRank M))
        (MvPolynomial.C (minorClassInClosedRank M rc)) := by
  change rectRowQuotientOverQuotientEquiv M (minorIdealRect M (r + 1))
      (Ideal.Quotient.mk
        (rowIdealRect M ⊔ Ideal.map MvPolynomial.C (minorIdealRect M (r + 1)))
        (MvPolynomial.C (minorGeneratorRect M r rc))) =
    Ideal.Quotient.mk
      (rowIdealRect (quotientRectMatrix M (minorIdealRect M (r + 1))))
      (MvPolynomial.C
        (Ideal.Quotient.mk (minorIdealRect M (r + 1)) (minorGeneratorRect M r rc)))
  rw [rectRowQuotientOverQuotientEquiv_mk]
  simp

                                                                                           
                                                       
noncomputable def exactRankIncidenceChartEquivLocalizedRowQuotient {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q r) :
    ExactRankIncidenceChart M rc ≃+*
      RectRowQuotient
        (localizedRectMatrix (matrixOnClosedRank (r := r) M)
          (minorClassInClosedRank M rc)) := by
  let e := incidenceAtMostEquivRectRowQuotientClosedRank (r := r) M
  let a := minorClassInIncidence M r r rc
  let f := minorClassInClosedRank M rc
  let N := matrixOnClosedRank (r := r) M
  have ha : e a = Ideal.Quotient.mk (rowIdealRect N) (MvPolynomial.C f) := by
    exact incidenceAtMostEquiv_minorClass M rc
  let eLoc := localizationAwayCongr e a
  rw [ha] at eLoc
  exact eLoc.trans (rectRowQuotientLocalizationEquiv N f)

                                                                                              
                                                            
noncomputable def exactRankChartPolynomialEquiv_of_injective {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (rc : MinorIndex p q r)
    (hrow : Function.Injective rc.1) (hcol : Function.Injective rc.2) :
    ExactRankIncidenceChart M rc ≃+*
      MvPolynomial (Fin (q - r)) (ExactRankBaseChart M rc) := by
  let f := minorClassInClosedRank M rc
  let N := localizedRectMatrix (matrixOnClosedRank (r := r) M) f
  let er := finSumComplEquivOfInjective rc.1 hrow
  let ec := finSumComplEquivOfInjective rc.2 hcol
  let P := reindexByMinorSelectors rc.1 rc.2 hrow hcol N
  have hdet : IsUnit (blockA P).det := by
    change IsUnit
      (blockA (reindexByMinorSelectors rc.1 rc.2 hrow hcol N)).det
    rw [det_blockA_reindexByMinorSelectors]
    change IsUnit (minorGeneratorRect N r rc)
    dsimp [N]
    rw [minorGeneratorRect_localizedRectMatrix,
      minorGeneratorRect_matrixOnClosedRank]
    exact IsLocalization.Away.algebraMap_isUnit f
  have hA : IsUnit (blockA P) := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  letI : Invertible (blockA P) := hA.invertible
  have hmin : ∀ (i : Fin (p - r)) (k : Fin (q - r)),
      (P.submatrix (rowsWithExtra i) (colsWithExtra k)).det = 0 := by
    intro i k
    have hz := exactRankLocalizedMatrix_succ_minor_eq_zero M rc
      (er ∘ rowsWithExtra i, ec ∘ colsWithExtra k)
    simpa [P, N, er, ec, reindexByMinorSelectors, Matrix.reindex_apply,
      Matrix.submatrix_submatrix, Function.comp_def, minorGeneratorRect] using hz
  have hS : blockD P - blockC P * ⅟(blockA P) * blockB P = 0 :=
    schur_eq_zero_of_leading_succ_minors P hmin
  let eReindex : RectRowQuotient N ≃+* BlockRowQuotient P := by
    change RectRowQuotient N ≃+* BlockRowQuotient (blockReindexMatrix N er ec)
    exact rectRowQuotientEquivBlockReindex N er ec
  exact (exactRankIncidenceChartEquivLocalizedRowQuotient M rc).trans
    (eReindex.trans (blockRowQuotientEquivTail P hS).toRingEquiv)

                                                                                                 
                                                                                   
def ExactRankChartPolynomialEquivStatement {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (hr : r ≤ min p q) : Prop :=
  ∀ rc : MinorIndex p q r,
    Nonempty
      (ExactRankIncidenceChart M rc ≃+*
        MvPolynomial (Fin (q - r)) (ExactRankBaseChart M rc))

                                                                                             
                                                                                                 
                                                                    
theorem exactRankChartPolynomialEquivStatement_proved {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (hr : r ≤ min p q) :
    ExactRankChartPolynomialEquivStatement M hr := by
  intro rc
  by_cases hrow : Function.Injective rc.1
  · by_cases hcol : Function.Injective rc.2
    · exact ⟨exactRankChartPolynomialEquiv_of_injective M rc hrow hcol⟩
    · exact ⟨exactRankChartPolynomialEquiv_of_minor_eq_zero M rc
        (minorGeneratorRect_eq_zero_of_not_injective_snd M rc hcol)⟩
  · exact ⟨exactRankChartPolynomialEquiv_of_minor_eq_zero M rc
      (minorGeneratorRect_eq_zero_of_not_injective_fst M rc hrow)⟩

                                                                
def ExactRankChartDimensionStatement {p q r : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (hr : r ≤ min p q) : Prop :=
  ∀ rc : MinorIndex p q r,
    ringKrullDim (ExactRankIncidenceChart M rc) =
      ringKrullDim (ExactRankBaseChart M rc) +
        (((q - r : ℕ) : WithBot ℕ∞))

                                                                                               
theorem exactRankChartDimensionStatement_of_polynomialEquiv
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) (hr : r ≤ min p q)
    (h : ExactRankChartPolynomialEquivStatement M hr) :
    ExactRankChartDimensionStatement M hr := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  intro rc
  let e := Classical.choice (h rc)
  calc
    ringKrullDim (ExactRankIncidenceChart M rc) =
        ringKrullDim (MvPolynomial (Fin (q - r)) (ExactRankBaseChart M rc)) :=
      ringKrullDim_eq_of_ringEquiv e
    _ = ringKrullDim (ExactRankBaseChart M rc) +
        (((q - r : ℕ) : WithBot ℕ∞)) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp

                                                                                          
theorem exactRankChartDimensionStatement_proved
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) (hr : r ≤ min p q) :
    ExactRankChartDimensionStatement M hr :=
  exactRankChartDimensionStatement_of_polynomialEquiv (K := K) M hr
    (exactRankChartPolynomialEquivStatement_proved M hr)

                                                                         
theorem iSup_add_eq_iSup_add_of_finite
    {α : Type*} [Finite α] [Nonempty α]
    (g : α → WithBot ℕ∞) (c : WithBot ℕ∞) :
    (⨆ a, g a) + c = ⨆ a, g a + c := by
  obtain ⟨a, ha⟩ : ∃ a, g a = ⨆ b, g b := exists_eq_ciSup_of_finite
  apply le_antisymm
  · rw [← ha]
    exact le_iSup (fun b ↦ g b + c) a
  · apply iSup_le
    intro b
    exact add_le_add_left (le_iSup g b) c

                                                                                      
                                                    
theorem iSup_ringKrullDim_exactRankIncidenceChart
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) (hr : r ≤ min p q) :
    (⨆ rc : MinorIndex p q r, ringKrullDim (ExactRankIncidenceChart M rc)) =
      exactRankBaseDimension M (r := r) +
        (((q - r : ℕ) : WithBot ℕ∞)) := by
  have hrp : r ≤ p := hr.trans (min_le_left p q)
  have hrq : r ≤ q := hr.trans (min_le_right p q)
  letI : Nonempty (MinorIndex p q r) :=
    ⟨(Fin.castLE hrp, Fin.castLE hrq)⟩
  let hdim := exactRankChartDimensionStatement_proved (K := K) M hr
  calc
    (⨆ rc : MinorIndex p q r, ringKrullDim (ExactRankIncidenceChart M rc)) =
        ⨆ rc : MinorIndex p q r,
          ringKrullDim (ExactRankBaseChart M rc) +
            (((q - r : ℕ) : WithBot ℕ∞)) := by
      apply iSup_congr
      exact hdim
    _ = exactRankBaseDimension M (r := r) +
          (((q - r : ℕ) : WithBot ℕ∞)) :=
      (iSup_add_eq_iSup_add_of_finite
        (fun rc : MinorIndex p q r ↦ ringKrullDim (ExactRankBaseChart M rc))
        (((q - r : ℕ) : WithBot ℕ∞))).symm

                                                                                                  
def rankStratifiedChartMaximum {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ℕ → WithBot ℕ∞
  | 0 => ringKrullDim (ClosedRankRing M 0) + q
  | r + 1 =>
      max (rankStratifiedChartMaximum M r)
        (⨆ rc : MinorIndex p q (r + 1),
          ringKrullDim (ExactRankIncidenceChart M rc))

                                                                                             
                                                                               
theorem rankStratifiedChartMaximum_succ_eq_max_exactRankBaseDimension_shift
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q r : ℕ} (M : Matrix (Fin p) (Fin q) B) (hr : r + 1 ≤ min p q) :
    rankStratifiedChartMaximum M (r + 1) =
      max (rankStratifiedChartMaximum M r)
        (exactRankBaseDimension M (r := r + 1) +
          (((q - (r + 1) : ℕ) : WithBot ℕ∞))) := by
  rw [rankStratifiedChartMaximum,
    iSup_ringKrullDim_exactRankIncidenceChart (K := K) M hr]

                                                                                            
                                                                                              
                                         
theorem ringKrullDim_incidenceAtMost_eq_rankStratifiedChartMaximum
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (r : ℕ) :
    ringKrullDim (IncidenceAtMostRing M r) = rankStratifiedChartMaximum M r := by
  induction r with
  | zero => exact ringKrullDim_incidenceAtMost_zero (K := K) M
  | succ r ih =>
      rw [ringKrullDim_incidenceAtMost_succ_eq_max (K := K) M, ih]
      rfl

                                                                                                
noncomputable def rectRowQuotientEquivIncidenceAtMostMax {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    RectRowQuotient M ≃+* IncidenceAtMostRing M (min p q) := by
  apply Ideal.quotEquivOfEq
  unfold incidenceAtMostIdeal
  rw [minorIdealRect_min_succ_eq_bot]
  simp

                                                                                           
                                                                                                 
                                                                                     
theorem ringKrullDim_rectRowQuotient_eq_rankStratifiedChartMaximum
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (RectRowQuotient M) =
      rankStratifiedChartMaximum M (min p q) := by
  calc
    ringKrullDim (RectRowQuotient M) =
        ringKrullDim (IncidenceAtMostRing M (min p q)) :=
      ringKrullDim_eq_of_ringEquiv (rectRowQuotientEquivIncidenceAtMostMax M)
    _ = rankStratifiedChartMaximum M (min p q) :=
      ringKrullDim_incidenceAtMost_eq_rankStratifiedChartMaximum (K := K) M _

                                                                                            
                                                                                                 
theorem ringKrullDim_rectRowQuotient_add_eq_rightShiftedRankMaximum
    {K : Type u} [Field K] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (RectRowQuotient M) + p = rightShiftedRankMaximum M := by
  rw [ringKrullDim_rectRowQuotient_eq_rankStratifiedChartMaximum (K := K) M]
  let d : ℕ → WithBot ℕ∞ := fun r ↦ ringKrullDim (ClosedRankRing M r)
  let e : ℕ → WithBot ℕ∞ := fun r ↦ exactRankBaseDimension M (r := r)
  let A : ℕ → WithBot ℕ∞ := rankStratifiedChartMaximum M
  have hA0 : A 0 = d 0 + (q : WithBot ℕ∞) := by
    rfl
  have hA : ∀ r, r < min p q →
      A (r + 1) =
        max (A r)
          (e (r + 1) + ((q - (r + 1) : ℕ) : WithBot ℕ∞)) := by
    intro r hr
    exact rankStratifiedChartMaximum_succ_eq_max_exactRankBaseDimension_shift
      (K := K) M (Nat.lt_iff_add_one_le.mp hr)
  have hd : ∀ r, r < min p q →
      d (r + 1) = max (d r) (e (r + 1)) := by
    intro r _
    exact ringKrullDim_closedRankRing_succ_eq_max_exactRankBaseDimension
      (K := K) M
  have hrec := recurrence_add_eq_iSup_closedShift_add d e A (min p q) p q
    (min_le_right p q) hA0 hA hd
  simpa [A, d, e, rightShiftedRankMaximum] using hrec

end RankFiltrationRecurrence

section RankStratifiedFormula

variable {B : Type v} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

include K

                                                                        
def RankStratifiedDimensionFormula {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) : Prop :=
  ringKrullDim (RectRowQuotient M) + p = rightShiftedRankMaximum M

                                                                                    
theorem rankStratifiedDimensionFormula_proved {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    RankStratifiedDimensionFormula M :=
  ringKrullDim_rectRowQuotient_add_eq_rightShiftedRankMaximum (K := K) M

                                                                                            
                                                                              
theorem rankStratifiedDimensionFormula_iff_transpose {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    RankStratifiedDimensionFormula M.transpose ↔
      ringKrullDim (RectRowQuotient M.transpose) + q = rightShiftedRankMaximum M := by
  rw [RankStratifiedDimensionFormula, rightShiftedRankMaximum_transpose]

                                                                                      
theorem ringKrullDim_rectRowQuotient_add_eq_transpose_rankStratified {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (RectRowQuotient M) + p =
      ringKrullDim (RectRowQuotient M.transpose) + q := by
  calc
    ringKrullDim (RectRowQuotient M) + p = rightShiftedRankMaximum M :=
      ringKrullDim_rectRowQuotient_add_eq_rightShiftedRankMaximum (K := K) M
    _ = rightShiftedRankMaximum M.transpose :=
      (rightShiftedRankMaximum_transpose M).symm
    _ = ringKrullDim (RectRowQuotient M.transpose) + q :=
      (ringKrullDim_rectRowQuotient_add_eq_rightShiftedRankMaximum
        (K := K) M.transpose).symm

end RankStratifiedFormula

end

end MatrixSubspace.Geometry.RankStratifiedIncidenceExchange
