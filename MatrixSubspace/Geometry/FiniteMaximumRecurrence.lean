import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Order

set_option autoImplicit false

   
                           

                                                                                            
                                                                                             
                                                                                             
                                                                                             
                                      
  

namespace MatrixSubspace.Geometry.FiniteMaximumRecurrence

open scoped ENat

                                                                             
private theorem add_natCast_sub_succ_le_add_natCast_sub
    (a : WithBot ℕ∞) {q r : ℕ} :
    a + ((q - (r + 1) : ℕ) : WithBot ℕ∞) ≤
      a + ((q - r : ℕ) : WithBot ℕ∞) := by
  exact add_le_add_right
    (by exact_mod_cast (Nat.sub_le_sub_left (Nat.le_succ r) q)) a

                                                                                 
theorem recurrence_eq_iSup_closedShift
    (d e A : ℕ → WithBot ℕ∞) (n q : ℕ) (hnq : n ≤ q)
    (hA0 : A 0 = d 0 + (q : WithBot ℕ∞))
    (hA : ∀ r, r < n →
      A (r + 1) =
        max (A r)
          (e (r + 1) + ((q - (r + 1) : ℕ) : WithBot ℕ∞)))
    (hd : ∀ r, r < n → d (r + 1) = max (d r) (e (r + 1))) :
    A n =
      ⨆ r : Fin (n + 1),
        d r.1 + ((q - r.1 : ℕ) : WithBot ℕ∞) := by
  induction n with
  | zero =>
      rw [hA0]
      apply le_antisymm
      · simpa using
          (le_iSup
            (fun r : Fin 1 ↦ d r.1 + ((q - r.1 : ℕ) : WithBot ℕ∞)) 0)
      · apply iSup_le
        intro r
        simpa using (le_refl (d 0 + (q : WithBot ℕ∞)))
  | succ n ih =>
      have hnq' : n ≤ q := le_trans (Nat.le_succ n) hnq
      have ih' :
          A n =
            ⨆ r : Fin (n + 1),
              d r.1 + ((q - r.1 : ℕ) : WithBot ℕ∞) :=
        ih hnq'
          (fun r hr ↦ hA r (lt_trans hr (Nat.lt_succ_self n)))
          (fun r hr ↦ hd r (lt_trans hr (Nat.lt_succ_self n)))
      rw [hA n (Nat.lt_succ_self n)]
      apply le_antisymm
      · apply max_le
        · rw [ih']
          apply iSup_le
          intro r
          exact (le_iSup
            (fun s : Fin (n + 2) ↦
              d s.1 + ((q - s.1 : ℕ) : WithBot ℕ∞)) r.castSucc)
        · have he : e (n + 1) ≤ d (n + 1) := by
            rw [hd n (Nat.lt_succ_self n)]
            exact le_max_right _ _
          have hterm :
              e (n + 1) + ((q - (n + 1) : ℕ) : WithBot ℕ∞) ≤
                d (n + 1) + ((q - (n + 1) : ℕ) : WithBot ℕ∞) :=
            by simpa [add_comm] using
              add_le_add_right he ((q - (n + 1) : ℕ) : WithBot ℕ∞)
          exact hterm.trans (by
            simpa using
              (le_iSup
                (fun s : Fin (n + 2) ↦
                  d s.1 + ((q - s.1 : ℕ) : WithBot ℕ∞)) (Fin.last (n + 1))))
      · apply iSup_le
        intro r
        by_cases hr : r.1 < n + 1
        · let s : Fin (n + 1) := ⟨r.1, hr⟩
          have hs :
              d r.1 + ((q - r.1 : ℕ) : WithBot ℕ∞) ≤ A n := by
            rw [ih']
            exact le_iSup (fun t : Fin (n + 1) ↦
              d t.1 + ((q - t.1 : ℕ) : WithBot ℕ∞)) s
          exact hs.trans (le_max_left _ _)
        · have hrval : r.1 = n + 1 := by
            apply Nat.le_antisymm
            · exact Nat.le_of_lt_succ (by simpa [Nat.add_assoc] using r.isLt)
            · exact Nat.le_of_not_gt hr
          rw [hrval]
          rw [hd n (Nat.lt_succ_self n)]
          rw [← max_add_add_right]
          apply max_le
          · have hdn :
                d n + ((q - n : ℕ) : WithBot ℕ∞) ≤ A n := by
              rw [ih']
              exact le_iSup
                (fun s : Fin (n + 1) ↦
                  d s.1 + ((q - s.1 : ℕ) : WithBot ℕ∞)) (Fin.last n)
            exact (add_natCast_sub_succ_le_add_natCast_sub (d n)).trans
              (hdn.trans (le_max_left _ _))
          · exact le_max_right _ _

                                                                                               
theorem iSup_add_natCast_eq_iSup_add_natCast
    {n : ℕ} (f : Fin (n + 1) → WithBot ℕ∞) (p : ℕ) :
    (⨆ r, f r) + (p : WithBot ℕ∞) =
      ⨆ r, f r + (p : WithBot ℕ∞) := by
  obtain ⟨r, hr⟩ : ∃ r, f r = ⨆ s, f s := exists_eq_ciSup_of_finite
  apply le_antisymm
  · rw [← hr]
    exact le_iSup (fun s ↦ f s + (p : WithBot ℕ∞)) r
  · apply iSup_le
    intro s
    exact add_le_add_left (le_iSup f s) _

                                                                       
theorem recurrence_add_eq_iSup_closedShift_add
    (d e A : ℕ → WithBot ℕ∞) (n p q : ℕ) (hnq : n ≤ q)
    (hA0 : A 0 = d 0 + (q : WithBot ℕ∞))
    (hA : ∀ r, r < n →
      A (r + 1) =
        max (A r)
          (e (r + 1) + ((q - (r + 1) : ℕ) : WithBot ℕ∞)))
    (hd : ∀ r, r < n → d (r + 1) = max (d r) (e (r + 1))) :
    A n + (p : WithBot ℕ∞) =
      ⨆ r : Fin (n + 1),
        d r.1 + ((((q - r.1) + p : ℕ)) : WithBot ℕ∞) := by
  rw [recurrence_eq_iSup_closedShift d e A n q hnq hA0 hA hd,
    iSup_add_natCast_eq_iSup_add_natCast]
  apply iSup_congr
  intro r
  simp only [← Nat.cast_add, add_assoc]

end MatrixSubspace.Geometry.FiniteMaximumRecurrence
