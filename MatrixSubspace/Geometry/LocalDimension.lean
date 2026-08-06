import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

set_option autoImplicit false

   
                                                        

                                                                                               
                                                                                              
                                                                                             
                                                                                                
                                              
  

namespace MatrixSubspace.Geometry

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

                                                                                                
                                                                              
theorem ringKrullDim_le_card_of_quotient_le_zero (s : Finset R)
    (hs : (s : Set R) ⊆ Ring.jacobson R)
    (hzero : ringKrullDim (R ⧸ Ideal.span (s : Set R)) ≤ 0) :
    ringKrullDim R ≤ s.card := by
  calc
    ringKrullDim R ≤
        ringKrullDim (R ⧸ Ideal.span (s : Set R)) + s.card :=
      ringKrullDim_le_ringKrullDim_quotient_add_card s hs
    _ ≤ 0 + s.card := add_le_add hzero le_rfl
    _ = s.card := by simp

                                                                               
                                 
theorem ringKrullDim_quotient_pos_of_card_lt (s : Finset R)
    (hs : (s : Set R) ⊆ Ring.jacobson R)
    (hdim : (s.card : WithBot ℕ∞) < ringKrullDim R) :
    0 < ringKrullDim (R ⧸ Ideal.span (s : Set R)) := by
  by_contra h
  exact (not_le_of_gt hdim)
    (ringKrullDim_le_card_of_quotient_le_zero s hs (le_of_not_gt h))

                                                                                                 
                        
theorem local_ringKrullDim_quotient_pos_of_card_lt [IsLocalRing R] (s : Finset R)
    (hs : ∀ x ∈ s, ¬ IsUnit x)
    (hdim : (s.card : WithBot ℕ∞) < ringKrullDim R) :
    0 < ringKrullDim (R ⧸ Ideal.span (s : Set R)) := by
  apply ringKrullDim_quotient_pos_of_card_lt s
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro x hx
    change x ∈ IsLocalRing.maximalIdeal R
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hs x hx
  · exact hdim

end MatrixSubspace.Geometry
