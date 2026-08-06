import MatrixSubspace.Geometry.AffineDomainLocalizationDimension

set_option autoImplicit false

   
                                                        

                                                                                                
                                                                                              
                                                                                           
                                    
   

namespace MatrixSubspace.Geometry.AffineFiniteCoverDimension

open MatrixSubspace.HomogeneousVertexDimension
open MatrixSubspace.Geometry.AffineDomainLocalizationDimension

universe u v w

variable {K : Type u} {R : Type v} {S : Type w}

                                                              
theorem ringKrullDim_localizationAway_le [CommRing R] (f : R) :
    ringKrullDim (Localization.Away f) ≤ ringKrullDim R := by
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  letI : P.IsPrime := hP
  calc
    (P.height : WithBot ℕ∞) = ((P.under R).height : WithBot ℕ∞) :=
      congrArg (fun e : ℕ∞ => (e : WithBot ℕ∞))
        (IsLocalization.height_under (Submonoid.powers f) P).symm
    _ ≤ ringKrullDim R := Ideal.height_le_ringKrullDim_of_isPrime

                                                                                                 
                                 
theorem ringKrullDim_le_of_quotient_span_and_localizationAway_le
    [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (F : Finset R) (d : WithBot ℕ∞)
    (hclosed : ringKrullDim (R ⧸ Ideal.span (F : Set R)) ≤ d)
    (hopen : ∀ f ∈ F, ringKrullDim (Localization.Away f) ≤ d) :
    ringKrullDim R ≤ d := by
  apply ringKrullDim_le_of_minimalPrime_quotient_le
  intro p hp
  letI : p.IsPrime := hp.isPrime
  by_cases hFp : ∀ f ∈ F, f ∈ p
  · have hspan : Ideal.span (F : Set R) ≤ p := Ideal.span_le.mpr hFp
    let qmap : (R ⧸ Ideal.span (F : Set R)) →+* (R ⧸ p) :=
      Ideal.quotientMap p (RingHom.id R) (by simpa using hspan)
    have hsurj : Function.Surjective qmap :=
      Ideal.quotientMap_surjective Function.surjective_id
    exact (ringKrullDim_le_of_surjective qmap hsurj).trans hclosed
  · push Not at hFp
    obtain ⟨f, hfF, hfp⟩ := hFp
    let A := R ⧸ p
    let s : A := Ideal.Quotient.mk p f
    have hs : s ≠ 0 := by
      intro hs0
      exact hfp (Ideal.Quotient.eq_zero_iff_mem.mp hs0)
    let locMap : Localization.Away f →+* Localization.Away s :=
      IsLocalization.Away.map (Localization.Away f) (Localization.Away s)
        (Ideal.Quotient.mk p) f
    have hlocSurj : Function.Surjective locMap := by
      rw [IsLocalization.Away.map_surjective_iff]
      intro a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨b, 0, by simp⟩
    calc
      ringKrullDim (R ⧸ p) = ringKrullDim (Localization.Away s) :=
        (ringKrullDim_localizationAway_eq (K := K) s hs).symm
      _ ≤ ringKrullDim (Localization.Away f) :=
        ringKrullDim_le_of_surjective locMap hlocSurj
      _ ≤ d := hopen f hfF

                                                                                                 
                                                                
theorem ringKrullDim_eq_of_finite_principal_cover
    {α : Type*} [Fintype α]
    [Field K]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    (f : α → R) (g : α → S)
    (hclosed : ringKrullDim (R ⧸ Ideal.span (Set.range f)) =
      ringKrullDim (S ⧸ Ideal.span (Set.range g)))
    (hopen : ∀ a : α, ringKrullDim (Localization.Away (f a)) =
      ringKrullDim (Localization.Away (g a))) :
    ringKrullDim R = ringKrullDim S := by
  classical
  apply le_antisymm
  · apply ringKrullDim_le_of_quotient_span_and_localizationAway_le
      (K := K) (Finset.univ.image f) (ringKrullDim S)
    · have heq : (Finset.univ.image f : Set R) = Set.range f := by ext; simp
      rw [heq, hclosed]
      exact ringKrullDim_quotient_le (Ideal.span (Set.range g))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [hopen a]
      exact ringKrullDim_localizationAway_le (g a)
  · apply ringKrullDim_le_of_quotient_span_and_localizationAway_le
      (K := K) (Finset.univ.image g) (ringKrullDim R)
    · have heq : (Finset.univ.image g : Set S) = Set.range g := by ext; simp
      rw [heq, hclosed.symm]
      exact ringKrullDim_quotient_le (Ideal.span (Set.range f))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [(hopen a).symm]
      exact ringKrullDim_localizationAway_le (f a)

                                                                                                  
theorem ringKrullDim_eq_of_finite_principal_cover_equivs
    {α : Type*} [Fintype α]
    [Field K]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    (f : α → R) (g : α → S)
    (hclosed :
      (R ⧸ Ideal.span (Set.range f)) ≃+* (S ⧸ Ideal.span (Set.range g)))
    (hopen : ∀ a : α,
      Localization.Away (f a) ≃+* Localization.Away (g a)) :
    ringKrullDim R = ringKrullDim S :=
  ringKrullDim_eq_of_finite_principal_cover (K := K) f g
    (ringKrullDim_eq_of_ringEquiv hclosed)
    (fun a => ringKrullDim_eq_of_ringEquiv (hopen a))

end MatrixSubspace.Geometry.AffineFiniteCoverDimension
