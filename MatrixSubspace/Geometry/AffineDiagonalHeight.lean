import MatrixSubspace.Geometry.AffineIncidence
import MatrixSubspace.Geometry.LocalDimension
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.Ideal

set_option autoImplicit false

   
                                               

                                                                                               
                                                                                            
                                                                                               
                                           
  

open scoped BigOperators

namespace MatrixSubspace.Geometry

universe u v w

variable {K : Type u} [Field K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

                                       
def affineVertex : BiconeIndex ι → K := fun _ => 0

                                                                       
noncomputable def affineVertexIdeal :
    Ideal (MvPolynomial (BiconeIndex ι) K) :=
  MvPolynomial.vanishingIdeal K ({affineVertex (K := K) (ι := ι)} :
    Set (BiconeIndex ι → K))

@[simp]
theorem eval_diagonalPolynomial_affineVertex (i : ι) :
    MvPolynomial.eval (affineVertex (K := K) (ι := ι))
        (diagonalPolynomial (K := K) i) = 0 := by
  rw [eval_diagonalPolynomial]
  simp [leftCoordinates, rightCoordinates, affineVertex]

theorem diagonalPolynomial_mem_affineVertexIdeal (i : ι) :
    diagonalPolynomial (K := K) i ∈ affineVertexIdeal (K := K) (ι := ι) := by
  rw [affineVertexIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  simpa only [MvPolynomial.aeval_eq_eval] using
    eval_diagonalPolynomial_affineVertex (K := K) i

theorem affineDiagonalIdeal_le_affineVertexIdeal :
    affineDiagonalIdeal (K := K) (ι := ι) ≤ affineVertexIdeal (K := K) (ι := ι) := by
  rw [affineDiagonalIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact diagonalPolynomial_mem_affineVertexIdeal (K := K) i

omit [Fintype ι] [DecidableEq ι] in
theorem affineVertexIdeal_isPrime :
    (affineVertexIdeal (K := K) (ι := ι)).IsPrime := by
  rw [affineVertexIdeal]
  infer_instance

omit [Fintype ι] [DecidableEq ι] in
theorem affineVertexIdeal_isMaximal :
    (affineVertexIdeal (K := K) (ι := ι)).IsMaximal := by
  rw [affineVertexIdeal]
  infer_instance

                                                                                           
          
structure AffineComponentAtVertex where
  ideal : Ideal (MvPolynomial (BiconeIndex ι) K)
  isPrime : ideal.IsPrime
  le_vertex : ideal ≤ affineVertexIdeal (K := K) (ι := ι)

attribute [instance] AffineComponentAtVertex.isPrime

                                                                           
noncomputable def affineVertexIdealMod
    (C : AffineComponentAtVertex (K := K) (ι := ι)) :
    Ideal (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) :=
  (affineVertexIdeal (K := K) (ι := ι)).map (Ideal.Quotient.mk C.ideal)

noncomputable instance affineVertexIdealMod_isPrime
    (C : AffineComponentAtVertex (K := K) (ι := ι)) :
    (affineVertexIdealMod C).IsPrime := by
  letI : (affineVertexIdeal (K := K) (ι := ι)).IsPrime :=
    affineVertexIdeal_isPrime (K := K) (ι := ι)
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  simpa only [Ideal.mk_ker] using C.le_vertex

                                                                                       
abbrev AffineVertexLocalRing
    (C : AffineComponentAtVertex (K := K) (ι := ι)) :=
  Localization.AtPrime (affineVertexIdealMod C)

                                                                                               
noncomputable def localDiagonalElement
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    (i : ι) : L :=
  algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L
    (Ideal.Quotient.mk C.ideal (diagonalPolynomial (K := K) i))

                                                                                                
                                                                   
noncomputable def localDiagonalFinset
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L] :
    Finset L := by
  classical
  exact Finset.univ.image (localDiagonalElement C L)

omit [DecidableEq ι] in
theorem card_localDiagonalFinset_le
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L] :
    (localDiagonalFinset C L).card ≤ Fintype.card ι := by
  classical
  exact Finset.card_image_le.trans_eq Finset.card_univ

omit [DecidableEq ι] in
                                                                                              
                                        
theorem span_localDiagonalFinset_eq_map
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L] :
    Ideal.span (localDiagonalFinset C L : Set L) =
      ((affineDiagonalIdeal (K := K) (ι := ι)).map (Ideal.Quotient.mk C.ideal)).map
        (algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L) := by
  classical
  simp only [localDiagonalFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    localDiagonalElement, affineDiagonalIdeal, Ideal.map_span, Set.image_image]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨diagonalPolynomial (K := K) i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

                                                                                               
                                                               
theorem ringKrullDim_quotient_le_zero_of_radical_eq_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hrad : I.radical = IsLocalRing.maximalIdeal R) :
    ringKrullDim (R ⧸ I) ≤ 0 := by
  apply Ring.krullDimLE_iff.mp
  rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
  intro p hp
  have hmax_le : IsLocalRing.maximalIdeal R ≤ p := by
    rw [← hrad]
    exact hp.isPrime.radical_le_iff.mpr hp.le
  have hp_le : p ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal hp.isPrime.ne_top
  rw [le_antisymm hp_le hmax_le]
  exact IsLocalRing.maximalIdeal.isMaximal R

                                                                                               
theorem localDiagonalElement_mem_maximalIdeal
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)] [IsLocalRing L] (i : ι) :
    localDiagonalElement C L i ∈ IsLocalRing.maximalIdeal L := by
  change algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L
    (Ideal.Quotient.mk C.ideal (diagonalPolynomial (K := K) i)) ∈
      IsLocalRing.maximalIdeal L
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L (affineVertexIdealMod C)]
  exact Ideal.mem_map_of_mem _ <|
    diagonalPolynomial_mem_affineVertexIdeal (K := K) i

                                                                                             
            
theorem ringKrullDim_localDiagonalQuotient_pos
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    0 < ringKrullDim (L ⧸ Ideal.span (localDiagonalFinset C L : Set L)) := by
  classical
  apply local_ringKrullDim_quotient_pos_of_card_lt
  · intro x hx
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
    rw [localDiagonalFinset, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact localDiagonalElement_mem_maximalIdeal C L i
  · exact lt_of_le_of_lt (by
      exact_mod_cast card_localDiagonalFinset_le C L) hdim

omit [DecidableEq ι] in
                                                                                               
                                                                                               
theorem radical_span_localDiagonalFinset_eq_maximalIdeal_of_global
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)]
    (hrad : (C.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι)).radical =
      affineVertexIdeal (K := K) (ι := ι)) :
    (Ideal.span (localDiagonalFinset C L : Set L)).radical =
      IsLocalRing.maximalIdeal L := by
  let q := Ideal.Quotient.mk C.ideal
  let f := algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L
  have hker : RingHom.ker q ≤ C.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι) := by
    rw [Ideal.mk_ker]
    exact le_sup_left
  have hmap := Ideal.map_radical_of_surjective
    (f := q) Ideal.Quotient.mk_surjective hker
  rw [hrad, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at hmap
  have hquot :
      ((affineDiagonalIdeal (K := K) (ι := ι)).map q).radical =
        affineVertexIdealMod C := by
    exact hmap.symm
  rw [span_localDiagonalFinset_eq_map]
  calc
    (((affineDiagonalIdeal (K := K) (ι := ι)).map q).map f).radical =
        ((affineDiagonalIdeal (K := K) (ι := ι)).map q).radical.map f :=
      (IsLocalization.map_radical (affineVertexIdealMod C).primeCompl L _).symm
    _ = (affineVertexIdealMod C).map f := congrArg (fun I :
        Ideal (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) => I.map f) hquot
    _ = IsLocalRing.maximalIdeal L :=
      IsLocalization.AtPrime.map_eq_maximalIdeal (affineVertexIdealMod C) L

                                                                                                 
                         
theorem radical_component_sup_diagonal_ne_affineVertexIdeal
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    (C.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι)).radical ≠
      affineVertexIdeal (K := K) (ι := ι) := by
  intro hrad
  have hpos := ringKrullDim_localDiagonalQuotient_pos C L hdim
  have hlocal :=
    radical_span_localDiagonalFinset_eq_maximalIdeal_of_global C L hrad
  have hzero := ringKrullDim_quotient_le_zero_of_radical_eq_maximalIdeal
    (Ideal.span (localDiagonalFinset C L : Set L)) hlocal
  exact (not_lt_of_ge hzero) hpos

omit [DecidableEq ι] in
                                                                                              
                                                  
theorem exists_nonvertex_mem_zeroLocus_of_radical_ne
    [IsAlgClosed K] (J : Ideal (MvPolynomial (BiconeIndex ι) K))
    (hJ : J ≤ affineVertexIdeal (K := K) (ι := ι))
    (hrad : J.radical ≠ affineVertexIdeal (K := K) (ι := ι)) :
    ∃ z : BiconeIndex ι → K,
      z ∈ MvPolynomial.zeroLocus K J ∧ z ≠ affineVertex (K := K) (ι := ι) := by
  classical
  by_contra! h
  have hzero : MvPolynomial.zeroLocus K J =
      ({affineVertex (K := K) (ι := ι)} : Set (BiconeIndex ι → K)) := by
    apply Set.Subset.antisymm
    · intro z hz
      exact Set.mem_singleton_iff.mpr (h z hz)
    · rintro z rfl
      intro p hp
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff
        (k := K) (x := affineVertex (K := K) (ι := ι)) p).mp (hJ hp)
  apply hrad
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) J, hzero]
  rfl

                                                                                            
                                                                              
theorem exists_nonvertex_mem_component_inter_diagonal
    [IsAlgClosed K] (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    ∃ z : BiconeIndex ι → K,
      z ∈ MvPolynomial.zeroLocus K C.ideal ∩
          MvPolynomial.zeroLocus K (affineDiagonalIdeal (K := K) (ι := ι)) ∧
        z ≠ affineVertex (K := K) (ι := ι) := by
  obtain ⟨z, hz, hne⟩ := exists_nonvertex_mem_zeroLocus_of_radical_ne
    (C.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι))
    (sup_le C.le_vertex affineDiagonalIdeal_le_affineVertexIdeal)
    (radical_component_sup_diagonal_ne_affineVertexIdeal C L hdim)
  refine ⟨z, ⟨?_, ?_⟩, hne⟩
  · exact MvPolynomial.zeroLocus_anti_mono le_sup_left hz
  · exact MvPolynomial.zeroLocus_anti_mono le_sup_right hz

                                                                                               
            
theorem exists_nonzero_pair_mem_component_zeroLocus
    [IsAlgClosed K] (C : AffineComponentAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    ∃ x : ι → K, x ≠ 0 ∧
      pairCoordinates x x ∈ MvPolynomial.zeroLocus K C.ideal := by
  obtain ⟨z, hz, hne⟩ := exists_nonvertex_mem_component_inter_diagonal C L hdim
  have hdiag : leftCoordinates z = rightCoordinates z :=
    (mem_zeroLocus_affineDiagonalIdeal_iff z).mp hz.2
  have hz_eq : z = pairCoordinates (leftCoordinates z) (leftCoordinates z) := by
    calc
      z = pairCoordinates (leftCoordinates z) (rightCoordinates z) :=
        (pairCoordinates_left_right z).symm
      _ = pairCoordinates (leftCoordinates z) (leftCoordinates z) := by rw [hdiag]
  refine ⟨leftCoordinates z, ?_, ?_⟩
  · intro hx
    apply hne
    rw [hz_eq]
    funext s
    cases s <;> simp [pairCoordinates, affineVertex, hx]
  · rw [← hz_eq]
    exact hz.1

                                                                                          
                                                                              
theorem exists_nonzero_common_quadratic_zero_of_localDimension_gt
    [IsAlgClosed K] {σ : Type w} (A : σ → Matrix ι ι K)
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (hA : affineIncidenceIdeal A ≤ C.ideal)
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ C.ideal) L]
    [IsLocalization.AtPrime L (affineVertexIdealMod C)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    ∃ x : ι → K, x ≠ 0 ∧
      ∀ a : σ, dotProduct x (Matrix.mulVec (A a) x) = 0 := by
  obtain ⟨x, hx, hxC⟩ := exists_nonzero_pair_mem_component_zeroLocus C L hdim
  refine ⟨x, hx, ?_⟩
  have hxA : pairCoordinates x x ∈
      MvPolynomial.zeroLocus K (affineIncidenceIdeal A) :=
    MvPolynomial.zeroLocus_anti_mono hA hxC
  simpa using (mem_zeroLocus_affineIncidenceIdeal_iff A (pairCoordinates x x)).mp hxA

                                                            
theorem exists_nonzero_pair_mem_component_zeroLocus_atPrime
    [IsAlgClosed K] (C : AffineComponentAtVertex (K := K) (ι := ι))
    (hdim : (Fintype.card ι : WithBot ℕ∞) <
      ringKrullDim (AffineVertexLocalRing C)) :
    ∃ x : ι → K, x ≠ 0 ∧
      pairCoordinates x x ∈ MvPolynomial.zeroLocus K C.ideal := by
  exact exists_nonzero_pair_mem_component_zeroLocus C (AffineVertexLocalRing C) hdim

                                                  
theorem exists_nonzero_common_quadratic_zero_atPrime
    [IsAlgClosed K] {σ : Type w} (A : σ → Matrix ι ι K)
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (hA : affineIncidenceIdeal A ≤ C.ideal)
    (hdim : (Fintype.card ι : WithBot ℕ∞) <
      ringKrullDim (AffineVertexLocalRing C)) :
    ∃ x : ι → K, x ≠ 0 ∧
      ∀ a : σ, dotProduct x (Matrix.mulVec (A a) x) = 0 := by
  exact exists_nonzero_common_quadratic_zero_of_localDimension_gt
    A C hA (AffineVertexLocalRing C) hdim

                                                                                    
                               
theorem exists_nonzero_common_quadratic_zero_atPrime_of_succ_le
    [IsAlgClosed K] {σ : Type w} (A : σ → Matrix ι ι K)
    (C : AffineComponentAtVertex (K := K) (ι := ι))
    (hA : affineIncidenceIdeal A ≤ C.ideal)
    (hdim : ((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (AffineVertexLocalRing C)) :
    ∃ x : ι → K, x ≠ 0 ∧
      ∀ a : σ, dotProduct x (Matrix.mulVec (A a) x) = 0 := by
  apply exists_nonzero_common_quadratic_zero_atPrime A C hA
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (Fintype.card ι)) hdim

end MatrixSubspace.Geometry
