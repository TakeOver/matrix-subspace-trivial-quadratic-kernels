import MatrixSubspace.Geometry.AffineDiagonalHeight

set_option autoImplicit false

   
                                                     

                                                                                                 
                                                                                                  
                                                                                                  
  

namespace MatrixSubspace.Geometry

universe u v w

variable {K : Type u} [Field K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

                                                                         
structure AffineIdealAtVertex where
  ideal : Ideal (MvPolynomial (BiconeIndex ι) K)
  le_vertex : ideal ≤ affineVertexIdeal (K := K) (ι := ι)

                                                                                 
noncomputable def affineIdealVertexMod (D : AffineIdealAtVertex (K := K) (ι := ι)) :
    Ideal (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) :=
  (affineVertexIdeal (K := K) (ι := ι)).map (Ideal.Quotient.mk D.ideal)

noncomputable instance affineIdealVertexMod_isMaximal
    (D : AffineIdealAtVertex (K := K) (ι := ι)) :
    (affineIdealVertexMod D).IsMaximal := by
  letI : (affineVertexIdeal (K := K) (ι := ι)).IsMaximal :=
    affineVertexIdeal_isMaximal (K := K) (ι := ι)
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
  simpa only [Ideal.mk_ker] using D.le_vertex

noncomputable instance affineIdealVertexMod_isPrime
    (D : AffineIdealAtVertex (K := K) (ι := ι)) :
    (affineIdealVertexMod D).IsPrime :=
  (affineIdealVertexMod_isMaximal D).isPrime

                                                                            
abbrev AffineIdealVertexLocalRing
    (D : AffineIdealAtVertex (K := K) (ι := ι)) :=
  Localization.AtPrime (affineIdealVertexMod D)

                                                                                  
noncomputable def affineIdealLocalDiagonalElement
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L]
    (i : ι) : L :=
  algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L
    (Ideal.Quotient.mk D.ideal (diagonalPolynomial (K := K) i))

                                                         
noncomputable def affineIdealLocalDiagonalFinset
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L] : Finset L := by
  classical
  exact Finset.univ.image (affineIdealLocalDiagonalElement D L)

omit [DecidableEq ι] in
theorem card_affineIdealLocalDiagonalFinset_le
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L] :
    (affineIdealLocalDiagonalFinset D L).card ≤ Fintype.card ι := by
  classical
  exact Finset.card_image_le.trans_eq Finset.card_univ

omit [DecidableEq ι] in
theorem span_affineIdealLocalDiagonalFinset_eq_map
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L] :
    Ideal.span (affineIdealLocalDiagonalFinset D L : Set L) =
      ((affineDiagonalIdeal (K := K) (ι := ι)).map
        (Ideal.Quotient.mk D.ideal)).map
          (algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L) := by
  classical
  simp only [affineIdealLocalDiagonalFinset, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, affineIdealLocalDiagonalElement, affineDiagonalIdeal,
    Ideal.map_span, Set.image_image]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨diagonalPolynomial (K := K) i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem affineIdealLocalDiagonalElement_mem_maximalIdeal
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L]
    [IsLocalization.AtPrime L (affineIdealVertexMod D)] (i : ι) :
    affineIdealLocalDiagonalElement D L i ∈ IsLocalRing.maximalIdeal L := by
  change algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L
    (Ideal.Quotient.mk D.ideal (diagonalPolynomial (K := K) i)) ∈
      IsLocalRing.maximalIdeal L
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L (affineIdealVertexMod D)]
  exact Ideal.mem_map_of_mem _ (diagonalPolynomial_mem_affineVertexIdeal (K := K) i)

                                                                                             
                                                      
theorem ringKrullDim_affineIdealDiagonalQuotient_pos
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L]
    [IsLocalization.AtPrime L (affineIdealVertexMod D)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    0 < ringKrullDim
      (L ⧸ Ideal.span (affineIdealLocalDiagonalFinset D L : Set L)) := by
  classical
  apply local_ringKrullDim_quotient_pos_of_card_lt
  · intro x hx
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
    rw [affineIdealLocalDiagonalFinset, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact affineIdealLocalDiagonalElement_mem_maximalIdeal D L i
  · exact lt_of_le_of_lt (by
      exact_mod_cast card_affineIdealLocalDiagonalFinset_le D L) hdim

omit [DecidableEq ι] in
theorem radical_span_affineIdealLocalDiagonalFinset_eq_maximalIdeal_of_global
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L]
    [IsLocalization.AtPrime L (affineIdealVertexMod D)]
    (hrad : (D.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι)).radical =
      affineVertexIdeal (K := K) (ι := ι)) :
    (Ideal.span (affineIdealLocalDiagonalFinset D L : Set L)).radical =
      IsLocalRing.maximalIdeal L := by
  let q := Ideal.Quotient.mk D.ideal
  let f := algebraMap (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L
  have hker : RingHom.ker q ≤ D.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι) := by
    rw [Ideal.mk_ker]
    exact le_sup_left
  have hmap := Ideal.map_radical_of_surjective
    (f := q) Ideal.Quotient.mk_surjective hker
  rw [hrad, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at hmap
  have hquot :
      ((affineDiagonalIdeal (K := K) (ι := ι)).map q).radical =
        affineIdealVertexMod D := hmap.symm
  rw [span_affineIdealLocalDiagonalFinset_eq_map]
  calc
    (((affineDiagonalIdeal (K := K) (ι := ι)).map q).map f).radical =
        ((affineDiagonalIdeal (K := K) (ι := ι)).map q).radical.map f :=
      (IsLocalization.map_radical (affineIdealVertexMod D).primeCompl L _).symm
    _ = (affineIdealVertexMod D).map f :=
      congrArg (fun I : Ideal (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) => I.map f) hquot
    _ = IsLocalRing.maximalIdeal L :=
      IsLocalization.AtPrime.map_eq_maximalIdeal (affineIdealVertexMod D) L

                                                                                              
theorem radical_affineIdeal_sup_diagonal_ne_affineVertexIdeal
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (L : Type*) [CommRing L] [IsNoetherianRing L] [IsLocalRing L]
    [Algebra (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal) L]
    [IsLocalization.AtPrime L (affineIdealVertexMod D)]
    (hdim : (Fintype.card ι : WithBot ℕ∞) < ringKrullDim L) :
    (D.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι)).radical ≠
      affineVertexIdeal (K := K) (ι := ι) := by
  intro hrad
  have hpos := ringKrullDim_affineIdealDiagonalQuotient_pos D L hdim
  have hlocal :=
    radical_span_affineIdealLocalDiagonalFinset_eq_maximalIdeal_of_global D L hrad
  have hzero := ringKrullDim_quotient_le_zero_of_radical_eq_maximalIdeal
    (Ideal.span (affineIdealLocalDiagonalFinset D L : Set L)) hlocal
  exact (not_lt_of_ge hzero) hpos

                                                                                          
theorem exists_nonzero_common_quadratic_zero_atIdeal_of_succ_le
    [IsAlgClosed K] {σ : Type w} (A : σ → Matrix ι ι K)
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (hA : affineIncidenceIdeal A ≤ D.ideal)
    (hdim : ((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (AffineIdealVertexLocalRing D)) :
    ∃ x : ι → K, x ≠ 0 ∧
      ∀ a : σ, dotProduct x (Matrix.mulVec (A a) x) = 0 := by
  have hstrict : (Fintype.card ι : WithBot ℕ∞) <
      ringKrullDim (AffineIdealVertexLocalRing D) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (Fintype.card ι)) hdim
  obtain ⟨z, hz, hne⟩ := exists_nonvertex_mem_zeroLocus_of_radical_ne
    (D.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι))
    (sup_le D.le_vertex affineDiagonalIdeal_le_affineVertexIdeal)
    (radical_affineIdeal_sup_diagonal_ne_affineVertexIdeal
      D (AffineIdealVertexLocalRing D) hstrict)
  have hzD : z ∈ MvPolynomial.zeroLocus K D.ideal :=
    MvPolynomial.zeroLocus_anti_mono le_sup_left hz
  have hzDiag : z ∈ MvPolynomial.zeroLocus K
      (affineDiagonalIdeal (K := K) (ι := ι)) :=
    MvPolynomial.zeroLocus_anti_mono le_sup_right hz
  have hdiag : leftCoordinates z = rightCoordinates z :=
    (mem_zeroLocus_affineDiagonalIdeal_iff z).mp hzDiag
  have hz_eq : z = pairCoordinates (leftCoordinates z) (leftCoordinates z) := by
    calc
      z = pairCoordinates (leftCoordinates z) (rightCoordinates z) :=
        (pairCoordinates_left_right z).symm
      _ = pairCoordinates (leftCoordinates z) (leftCoordinates z) := by rw [hdiag]
  let x := leftCoordinates z
  have hx : x ≠ 0 := by
    intro hx0
    apply hne
    rw [hz_eq]
    funext s
    cases s <;> simp [pairCoordinates, affineVertex, x, hx0]
  refine ⟨x, hx, ?_⟩
  have hxD : pairCoordinates x x ∈ MvPolynomial.zeroLocus K D.ideal := by
    rw [← hz_eq]
    exact hzD
  have hxA : pairCoordinates x x ∈
      MvPolynomial.zeroLocus K (affineIncidenceIdeal A) :=
    MvPolynomial.zeroLocus_anti_mono hA hxD
  simpa using (mem_zeroLocus_affineIncidenceIdeal_iff A (pairCoordinates x x)).mp hxA

end MatrixSubspace.Geometry
