import MatrixSubspace.Geometry.RectangularIncidenceExchange
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal

set_option autoImplicit false

   
                                                               

                                                                                           
                                                                                                
                                     
  

namespace MatrixSubspace.Geometry.RectangularRowQuotientBaseChange

open MatrixSubspace.Geometry.RectangularIncidenceExchange

noncomputable section

universe u

variable {B : Type u} [CommRing B]

                                                                     
def localizationAwayCongr {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : R) :
    Localization.Away a ≃+* Localization.Away (e a) :=
  IsLocalization.ringEquivOfRingEquiv _ _ e (Submonoid.map_powers e a)

                                                                        
def quotientRectMatrix {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) :
    Matrix (Fin p) (Fin q) (B ⧸ I) :=
  fun i j ↦ Ideal.Quotient.mk I (M i j)

                                                                         
def quotientRectPolynomialMap {q : ℕ} (I : Ideal B) :
    MvPolynomial (Fin q) B →+* MvPolynomial (Fin q) (B ⧸ I) :=
  MvPolynomial.map (Ideal.Quotient.mk I)

@[simp]
theorem quotientRectPolynomialMap_C {q : ℕ} (I : Ideal B) (b : B) :
    quotientRectPolynomialMap (q := q) I (MvPolynomial.C b) =
      MvPolynomial.C (Ideal.Quotient.mk I b) := by
  simp [quotientRectPolynomialMap]

@[simp]
theorem quotientRectPolynomialMap_X {q : ℕ} (I : Ideal B) (j : Fin q) :
    quotientRectPolynomialMap (q := q) I (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [quotientRectPolynomialMap]

@[simp]
theorem quotientRectPolynomialMap_rowLinearForm {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) (i : Fin p) :
    quotientRectPolynomialMap I (rowLinearFormRect M i) =
      rowLinearFormRect (quotientRectMatrix M I) i := by
  classical
  simp [quotientRectPolynomialMap, rowLinearFormRect, quotientRectMatrix]

theorem rowIdealRect_map_quotientRectPolynomialMap {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) :
    (rowIdealRect M).map (quotientRectPolynomialMap I) =
      rowIdealRect (quotientRectMatrix M I) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, rowIdealRect, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change quotientRectPolynomialMap I (rowLinearFormRect M i) ∈
      rowIdealRect (quotientRectMatrix M I)
    rw [quotientRectPolynomialMap_rowLinearForm]
    exact Ideal.subset_span (Set.mem_range_self i)
  · rw [rowIdealRect, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← quotientRectPolynomialMap_rowLinearForm M I i]
    exact Ideal.mem_map_of_mem (quotientRectPolynomialMap I)
      (Ideal.subset_span (Set.mem_range_self i))

                                                                                             
                        
def quotientRectRowMap {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) :
    MvPolynomial (Fin q) B →+* RectRowQuotient (quotientRectMatrix M I) :=
  (Ideal.Quotient.mk (rowIdealRect (quotientRectMatrix M I))).comp
    (quotientRectPolynomialMap I)

theorem quotientRectPolynomialMap_surjective {q : ℕ} (I : Ideal B) :
    Function.Surjective (quotientRectPolynomialMap (q := q) I) :=
  MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem quotientRectRowMap_surjective {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) :
    Function.Surjective (quotientRectRowMap M I) := by
  intro z
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨Q, hQ⟩ := quotientRectPolynomialMap_surjective (q := q) I P
  refine ⟨Q, ?_⟩
  simp [quotientRectRowMap, hQ]

theorem ker_quotientRectPolynomialMap {q : ℕ} (I : Ideal B) :
    RingHom.ker (quotientRectPolynomialMap (q := q) I) =
      Ideal.map MvPolynomial.C I := by
  let F : MvPolynomial (Fin q) B →ₐ[B] MvPolynomial (Fin q) (B ⧸ I) :=
    MvPolynomial.mapAlgHom (Ideal.Quotient.mkₐ B I)
  change RingHom.ker F = _
  rw [MvPolynomial.ker_mapAlgHom]
  change Ideal.map MvPolynomial.C (RingHom.ker (Ideal.Quotient.mk I)) = _
  rw [Ideal.mk_ker]

theorem ker_quotientRectRowMap {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) :
    RingHom.ker (quotientRectRowMap M I) =
      rowIdealRect M ⊔ Ideal.map MvPolynomial.C I := by
  rw [quotientRectRowMap, ← RingHom.comap_ker, Ideal.mk_ker]
  rw [← rowIdealRect_map_quotientRectPolynomialMap M I]
  rw [Ideal.comap_map_of_surjective _ (quotientRectPolynomialMap_surjective I)]
  rw [← RingHom.ker_eq_comap_bot, ker_quotientRectPolynomialMap]

                                                                                             
                              
def rectRowQuotientOverQuotientEquiv {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) :
    (MvPolynomial (Fin q) B ⧸
        (rowIdealRect M ⊔ Ideal.map MvPolynomial.C I)) ≃+*
      RectRowQuotient (quotientRectMatrix M I) :=
  (Ideal.quotEquivOfEq (ker_quotientRectRowMap M I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientRectRowMap_surjective M I))

@[simp]
theorem rectRowQuotientOverQuotientEquiv_mk {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (I : Ideal B) (P : MvPolynomial (Fin q) B) :
    rectRowQuotientOverQuotientEquiv M I
        (Ideal.Quotient.mk
          (rowIdealRect M ⊔ Ideal.map MvPolynomial.C I) P) =
      Ideal.Quotient.mk (rowIdealRect (quotientRectMatrix M I))
        (quotientRectPolynomialMap I P) := by
  rfl

                                                                                    
def localizedRectMatrix {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) (f : B) :
    Matrix (Fin p) (Fin q) (Localization.Away f) :=
  fun i j ↦ algebraMap B (Localization.Away f) (M i j)

                                                                        
def rectPolynomialBaseChange {q : ℕ} (f : B) :
    MvPolynomial (Fin q) B →+* MvPolynomial (Fin q) (Localization.Away f) :=
  MvPolynomial.map (algebraMap B (Localization.Away f))

@[simp]
theorem rectPolynomialBaseChange_C {q : ℕ} (f b : B) :
    rectPolynomialBaseChange (q := q) f (MvPolynomial.C b) =
      MvPolynomial.C (algebraMap B (Localization.Away f) b) := by
  simp [rectPolynomialBaseChange]

@[simp]
theorem rectPolynomialBaseChange_X {q : ℕ} (f : B) (j : Fin q) :
    rectPolynomialBaseChange (q := q) f (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [rectPolynomialBaseChange]

@[simp]
theorem rectPolynomialBaseChange_rowLinearForm {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (f : B) (i : Fin p) :
    rectPolynomialBaseChange f (rowLinearFormRect M i) =
      rowLinearFormRect (localizedRectMatrix M f) i := by
  classical
  simp [rectPolynomialBaseChange, rowLinearFormRect, localizedRectMatrix]

                                                                                                   
theorem rowIdealRect_map_rectPolynomialBaseChange {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (f : B) :
    (rowIdealRect M).map (rectPolynomialBaseChange f) =
      rowIdealRect (localizedRectMatrix M f) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, rowIdealRect, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change rectPolynomialBaseChange f (rowLinearFormRect M i) ∈
      rowIdealRect (localizedRectMatrix M f)
    rw [rectPolynomialBaseChange_rowLinearForm]
    exact Ideal.subset_span (Set.mem_range_self i)
  · rw [rowIdealRect, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← rectPolynomialBaseChange_rowLinearForm M f i]
    exact Ideal.mem_map_of_mem (rectPolynomialBaseChange f)
      (Ideal.subset_span (Set.mem_range_self i))

                                                                                                    
def rectRowQuotientBaseChangeHom {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (f : B) :
    RectRowQuotient M →+* RectRowQuotient (localizedRectMatrix M f) :=
  Ideal.quotientMap (rowIdealRect (localizedRectMatrix M f))
    (rectPolynomialBaseChange f) <| by
      rw [← rowIdealRect_map_rectPolynomialBaseChange M f]
      exact Ideal.le_comap_map

@[simp]
theorem rectRowQuotientBaseChangeHom_mk {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (f : B) (P : MvPolynomial (Fin q) B) :
    rectRowQuotientBaseChangeHom M f (Ideal.Quotient.mk (rowIdealRect M) P) =
      Ideal.Quotient.mk (rowIdealRect (localizedRectMatrix M f))
        (rectPolynomialBaseChange f P) := by
  rfl

                                                                                        
                                                                 
theorem isLocalizationAway_rectRowQuotientBaseChange {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (f : B) :
    letI := (rectRowQuotientBaseChangeHom M f).toAlgebra
    IsLocalization.Away
      (Ideal.Quotient.mk (rowIdealRect M) (MvPolynomial.C f))
      (RectRowQuotient (localizedRectMatrix M f)) := by
  letI : Algebra (MvPolynomial (Fin q) B)
      (MvPolynomial (Fin q) (Localization.Away f)) :=
    MvPolynomial.algebraMvPolynomial
  letI := (rectRowQuotientBaseChangeHom M f).toAlgebra
  have hpoly : IsLocalization.Away
      (MvPolynomial.C f : MvPolynomial (Fin q) B)
      (MvPolynomial (Fin q) (Localization.Away f)) := by
    simpa only [IsLocalization.Away, Submonoid.map_powers] using
      (MvPolynomial.isLocalization (σ := Fin q) (Submonoid.powers f)
        (Localization.Away f))
  letI := hpoly
  have hquot : IsLocalization
      ((Submonoid.powers (MvPolynomial.C f : MvPolynomial (Fin q) B)).map
        (Ideal.Quotient.mk (rowIdealRect M)))
      (RectRowQuotient (localizedRectMatrix M f)) := by
    refine IsLocalization.of_surjective
      (Submonoid.powers (MvPolynomial.C f : MvPolynomial (Fin q) B))
      (MvPolynomial (Fin q) (Localization.Away f))
      (Ideal.Quotient.mk (rowIdealRect M)) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (rowIdealRect (localizedRectMatrix M f)))
      Ideal.Quotient.mk_surjective ?_ ?_
    · rw [MvPolynomial.algebraMap_def]
      simp only [RingHom.algebraMap_toAlgebra, rectRowQuotientBaseChangeHom,
        Ideal.quotientMap_comp_mk, rectPolynomialBaseChange]
    · simp only [Ideal.mk_ker, RingHom.algebraMap_toAlgebra]
      exact (rowIdealRect_map_rectPolynomialBaseChange M f).ge
  simpa only [IsLocalization.Away, Submonoid.map_powers] using hquot

                                                                                          
def rectRowQuotientLocalizationEquiv {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) B) (f : B) :
    letI := (rectRowQuotientBaseChangeHom M f).toAlgebra
    Localization.Away
        (Ideal.Quotient.mk (rowIdealRect M) (MvPolynomial.C f)) ≃+*
      RectRowQuotient (localizedRectMatrix M f) := by
  letI := (rectRowQuotientBaseChangeHom M f).toAlgebra
  letI := isLocalizationAway_rectRowQuotientBaseChange M f
  exact (Localization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (rowIdealRect M) (MvPolynomial.C f)))
    (RectRowQuotient (localizedRectMatrix M f))).toRingEquiv

end

end MatrixSubspace.Geometry.RectangularRowQuotientBaseChange
