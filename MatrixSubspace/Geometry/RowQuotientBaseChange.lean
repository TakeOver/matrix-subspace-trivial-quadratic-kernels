import MatrixSubspace.Geometry.PivotChart
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal

set_option autoImplicit false

   
                                                         

                                                                                   
                                                                                      
                                                                         
  

namespace MatrixSubspace.Geometry.RowQuotientBaseChange

open MatrixSubspace.Geometry.PivotChart

universe u

variable {B : Type u} [CommRing B]

                                                                             
noncomputable def localizedMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) B) (f : B) :
    Matrix (Fin m) (Fin m) (Localization.Away f) :=
  fun i j => algebraMap B (Localization.Away f) (M i j)

                                                                     
noncomputable def polynomialBaseChange {m : ℕ} (f : B) :
    MvPolynomial (Fin m) B →+* MvPolynomial (Fin m) (Localization.Away f) :=
  MvPolynomial.map (algebraMap B (Localization.Away f))

@[simp]
theorem polynomialBaseChange_C {m : ℕ} (f b : B) :
    polynomialBaseChange (m := m) f (MvPolynomial.C b) =
      MvPolynomial.C (algebraMap B (Localization.Away f) b) := by
  simp [polynomialBaseChange]

@[simp]
theorem polynomialBaseChange_X {m : ℕ} (f : B) (i : Fin m) :
    polynomialBaseChange (m := m) f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [polynomialBaseChange]

@[simp]
theorem polynomialBaseChange_rowLinearForm {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) (i : Fin m) :
    polynomialBaseChange f (rowLinearForm M i) = rowLinearForm (localizedMatrix M f) i := by
  classical
  simp [polynomialBaseChange, rowLinearForm, localizedMatrix]

                                                                                           
theorem rowIdeal_map_polynomialBaseChange {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    (rowIdeal M).map (polynomialBaseChange f) = rowIdeal (localizedMatrix M f) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, rowIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change polynomialBaseChange f (rowLinearForm M i) ∈ rowIdeal (localizedMatrix M f)
    rw [polynomialBaseChange_rowLinearForm]
    exact Ideal.subset_span (Set.mem_range_self i)
  · rw [rowIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← polynomialBaseChange_rowLinearForm M f i]
    exact Ideal.mem_map_of_mem (polynomialBaseChange f)
      (Ideal.subset_span (Set.mem_range_self i))

                                                                              
                            
noncomputable def rowQuotientBaseChangeHom {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    RowQuotient M →+* RowQuotient (localizedMatrix M f) :=
  Ideal.quotientMap (rowIdeal (localizedMatrix M f)) (polynomialBaseChange f) <| by
    rw [← rowIdeal_map_polynomialBaseChange M f]
    exact Ideal.le_comap_map

@[simp]
theorem rowQuotientBaseChangeHom_mk {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) (p : MvPolynomial (Fin m) B) :
    rowQuotientBaseChangeHom M f (Ideal.Quotient.mk (rowIdeal M) p) =
      Ideal.Quotient.mk (rowIdeal (localizedMatrix M f)) (polynomialBaseChange f p) := by
  rfl

                                                                                      
                                                             
theorem isLocalizationAway_rowQuotientBaseChange {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    letI := (rowQuotientBaseChangeHom M f).toAlgebra
    IsLocalization.Away
      (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))
      (RowQuotient (localizedMatrix M f)) := by
  letI : Algebra (MvPolynomial (Fin m) B)
      (MvPolynomial (Fin m) (Localization.Away f)) :=
    MvPolynomial.algebraMvPolynomial
  letI := (rowQuotientBaseChangeHom M f).toAlgebra
  have hpoly : IsLocalization.Away
      (MvPolynomial.C f : MvPolynomial (Fin m) B)
      (MvPolynomial (Fin m) (Localization.Away f)) := by
    simpa only [IsLocalization.Away, Submonoid.map_powers] using
      (MvPolynomial.isLocalization (σ := Fin m) (Submonoid.powers f)
        (Localization.Away f))
  letI := hpoly
  have hquot : IsLocalization
      ((Submonoid.powers (MvPolynomial.C f : MvPolynomial (Fin m) B)).map
        (Ideal.Quotient.mk (rowIdeal M)))
      (RowQuotient (localizedMatrix M f)) := by
    refine IsLocalization.of_surjective
      (Submonoid.powers (MvPolynomial.C f : MvPolynomial (Fin m) B))
      (MvPolynomial (Fin m) (Localization.Away f))
      (Ideal.Quotient.mk (rowIdeal M)) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (rowIdeal (localizedMatrix M f))) Ideal.Quotient.mk_surjective ?_ ?_
    · rw [MvPolynomial.algebraMap_def]
      simp only [RingHom.algebraMap_toAlgebra, rowQuotientBaseChangeHom,
        Ideal.quotientMap_comp_mk, polynomialBaseChange]
    · simp only [Ideal.mk_ker, RingHom.algebraMap_toAlgebra]
      exact (rowIdeal_map_polynomialBaseChange M f).ge
  simpa only [IsLocalization.Away, Submonoid.map_powers] using hquot

                                                                                  
noncomputable def rowQuotientLocalizationEquiv {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    letI := (rowQuotientBaseChangeHom M f).toAlgebra
    Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f)) ≃ₐ[RowQuotient M]
      RowQuotient (localizedMatrix M f) := by
  letI := (rowQuotientBaseChangeHom M f).toAlgebra
  letI := isLocalizationAway_rowQuotientBaseChange M f
  exact Localization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f)))
    (RowQuotient (localizedMatrix M f))

                                                                         
theorem isUnit_algebraMap_rowQuotientLocalization {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    IsUnit
      (algebraMap B
        (Localization.Away
          (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))) f) := by
  rw [IsScalarTower.algebraMap_apply B (RowQuotient M)]
  exact IsLocalization.Away.algebraMap_isUnit
    (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))

                                                                                            
@[implicit_reducible]
noncomputable def localizedCoefficientAlgebra {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    Algebra (Localization.Away f)
      (Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))) :=
  (IsLocalization.Away.liftAlgHom f
    (f := Algebra.ofId B
      (Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))))
    (isUnit_algebraMap_rowQuotientLocalization M f)).toAlgebra

                                                                                           
theorem isScalarTower_localizedCoefficientAlgebra {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    letI := localizedCoefficientAlgebra M f
    IsScalarTower B (Localization.Away f)
      (Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))) := by
  letI := localizedCoefficientAlgebra M f
  apply IsScalarTower.of_algebraMap_eq'
  change algebraMap B
      (Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))) =
    (IsLocalization.Away.liftAlgHom f
      (f := Algebra.ofId B
        (Localization.Away
          (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))))
      (isUnit_algebraMap_rowQuotientLocalization M f)).toRingHom.comp
        (algebraMap B (Localization.Away f))
  exact (IsLocalization.Away.lift_comp f
    (isUnit_algebraMap_rowQuotientLocalization M f)).symm

                                                                                   
noncomputable def rowQuotientLocalizationEquivOverBase {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    letI := (rowQuotientBaseChangeHom M f).toAlgebra
    Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f)) ≃ₐ[B]
      RowQuotient (localizedMatrix M f) := by
  letI := (rowQuotientBaseChangeHom M f).toAlgebra
  apply AlgEquiv.ofRingEquiv
    (f := (rowQuotientLocalizationEquiv M f).toRingEquiv)
  intro b
  rw [IsScalarTower.algebraMap_apply B (RowQuotient M)]
  calc
    (rowQuotientLocalizationEquiv M f).toRingEquiv
        (algebraMap (RowQuotient M)
          (Localization.Away
            (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f)))
          (algebraMap B (RowQuotient M) b)) =
        algebraMap (RowQuotient M) (RowQuotient (localizedMatrix M f))
          (algebraMap B (RowQuotient M) b) :=
      (rowQuotientLocalizationEquiv M f).commutes (algebraMap B (RowQuotient M) b)
    _ = algebraMap B (RowQuotient (localizedMatrix M f)) b := by
      change rowQuotientBaseChangeHom M f (algebraMap B (RowQuotient M) b) =
        algebraMap B (RowQuotient (localizedMatrix M f)) b
      simp [rowQuotientBaseChangeHom, polynomialBaseChange]
      rfl

                                                                                              
                              
noncomputable def rowQuotientLocalizationEquivOverLocalizedBase {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (f : B) :
    letI := (rowQuotientBaseChangeHom M f).toAlgebra
    letI := localizedCoefficientAlgebra M f
    Localization.Away
        (Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f))
      ≃ₐ[Localization.Away f] RowQuotient (localizedMatrix M f) := by
  letI := (rowQuotientBaseChangeHom M f).toAlgebra
  letI := localizedCoefficientAlgebra M f
  letI := isScalarTower_localizedCoefficientAlgebra M f
  exact (rowQuotientLocalizationEquivOverBase M f).extendScalarsOfIsLocalization
    (Localization.Away f) (Submonoid.powers f)

end MatrixSubspace.Geometry.RowQuotientBaseChange
