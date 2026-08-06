import MatrixSubspace.Geometry.AffineDomainLocalizationDimension
import MatrixSubspace.Geometry.AffineFiniteCoverDimension
import MatrixSubspace.Geometry.RowQuotientBaseChange
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

set_option autoImplicit false

   
                                                                  

                                                                                          
                                                                             

                                                                                                
                                                                                               
                                                                                                
                                                                                    
  

namespace MatrixSubspace.Geometry.RowQuotientSingularLowerBound

open MatrixSubspace.Geometry.PivotChart
open MatrixSubspace.Geometry.RowQuotientBaseChange
open MatrixSubspace.Geometry.AffineDomainLocalizationDimension
open MatrixSubspace.Geometry.AffineFiniteCoverDimension

noncomputable section

universe u v

variable {K : Type u} {B : Type v}

@[simp]
theorem rowIdeal_zero {m : ℕ} [CommRing B] :
    rowIdeal (0 : Matrix (Fin m) (Fin m) B) = ⊥ := by
  rw [rowIdeal]
  simp [rowLinearForm]

private theorem singularLowerBoundAux :
    ∀ (m : ℕ) (K : Type u) (B : Type v)
      [Field K] [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
      (M : Matrix (Fin m) (Fin m) B), M.det = 0 →
        ringKrullDim B + 1 ≤ ringKrullDim (RowQuotient M) := by
  intro m
  induction m with
  | zero =>
      intro K B _ _ _ _ _ M hdet
      have hdet_one : M.det = 1 := by simp
      rw [hdet_one] at hdet
      exact (one_ne_zero hdet).elim
  | succ n ih =>
      intro K B _ _ _ _ _ M hdet
      by_cases hM : M = 0
      · subst M
        letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
        let e : RowQuotient (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) B) ≃+*
            MvPolynomial (Fin (n + 1)) B :=
          (Ideal.quotEquivOfEq (rowIdeal_zero (B := B))).trans
            (RingEquiv.quotientBot (MvPolynomial (Fin (n + 1)) B))
        calc
          ringKrullDim B + 1 ≤
              ringKrullDim B + (Nat.card (Fin (n + 1)) : WithBot ℕ∞) := by
            gcongr
            have hn : (0 : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by positivity
            simpa [add_comm] using add_le_add_right hn 1
          _ = ringKrullDim (MvPolynomial (Fin (n + 1)) B) :=
            MvPolynomial.ringKrullDim_of_isNoetherianRing.symm
          _ = ringKrullDim (RowQuotient
              (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) B)) :=
            (ringKrullDim_eq_of_ringEquiv e).symm
      · have hex : ∃ i j : Fin (n + 1), M i j ≠ 0 := by
          by_contra h
          push Not at h
          apply hM
          ext i j
          exact h i j
        obtain ⟨i, j, hij⟩ := hex
        let f : B := M i j
        let Mloc : Matrix (Fin (n + 1)) (Fin (n + 1)) (Localization.Away f) :=
          localizedMatrix M f
        have hf : f ≠ 0 := hij
        letI : IsDomain (Localization.Away f) := Localization.Away.isDomain hf
        have hp : IsUnit (Mloc i j) := by
          change IsUnit (algebraMap B (Localization.Away f) f)
          exact IsLocalization.Away.algebraMap_isUnit f
        have hdetloc : Mloc.det = 0 := by
          have hmap := (algebraMap B (Localization.Away f)).map_det M
          rw [hdet, map_zero] at hmap
          exact hmap.symm
        let S : Matrix (Fin n) (Fin n) (Localization.Away f) :=
          schurComplement (movePivotToZero Mloc i j) (by simpa using hp)
        have hdetS : S.det = 0 :=
          det_schurComplementAt_eq_zero_of_det_eq_zero Mloc i j hp hdetloc
        have hS := ih K (Localization.Away f) S hdetS
        let qf : RowQuotient M :=
          Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C f)
        calc
          ringKrullDim B + 1 = ringKrullDim (Localization.Away f) + 1 := by
            rw [ringKrullDim_localizationAway_eq (K := K) f hf]
          _ ≤ ringKrullDim (RowQuotient S) := hS
          _ = ringKrullDim (RowQuotient Mloc) :=
            (ringKrullDim_eq_of_ringEquiv
              (quotientEquivSchurComplementAt Mloc i j hp).toRingEquiv).symm
          _ = ringKrullDim (Localization.Away qf) := by
            letI := (rowQuotientBaseChangeHom M f).toAlgebra
            exact (ringKrullDim_eq_of_ringEquiv
              (rowQuotientLocalizationEquiv M f).toRingEquiv).symm
          _ ≤ ringKrullDim (RowQuotient M) :=
            ringKrullDim_localizationAway_le qf

                                                                                                 
                                            
theorem ringKrullDim_add_one_le_rowQuotient_of_det_eq_zero
    [Field K] [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    {m : ℕ} (M : Matrix (Fin m) (Fin m) B) (hdet : M.det = 0) :
    ringKrullDim B + 1 ≤ ringKrullDim (RowQuotient M) :=
  singularLowerBoundAux m K B M hdet

end

end MatrixSubspace.Geometry.RowQuotientSingularLowerBound
