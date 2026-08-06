import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Submodule

set_option autoImplicit false

namespace DominantComponentAnchorDVR

theorem localizationAtPrime_isDiscreteValuationRing_of_eq_span
    (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (q : Ideal B) [q.IsPrime] (u : B) (hu : u ≠ 0)
    (hq : q = Ideal.span {u}) :
    IsDiscreteValuationRing (Localization.AtPrime q) := by
  let A := Localization.AtPrime q
  have hmapu : algebraMap B A u ≠ 0 := by
    intro hzero
    apply hu
    apply IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
    simpa using hzero
  have hmax : IsLocalRing.maximalIdeal A =
      Ideal.span {algebraMap B A u} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (congrArg (Ideal.map (algebraMap B A)) hq).trans (by
      rw [Ideal.map_span, Set.image_singleton])
  have hnotfield : ¬ IsField A := by
    intro hfield
    letI : Field A := hfield.toField
    apply hmapu
    rw [← Ideal.mem_bot, ← IsLocalRing.maximalIdeal_eq_bot, hmax]
    exact Ideal.mem_span_singleton_self _
  apply ((IsDiscreteValuationRing.TFAE A hnotfield).out 4 0).mp
  exact ⟨algebraMap B A u, hmax⟩

theorem map_eq_span_of_eq_sup_span_of_le
    {R : Type*} [CommRing R] (J P q : Ideal R) (u : R)
    (hJP : J ≤ P) (hq : q = J ⊔ Ideal.span {u}) :
    q.map (Ideal.Quotient.mk P) =
      Ideal.span {Ideal.Quotient.mk P u} := by
  rw [hq, Ideal.map_sup, Ideal.map_mk_eq_bot_of_le hJP,
    Ideal.map_span, Set.image_singleton]
  simp

theorem quotientComponent_map_isPrime
    {R : Type*} [CommRing R] (P q : Ideal R) [q.IsPrime]
    (hPq : P ≤ q) :
    (q.map (Ideal.Quotient.mk P)).IsPrime := by
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    simpa using hPq)

theorem quotientComponent_localization_isDiscreteValuationRing
    (R : Type*) [CommRing R] [IsNoetherianRing R]
    (J P q : Ideal R) [P.IsPrime] [q.IsPrime]
    [(q.map (Ideal.Quotient.mk P)).IsPrime] (u : R)
    (hJP : J ≤ P) (hPq : P ≤ q)
    (hq : q = J ⊔ Ideal.span {u}) (hu : u ∉ P) :
    IsDiscreteValuationRing
      (Localization.AtPrime (q.map (Ideal.Quotient.mk P))) := by
  let f : R →+* R ⧸ P := Ideal.Quotient.mk P
  let qbar : Ideal (R ⧸ P) := q.map f
  have hubar : f u ≠ 0 := by
    intro hzero
    apply hu
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hqbar : qbar = Ideal.span {f u} := by
    simpa [f, qbar] using
      map_eq_span_of_eq_sup_span_of_le J P q u hJP hq
  exact localizationAtPrime_isDiscreteValuationRing_of_eq_span
    (R ⧸ P) qbar (f u) hubar hqbar

end DominantComponentAnchorDVR

