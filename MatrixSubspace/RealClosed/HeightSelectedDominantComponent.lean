import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace HeightSelectedDominantComponent

theorem exists_minimalPrime_not_mem_of_span_sup_eq
    {A : Type*} [CommRing A] [IsNoetherianRing A]
    (G : Finset A) (u : A) (q : Ideal A) [q.IsPrime]
    (hIq : Ideal.span (G : Set A) ≤ q)
    (hfiber : Ideal.span (G : Set A) ⊔ Ideal.span {u} = q)
    (hheight : ¬q.height ≤ G.card) :
    ∃ P : Ideal A,
      P ∈ (Ideal.span (G : Set A)).minimalPrimes ∧
      P ≤ q ∧ u ∉ P ∧ P.height ≤ G.card := by
  obtain ⟨P, hPmin, hPq⟩ := Ideal.exists_minimalPrimes_le hIq
  haveI : P.IsPrime := hPmin.isPrime
  have hPheight : P.height ≤ G.card :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hPmin
  have huP : u ∉ P := by
    intro huP
    have hqP : q ≤ P := by
      rw [← hfiber]
      exact sup_le hPmin.le ((Ideal.span_singleton_le_iff_mem P).mpr huP)
    have hPqeq : P = q := le_antisymm hPq hqP
    exact hheight (hPqeq ▸ hPheight)
  exact ⟨P, hPmin, hPq, huP, hPheight⟩

theorem under_eq_bot_of_le_of_notMem
    {R A : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A]
    (P q : Ideal A) [P.IsPrime] [q.IsPrime] (hPq : P ≤ q)
    (r : R) (hrq : algebraMap R A r ∈ q)
    (hrP : algebraMap R A r ∉ P) :
    P.under R = ⊥ := by
  have hPunderPrime : (P.under R).IsPrime := inferInstance
  have hqunderPrime : (q.under R).IsPrime := inferInstance
  have hunderLe : P.under R ≤ q.under R := Ideal.comap_mono hPq
  by_contra hPunder
  have hPunderMax : (P.under R).IsMaximal :=
    IsPrime.to_maximal_ideal hPunder
  have heq : P.under R = q.under R :=
    hPunderMax.eq_of_le hqunderPrime.ne_top hunderLe
  apply hrP
  rw [← Ideal.mem_under, heq, Ideal.mem_under]
  exact hrq

theorem exists_minimalPrime_dominant
    {R A : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A] [IsNoetherianRing A]
    (G : Finset A) (r : R) (q : Ideal A) [q.IsPrime]
    (hIq : Ideal.span (G : Set A) ≤ q)
    (hfiber : Ideal.span (G : Set A) ⊔
      Ideal.span {algebraMap R A r} = q)
    (hheight : ¬q.height ≤ G.card) :
    ∃ P : Ideal A,
      P ∈ (Ideal.span (G : Set A)).minimalPrimes ∧
      P ≤ q ∧ algebraMap R A r ∉ P ∧
      P.height ≤ G.card ∧ P.under R = ⊥ := by
  obtain ⟨P, hPmin, hPq, hrP, hPheight⟩ :=
    exists_minimalPrime_not_mem_of_span_sup_eq G (algebraMap R A r) q
      hIq hfiber hheight
  haveI : P.IsPrime := hPmin.isPrime
  have hrq : algebraMap R A r ∈ q := by
    rw [← hfiber]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  exact ⟨P, hPmin, hPq, hrP, hPheight,
    under_eq_bot_of_le_of_notMem P q hPq r hrq hrP⟩

end HeightSelectedDominantComponent

