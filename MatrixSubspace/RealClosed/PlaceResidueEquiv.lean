import MatrixSubspace.RealClosed.PolynomialPoint
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

theorem PolynomialPointPlace.surjective
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) :
    Function.Surjective place.toRingHom := by
  intro a
  refine ⟨algebraMap F[X] S (C a), ?_⟩
  simpa using place.overPoint (C a)

noncomputable def PolynomialPointPlace.primeSpectrum
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) : PrimeSpectrum S :=
  ⟨RingHom.ker place.toRingHom, RingHom.ker_isPrime place.toRingHom⟩

noncomputable def PolynomialPointPlace.idealResidueEquiv
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) :
    (place.primeSpectrum F S c).asIdeal.ResidueField ≃+* F := by
  let q := (place.primeSpectrum F S c).asIdeal
  let f : q.ResidueField →+* F := Ideal.ResidueField.lift q place.toRingHom
    (by exact le_rfl) (by
      intro s hs
      change IsUnit (place.toRingHom s)
      rw [isUnit_iff_ne_zero]
      intro hz
      exact hs (RingHom.mem_ker.mpr hz))
  refine RingEquiv.ofBijective f ⟨RingHom.injective f, ?_⟩
  intro a
  obtain ⟨s, hs⟩ := place.surjective F S c a
  refine ⟨algebraMap S q.ResidueField s, ?_⟩
  change Ideal.ResidueField.lift q place.toRingHom _ _
    (algebraMap S q.ResidueField s) = a
  rw [Ideal.ResidueField.lift_algebraMap]
  exact hs


end MatrixSubspace
