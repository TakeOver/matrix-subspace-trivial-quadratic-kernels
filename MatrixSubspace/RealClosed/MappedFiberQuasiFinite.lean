import Mathlib.RingTheory.ZariskisMainTheorem

set_option autoImplicit false

namespace MappedFiberQuasiFinite

theorem quasiFiniteAt_of_eq_map_under
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S]
    (q : Ideal S) [q.IsMaximal]
    (hq : q = (q.under R).map (algebraMap R S)) :
    Algebra.QuasiFiniteAt R q := by
  let qx : PrimeSpectrum S :=
    ⟨q, (inferInstance : q.IsMaximal).isPrime⟩
  apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber qx
  let X := PrimeSpectrum.comap (algebraMap R S) ⁻¹'
    {qx.comap (algebraMap R S)}
  have hsub : ∀ x : X, x = ⟨qx, rfl⟩ := by
    intro x
    apply Subtype.ext
    apply PrimeSpectrum.ext
    symm
    apply (inferInstance : q.IsMaximal).eq_of_le
      (inferInstance : x.1.asIdeal.IsPrime).ne_top
    rw [hq]
    apply Ideal.map_le_iff_le_comap.mpr
    have hx := congrArg PrimeSpectrum.asIdeal x.2
    simpa [qx, Ideal.under] using le_of_eq hx.symm
  haveI : Subsingleton X := ⟨fun x y => (hsub x).trans (hsub y).symm⟩
  convert (isOpen_univ : IsOpen (Set.univ : Set X))
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact Subsingleton.elim _ _

end MappedFiberQuasiFinite

