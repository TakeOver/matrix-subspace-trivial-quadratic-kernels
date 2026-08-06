import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

theorem mvPolynomial_eval₂_scale_of_isHomogeneous
    {R S iota : Type*} [CommRing R] [CommRing S]
    (p : MvPolynomial iota R) (n : ℕ) (hp : p.IsHomogeneous n)
    (f : R →+* S) (c : S) (y : iota → S) :
    MvPolynomial.eval₂ f (fun i ↦ c * y i) p =
      c ^ n * MvPolynomial.eval₂ f y p := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i ∈ d.support, d i = n :=
    (MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support hp hd).symm
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring


end MatrixSubspace
