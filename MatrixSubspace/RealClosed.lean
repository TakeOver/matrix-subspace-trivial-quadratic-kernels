import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement

set_option autoImplicit false

namespace MatrixSubspace

open Polynomial

theorem finrank_eq_one_of_odd_of_isRealClosed
    (F L : Type*) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsRealClosed F]
    (hodd : Odd (Module.finrank F L)) :
    Module.finrank F L = 1 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  have hdeg : (minpoly F α).natDegree = Module.finrank F L :=
    (Field.primitive_element_iff_minpoly_natDegree_eq F α).mp hα
  have hoddpoly : Odd (minpoly F α).natDegree := by
    simpa only [hdeg] using hodd
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hoddpoly
  have hirr : Irreducible (minpoly F α) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hdegree : (minpoly F α).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some
      (degree_eq_one_of_irreducible_of_root hirr hr)
  exact hdeg.symm.trans hdegree

end MatrixSubspace
