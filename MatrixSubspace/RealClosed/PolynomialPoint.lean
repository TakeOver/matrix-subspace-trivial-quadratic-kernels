import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

structure PolynomialPointPlace
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S] (c : F) where
  toRingHom : S →+* F
  overPoint : ∀ f : F[X], toRingHom (algebraMap F[X] S f) = f.eval c
  kernel_ne_bot : RingHom.ker toRingHom ≠ ⊥

lemma polynomialPoint_isSumSq_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {x : R} (hx : IsSumSq x) : IsSumSq (f x) := by
  induction hx with
  | zero =>
      rw [map_zero]
      exact IsSumSq.zero
  | sq_add a hs ih => simpa using IsSumSq.sq_add (f a) ih

theorem polynomialPoint_isRealClosed_of_ringEquiv
    {E F : Type*} [Field E] [Field F]
    [IsRealClosed F] (e : E ≃+* F) : IsRealClosed E := by
  have hsemi : IsSemireal E := IsSemireal.of_not_isSumSq_neg_one <| by
    intro h
    have hm : IsSumSq (e (-1 : E)) := polynomialPoint_isSumSq_map e.toRingHom h
    exact IsSemireal.not_isSumSq_neg_one F (by simpa using hm)
  letI : IsSemireal E := hsemi
  refine
    { isSquare_or_isSquare_neg := ?_
      exists_isRoot_of_odd_natDegree := ?_ }
  · intro x
    obtain hx | hx := IsRealClosed.isSquare_or_isSquare_neg (e x)
    · exact Or.inl <| by
        rcases hx with ⟨y, hy⟩
        refine ⟨e.symm y, ?_⟩
        apply e.injective
        simpa using hy
    · exact Or.inr <| by
        rcases hx with ⟨y, hy⟩
        refine ⟨e.symm y, ?_⟩
        apply e.injective
        simpa using hy
  · intro p hp
    have hpmap : Odd ((p.map e.toRingHom).natDegree) := by
      rwa [Polynomial.natDegree_map]
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hpmap
    refine ⟨e.symm r, ?_⟩
    exact Polynomial.IsRoot.of_map (f := e.toRingHom) (by simpa using hr) e.injective

noncomputable def polynomialPointIdeal (F : Type*) [Field F] (c : F) : Ideal F[X] :=
  Ideal.span {X - C c}

instance polynomialPointIdeal_isMaximal (F : Type*) [Field F] (c : F) :
    (polynomialPointIdeal F c).IsMaximal := by
  rw [polynomialPointIdeal, ← Polynomial.ker_evalRingHom c]
  exact RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom c) fun x ↦ ⟨C x, eval_C⟩

noncomputable def polynomialPointResidueEquiv (F : Type*) [Field F] (c : F) :
    (polynomialPointIdeal F c).ResidueField ≃+* F :=
  let p := polynomialPointIdeal F c
  let eQR : (F[X] ⧸ p) ≃ₐ[(F[X] ⧸ p)] p.ResidueField :=
    AlgEquiv.ofBijective (Algebra.ofId (F[X] ⧸ p) p.ResidueField)
      p.bijective_algebraMap_quotient_residueField
  eQR.symm.toRingEquiv.trans (Polynomial.quotientSpanXSubCAlgEquiv c).toRingEquiv

@[simp]
theorem polynomialPointResidueEquiv_algebraMap
    (F : Type*) [Field F] (c : F) (f : F[X]) :
    polynomialPointResidueEquiv F c
      (algebraMap F[X] (polynomialPointIdeal F c).ResidueField f) = f.eval c := by
  let p := polynomialPointIdeal F c
  let eQR : (F[X] ⧸ p) ≃ₐ[(F[X] ⧸ p)] p.ResidueField :=
    AlgEquiv.ofBijective (Algebra.ofId (F[X] ⧸ p) p.ResidueField)
      p.bijective_algebraMap_quotient_residueField
  change Polynomial.quotientSpanXSubCAlgEquiv c
    (eQR.symm (algebraMap F[X] p.ResidueField f)) = f.eval c
  rw [← Ideal.algebraMap_quotient_residueField_mk]
  have hsymm : eQR.symm
      (algebraMap (F[X] ⧸ p) p.ResidueField (Ideal.Quotient.mk p f)) =
      Ideal.Quotient.mk p f := by
    apply eQR.injective
    simp [eQR]
  rw [hsymm]
  exact Polynomial.quotientSpanXSubCAlgEquiv_mk c f

instance polynomialPointResidue_isRealClosed (F : Type*) [Field F]
    [IsRealClosed F] (c : F) : IsRealClosed (polynomialPointIdeal F c).ResidueField :=
  polynomialPoint_isRealClosed_of_ringEquiv (polynomialPointResidueEquiv F c)

noncomputable def fiberAlgHomToPolynomialPointPlace
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) : S →+* F :=
  (polynomialPointResidueEquiv F c).toRingHom.comp <|
    psi.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

@[simp]
theorem fiberAlgHomToPolynomialPointPlace_algebraMap
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField)
    (f : F[X]) :
    fiberAlgHomToPolynomialPointPlace F S c psi (algebraMap F[X] S f) = f.eval c := by
  change polynomialPointResidueEquiv F c
    (psi (Algebra.TensorProduct.includeRight (algebraMap F[X] S f))) = f.eval c
  rw [AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply F[X]
    (polynomialPointIdeal F c).ResidueField]
  rw [AlgHom.commutes]
  exact polynomialPointResidueEquiv_algebraMap F c f


end MatrixSubspace
