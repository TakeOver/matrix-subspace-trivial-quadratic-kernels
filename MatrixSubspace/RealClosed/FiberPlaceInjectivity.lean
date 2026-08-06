import MatrixSubspace.RealClosed.PolynomialPoint

set_option autoImplicit false

namespace MatrixSubspace

noncomputable def PolynomialPointPlace.toFiberAlgHom
    (F S : Type*) [Field F] [CommRing S] [Algebra (Polynomial F) S]
    (c : F) (place : PolynomialPointPlace F S c) :
    (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField := by
  let p := polynomialPointIdeal F c
  let e := polynomialPointResidueEquiv F c
  let g : S →ₐ[Polynomial F] p.ResidueField :=
    { toRingHom := e.symm.toRingHom.comp place.toRingHom
      commutes' := by
        intro f
        apply e.injective
        change e (e.symm
          (place.toRingHom (algebraMap (Polynomial F) S f))) =
            e (algebraMap (Polynomial F) p.ResidueField f)
        rw [RingEquiv.apply_symm_apply, place.overPoint,
          polynomialPointResidueEquiv_algebraMap] }
  exact g.liftEquiv (Polynomial F) p.ResidueField S p.ResidueField

@[simp]
theorem PolynomialPointPlace.toFiberAlgHom_induces_place
    (F S : Type*) [Field F] [CommRing S] [Algebra (Polynomial F) S]
    (c : F) (place : PolynomialPointPlace F S c) :
    fiberAlgHomToPolynomialPointPlace F S c
      (place.toFiberAlgHom F S c) = place.toRingHom := by
  apply RingHom.ext
  intro s
  simp [PolynomialPointPlace.toFiberAlgHom,
    fiberAlgHomToPolynomialPointPlace]

theorem fiberAlgHomToPolynomialPointPlace_injective
    (F S : Type*) [Field F] [CommRing S] [Algebra (Polynomial F) S]
    (c : F) :
    Function.Injective
      (fiberAlgHomToPolynomialPointPlace F S c) := by
  intro psi chi h
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro s
  apply (polynomialPointResidueEquiv F c).injective
  exact DFunLike.congr_fun h s

theorem fiberAlgHomToPolynomialPointPlace_kernel_ne_bot
    (F S : Type*) [Field F] [CommRing S] [Algebra (Polynomial F) S]
    (hinjective : Function.Injective
      (algebraMap (Polynomial F) S))
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    RingHom.ker (fiberAlgHomToPolynomialPointPlace F S c psi) ≠ ⊥ := by
  intro hbot
  have hmem : algebraMap (Polynomial F) S
      (Polynomial.X - Polynomial.C c) ∈
      RingHom.ker (fiberAlgHomToPolynomialPointPlace F S c psi) := by
    rw [RingHom.mem_ker,
      fiberAlgHomToPolynomialPointPlace_algebraMap]
    simp
  have hzero : algebraMap (Polynomial F) S
      (Polynomial.X - Polynomial.C c) = 0 := by
    rw [← Ideal.mem_bot, ← hbot]
    exact hmem
  apply Polynomial.X_sub_C_ne_zero c
  apply hinjective
  simpa using hzero

noncomputable def fiberAlgHomToPolynomialPointPlaceData
    (F S : Type*) [Field F] [CommRing S] [Algebra (Polynomial F) S]
    (hinjective : Function.Injective
      (algebraMap (Polynomial F) S))
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) :
    PolynomialPointPlace F S c where
  toRingHom := fiberAlgHomToPolynomialPointPlace F S c psi
  overPoint := fiberAlgHomToPolynomialPointPlace_algebraMap F S c psi
  kernel_ne_bot :=
    fiberAlgHomToPolynomialPointPlace_kernel_ne_bot F S hinjective c psi

theorem fiberAlgHom_unique_of_induced_places_equal
    (F S : Type*) [Field F] [CommRing S] [Algebra (Polynomial F) S]
    (hinjective : Function.Injective
      (algebraMap (Polynomial F) S))
    (c : F)
    (phi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField)
    (hplace : ∀ psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField,
      (fiberAlgHomToPolynomialPointPlaceData F S hinjective c psi).toRingHom =
        (fiberAlgHomToPolynomialPointPlaceData F S hinjective c phi).toRingHom) :
    ∀ psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField,
      psi = phi := by
  intro psi
  apply fiberAlgHomToPolynomialPointPlace_injective F S c
  exact hplace psi

end MatrixSubspace

