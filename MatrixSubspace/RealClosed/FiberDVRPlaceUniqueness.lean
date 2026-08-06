import MatrixSubspace.RealClosed.DVRLocalLiftPlaceUniqueness
import MatrixSubspace.RealClosed.FiberPlaceInjectivity

set_option autoImplicit false

namespace MatrixSubspace

theorem fiberAlgHom_unique_of_dvr_local_lifts
    (F A S L : Type*)
    [Field F]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing S] [Algebra (Polynomial F) S]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra S L]
    [Algebra F A]
    (c : F)
    (phi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField)
    (V : ((polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField) → ValuationSubring L)
    (lift : ∀ psi, A →+* V psi)
    (includeS : ∀ psi, S →+* V psi)
    (specialize : ∀ psi, V psi →+* F)
    (hliftLocal : ∀ psi, IsLocalHom (lift psi))
    (hlift : ∀ psi,
      (algebraMap (V psi) L).comp (lift psi) = algebraMap A L)
    (hinclude : ∀ psi,
      (algebraMap (V psi) L).comp (includeS psi) = algebraMap S L)
    (hspecialize : ∀ psi,
      (specialize psi).comp (includeS psi) =
        fiberAlgHomToPolynomialPointPlace F S c psi)
    (hbase : ∀ psi d,
      specialize psi (lift psi (algebraMap F A d)) = d) :
    ∀ psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField,
      psi = phi := by
  intro psi
  apply fiberAlgHomToPolynomialPointPlace_injective F S c
  rw [← hspecialize psi, ← hspecialize phi]
  letI : IsLocalHom (lift psi) := hliftLocal psi
  letI : IsLocalHom (lift phi) := hliftLocal phi
  exact DVRLocalLiftPlaceUniqueness.specialization_comp_eq_of_dvr_local_lifts_over_base
      A S L F (V psi) (V phi) (lift psi) (lift phi)
      (includeS psi) (includeS phi) (specialize psi) (specialize phi)
      (hlift psi) (hlift phi) (hinclude psi) (hinclude phi)
      (hbase psi) (hbase phi)

end MatrixSubspace

