import MatrixSubspace.RealClosed.FiberPointMultiplicityOne
import MatrixSubspace.RealClosed.FiberPlaceInjectivity
import MatrixSubspace.RealClosed.PlaceResidueEquiv

set_option autoImplicit false

open Polynomial

namespace MatrixSubspace

theorem PolynomialPointPlace.pointIdeal_eq_under
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) :
    polynomialPointIdeal F c =
      (RingHom.ker place.toRingHom).under F[X] := by
  rw [polynomialPointIdeal, ← Polynomial.ker_evalRingHom c]
  ext f
  simp only [Ideal.mem_under, RingHom.mem_ker]
  rw [place.overPoint]
  simp only [Polynomial.coe_evalRingHom]

@[simp]
theorem PolynomialPointPlace.idealResidueEquiv_algebraMap
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) (s : S) :
    place.idealResidueEquiv F S c
        (algebraMap S
          (place.primeSpectrum F S c).asIdeal.ResidueField s) =
      place.toRingHom s := by
  simp [PolynomialPointPlace.idealResidueEquiv,
    Ideal.ResidueField.lift_algebraMap]

theorem PolynomialPointPlace.residueFieldMap_bijective
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) :
    let p := polynomialPointIdeal F c
    let q := (place.primeSpectrum F S c).asIdeal
    Function.Bijective
      (Ideal.ResidueField.map p q (algebraMap F[X] S)
        (place.pointIdeal_eq_under F S c)) := by
  let p := polynomialPointIdeal F c
  let q := (place.primeSpectrum F S c).asIdeal
  let m : p.ResidueField →+* q.ResidueField :=
    Ideal.ResidueField.map p q (algebraMap F[X] S)
      (place.pointIdeal_eq_under F S c)
  let ep := polynomialPointResidueEquiv F c
  let eq := place.idealResidueEquiv F S c
  have hcomp : eq.toRingHom.comp m = ep.toRingHom := by
    apply Ideal.ResidueField.ringHom_ext
    apply RingHom.ext
    intro f
    change eq (m (algebraMap F[X] p.ResidueField f)) =
      ep (algebraMap F[X] p.ResidueField f)
    rw [Ideal.ResidueField.map_algebraMap,
      PolynomialPointPlace.idealResidueEquiv_algebraMap,
      polynomialPointResidueEquiv_algebraMap, place.overPoint]
  constructor
  · exact RingHom.injective m
  · intro y
    refine ⟨ep.symm (eq y), ?_⟩
    apply eq.injective
    change (eq.toRingHom.comp m) (ep.symm (eq y)) = eq y
    rw [hcomp]
    simp

theorem PolynomialPointPlace.residue_finrank_eq_one
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    (c : F) (place : PolynomialPointPlace F S c) :
    let p := polynomialPointIdeal F c
    let q := (place.primeSpectrum F S c).asIdeal
    letI : q.LiesOver p :=
      ⟨place.pointIdeal_eq_under F S c⟩
    letI := Localization.AtPrime.algebraOfLiesOver p q
    Module.finrank p.ResidueField q.ResidueField = 1 := by
  let p := polynomialPointIdeal F c
  let q := (place.primeSpectrum F S c).asIdeal
  letI : q.LiesOver p :=
    ⟨place.pointIdeal_eq_under F S c⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  change Function.Bijective
    (Ideal.ResidueField.map p q (algebraMap F[X] S)
      (Ideal.over_def q p))
  simpa using
    place.residueFieldMap_bijective F S c

theorem fiberAlgHom_local_finrank_eq_one_of_map_eq_maximalIdeal
    (F S : Type*) [Field F] [CommRing S] [Algebra F[X] S]
    [Algebra.QuasiFinite F[X] S]
    (hinjective : Function.Injective (algebraMap F[X] S))
    (c : F)
    (psi : (polynomialPointIdeal F c).Fiber S →ₐ[
      (polynomialPointIdeal F c).ResidueField]
      (polynomialPointIdeal F c).ResidueField)
    (hmap :
      letI : (RingHom.ker psi).IsPrime := RingHom.ker_isPrime _
      (polynomialPointIdeal F c).map
          (algebraMap F[X]
            (Localization.AtPrime
              ((RingHom.ker psi).comap
                Algebra.TensorProduct.includeRight))) =
        IsLocalRing.maximalIdeal
          (Localization.AtPrime
            ((RingHom.ker psi).comap
              Algebra.TensorProduct.includeRight))) :
    letI : (RingHom.ker psi).IsPrime := RingHom.ker_isPrime _
    Module.finrank (polynomialPointIdeal F c).ResidueField
      (Localization.AtPrime (RingHom.ker psi)) = 1 := by
  let p := polynomialPointIdeal F c
  let P : PrimeSpectrum (p.Fiber S) :=
    ⟨RingHom.ker psi, RingHom.ker_isPrime psi⟩
  let place := fiberAlgHomToPolynomialPointPlaceData F S hinjective c psi
  have hQq : P.asIdeal.comap Algebra.TensorProduct.includeRight =
      (place.primeSpectrum F S c).asIdeal := by
    ext s
    simp [P, place, fiberAlgHomToPolynomialPointPlaceData,
      fiberAlgHomToPolynomialPointPlace,
      PolynomialPointPlace.primeSpectrum]
  apply fiberPoint_finrank_eq_one_of_map_eq_maximalIdeal F[X] S p P
  · simpa [p, P] using hmap
  · dsimp only
    let Q := P.asIdeal.comap Algebra.TensorProduct.includeRight
    let q := (place.primeSpectrum F S c).asIdeal
    letI : Q.IsPrime := P.2.comap Algebra.TensorProduct.includeRight
    letI : q.IsPrime := inferInstance
    letI : Q.LiesOver p := ⟨
      (place.pointIdeal_eq_under F S c).trans
        (congrArg (fun I : Ideal S ↦ I.under F[X]) hQq.symm)⟩
    letI : Algebra (Localization.AtPrime p) (Localization.AtPrime Q) :=
      Localization.AtPrime.algebraOfLiesOver p Q
    letI : Localization.AtPrime.IsLiesOverAlgebra p Q := inferInstance
    letI : q.LiesOver p := ⟨place.pointIdeal_eq_under F S c⟩
    letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
      Localization.AtPrime.algebraOfLiesOver p q
    letI : Localization.AtPrime.IsLiesOverAlgebra p q := inferInstance
    let e : Q.ResidueField ≃ₐ[p.ResidueField] q.ResidueField :=
      Ideal.residueFieldAlgEquiv' p Q q (AlgEquiv.refl) (by
        ext x
        dsimp [Q, q]
        rw [hQq]
        simp)
    rw [e.toLinearEquiv.finrank_eq]
    exact place.residue_finrank_eq_one F S c

end MatrixSubspace

