import Mathlib.RingTheory.RamificationInertia.Basic

set_option autoImplicit false

namespace MatrixSubspace

theorem fiberPoint_finrank_eq_length_mul_residue
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.QuasiFinite R S]
    (p : Ideal R) [p.IsPrime]
    (P : PrimeSpectrum (p.Fiber S)) :
    let Q := P.asIdeal.comap Algebra.TensorProduct.includeRight
    letI := Localization.AtPrime.algebraOfLiesOver p Q
    let Sr := Localization.AtPrime Q
    Module.finrank p.ResidueField (Localization.AtPrime P.asIdeal) =
      (Module.length Sr
        (Sr ⧸ p.map (algebraMap R Sr))).toNat *
      Module.finrank p.ResidueField Q.ResidueField := by
  let Q := P.asIdeal.comap Algebra.TensorProduct.includeRight
  letI := Localization.AtPrime.algebraOfLiesOver p Q
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime P.asIdeal
  let Sr := Localization.AtPrime Q
  let κp := p.ResidueField
  let κQ := Q.ResidueField
  let C := Sr ⧸ p.map (algebraMap R Sr)
  suffices Module.length Sr C * Module.finrank κp κQ =
      Module.finrank κp Sq by
    simpa using (congrArg ENat.toNat this).symm
  calc
    Module.length Sr C * Module.finrank κp κQ =
        Module.length Sr C * Module.length κp κQ := by
      rw [Module.length_eq_finrank]
    _ = Module.length Rp C :=
      (IsLocalRing.length_restrictScalars Rp Sr C).symm
    _ = Module.length Rp Sq :=
      (Ideal.Fiber.localizationAlgEquivQuotient p P.asIdeal).toLinearEquiv.length_eq.symm
    _ = Module.length κp Sq :=
      Module.length_eq_of_surjective IsLocalRing.residue_surjective
    _ = Module.finrank κp Sq := Module.length_eq_finrank κp Sq

theorem fiberPoint_finrank_eq_one_of_map_eq_maximalIdeal
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.QuasiFinite R S]
    (p : Ideal R) [p.IsPrime]
    (P : PrimeSpectrum (p.Fiber S))
    (hmap :
      p.map (algebraMap R
        (Localization.AtPrime
          (P.asIdeal.comap Algebra.TensorProduct.includeRight))) =
      IsLocalRing.maximalIdeal
        (Localization.AtPrime
          (P.asIdeal.comap Algebra.TensorProduct.includeRight)))
    (hres :
      let Q := P.asIdeal.comap Algebra.TensorProduct.includeRight
      letI := Localization.AtPrime.algebraOfLiesOver p Q
      Module.finrank p.ResidueField Q.ResidueField = 1) :
    Module.finrank p.ResidueField
      (Localization.AtPrime P.asIdeal) = 1 := by
  let Q := P.asIdeal.comap Algebra.TensorProduct.includeRight
  let Sr := Localization.AtPrime Q
  have hlength : Module.length Sr
      (Sr ⧸ p.map (algebraMap R Sr)) = 1 := by
    rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom,
      ← Ideal.isMaximal_def, hmap]
    exact IsLocalRing.maximalIdeal.isMaximal Sr
  rw [fiberPoint_finrank_eq_length_mul_residue R S p P,
    hlength, ENat.toNat_one, hres, one_mul]

end MatrixSubspace

