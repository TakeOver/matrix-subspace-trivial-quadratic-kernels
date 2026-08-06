import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.QuasiFinite.Basic

set_option autoImplicit false

namespace AnchorBranchDominance

open scoped Polynomial

variable (R A : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [CommRing A] [Algebra R A]

def localBranchIdeal (q : Ideal A) [q.IsPrime] : Ideal A :=
  RingHom.ker (algebraMap A (Localization.AtPrime q))

instance localBranchIdeal_isPrime (q : Ideal A) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] :
    (localBranchIdeal A q).IsPrime :=
  RingHom.ker_isPrime (algebraMap A (Localization.AtPrime q))

theorem localBranchIdeal_le (q : Ideal A) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] :
    localBranchIdeal A q ≤ q := by
  rw [localBranchIdeal]
  refine (Ideal.ker_le_comap
    (K := IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (algebraMap A (Localization.AtPrime q))).trans_eq ?_
  exact Localization.AtPrime.under_maximalIdeal

theorem under_localBranchIdeal_eq_bot
    (q : Ideal A) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    (r : R) (hr : r ∈ q.under R)
    (hr0 : algebraMap R (Localization.AtPrime q) r ≠ 0) :
    (localBranchIdeal A q).under R = ⊥ := by
  let P : Ideal R := (localBranchIdeal A q).under R
  have hPprime : P.IsPrime := Ideal.comap_isPrime
    (algebraMap R A) (localBranchIdeal A q)
  have hQprime : (q.under R).IsPrime := Ideal.comap_isPrime
    (algebraMap R A) q
  have hPle : P ≤ q.under R :=
    Ideal.comap_mono (localBranchIdeal_le A q)
  by_contra hP0
  have hPmax : P.IsMaximal := IsPrime.to_maximal_ideal hP0
  have hPeq : P = q.under R := hPmax.eq_of_le hQprime.ne_top hPle
  have hrP : r ∈ P := hPeq.symm ▸ hr
  apply hr0
  have hzero : algebraMap A (Localization.AtPrime q) (algebraMap R A r) = 0 := by
    exact RingHom.mem_ker.mp hrP
  simpa only [IsScalarTower.algebraMap_apply R A (Localization.AtPrime q)] using hzero

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem localBranchIdeal_quasiFiniteAt
    (q : Ideal A) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    [Algebra.QuasiFiniteAt R q] :
    Algebra.QuasiFiniteAt R (localBranchIdeal A q) :=
  Algebra.QuasiFiniteAt.of_le (localBranchIdeal_le A q)

omit [IsPrincipalIdealRing R] in
theorem finite_residueField_of_under_eq_bot
    (P : Ideal A) [P.IsPrime] [Algebra.QuasiFiniteAt R P]
    (hP : P.under R = ⊥) :
    letI : P.LiesOver (⊥ : Ideal R) := ⟨hP.symm⟩
    letI : Algebra (Localization.AtPrime (⊥ : Ideal R))
        (Localization.AtPrime P) :=
      Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) P
    Module.Finite (⊥ : Ideal R).ResidueField P.ResidueField := by
  letI : P.LiesOver (⊥ : Ideal R) := ⟨hP.symm⟩
  letI : Algebra (Localization.AtPrime (⊥ : Ideal R))
      (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) P
  letI : Localization.AtPrime.IsLiesOverAlgebra (⊥ : Ideal R) P :=
    inferInstance
  exact inferInstance

end AnchorBranchDominance

