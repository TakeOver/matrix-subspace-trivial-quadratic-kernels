import MatrixSubspace.Geometry.HomogeneousVertexDimension
import Mathlib.RingTheory.Jacobson.Ring

set_option autoImplicit false

   
                                                                

                                                                                            
                                                                                                  
                                                                                                 
                                                         
   

namespace MatrixSubspace.Geometry.AffineDomainLocalizationDimension

universe u v w

variable {K : Type u} {A : Type v} {S : Type w}

                                                                                               
                                                                                         
                                                                                              
theorem ringKrullDim_eq_of_isLocalizationAway
    [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing S] [Nontrivial S] [Algebra A S]
    (s : A) [IsLocalization.Away s S] :
    ringKrullDim S = ringKrullDim A := by
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  apply le_antisymm
  · rw [ringKrullDim_le_iff_height_le]
    intro P hP
    letI : P.IsPrime := hP
    calc
      (P.height : WithBot ℕ∞) = ((P.under A).height : WithBot ℕ∞) :=
        congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞))
          (IsLocalization.height_under (Submonoid.powers s) P).symm
      _ ≤ ringKrullDim A := Ideal.height_le_ringKrullDim_of_isPrime
  · obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := S)
    have hMunder : (M.under A).IsMaximal :=
      (IsLocalization.isMaximal_iff_isMaximal_disjoint S s M).mp hM |>.1
    calc
      ringKrullDim A = ((M.under A).height : WithBot ℕ∞) :=
        (MatrixSubspace.HomogeneousVertexDimension.affineDomain_maximal_height_eq_ringKrullDim
          K (M.under A) hMunder).symm
      _ = (M.height : WithBot ℕ∞) :=
        congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞))
          (IsLocalization.height_under (Submonoid.powers s) M)
      _ ≤ ringKrullDim S := by
        letI : M.IsPrime := hM.isPrime
        exact Ideal.height_le_ringKrullDim_of_isPrime

                                                                    
theorem ringKrullDim_localizationAway_eq
    [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (s : A) (hs : s ≠ 0) :
    ringKrullDim (Localization.Away s) = ringKrullDim A := by
  letI : Nontrivial (Localization.Away s) := by
    rw [nontrivial_iff]
    refine ⟨0, 1, ?_⟩
    intro h
    have hinj : Function.Injective
        (algebraMap A (Localization.Away s)) :=
      IsLocalization.injective (Localization.Away s)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
    exact zero_ne_one (hinj (by simpa using h))
  exact ringKrullDim_eq_of_isLocalizationAway (K := K) s

end MatrixSubspace.Geometry.AffineDomainLocalizationDimension
