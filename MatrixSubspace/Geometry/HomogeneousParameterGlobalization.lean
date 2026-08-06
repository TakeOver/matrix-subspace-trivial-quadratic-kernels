import MatrixSubspace.Geometry.HomogeneousVertexDimension
import MatrixSubspace.ParameterSelection.QuadraticParameterReduction
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Regular.RegularSequence

set_option autoImplicit false

   
                                                           

                                                                                         
                                                                                             
                                                                                       
                                                                                           
                          
  

namespace MatrixSubspace.Geometry.HomogeneousParameterGlobalization

open scoped BigOperators
open MatrixSubspace.HomogeneousVertexDimension
open MatrixSubspace.ParameterSelection.QuadraticParameterReduction
open MvPolynomial

universe u v

variable {K : Type u} {ι : Type v} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable instance vertexIdealIsPrime :
    (vertexIdeal (ι := ι) (K := K)).IsPrime :=
  vertexIdeal_isMaximal.isPrime

                                                                
abbrev VertexLocalization :=
  Localization.AtPrime (vertexIdeal (ι := ι) (K := K))

                                                                                            
                  
private theorem homogeneousComponent_one_mul_X (s : MvPolynomial ι K) (i : ι) :
    homogeneousComponent 1 (s * X i) = C (s.coeff 0) * X i := by
  have h := DirectSum.coe_decompose_mul_add_of_right_mem
    (homogeneousSubmodule ι K) (i := 0) (j := 1) (a := s) (b := X i)
    (isHomogeneous_X (R := K) i)
  change
    (MvPolynomial.decomposition.decompose' (s * X i) 1 : MvPolynomial ι K) =
      (MvPolynomial.decomposition.decompose' s 0 : MvPolynomial ι K) * X i at h
  rw [MvPolynomial.decomposition.decompose'_apply,
    MvPolynomial.decomposition.decompose'_apply,
    MvPolynomial.homogeneousComponent_zero] at h
  exact h

                                                                                            
                                          
theorem radical_ne_top_of_localized_radical_eq_maximalIdeal
    (I : Ideal (MvPolynomial ι K))
    (hlocal :
      (I.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι)))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    I.radical ≠ ⊤ := by
  let L := VertexLocalization (K := K) (ι := ι)
  let f : MvPolynomial ι K →+* L := algebraMap _ _
  have hradLocal : I.radical.map f = IsLocalRing.maximalIdeal L := by
    calc
      I.radical.map f = (I.map f).radical :=
        IsLocalization.map_radical
          (vertexIdeal (ι := ι) (K := K)).primeCompl L I
      _ = IsLocalRing.maximalIdeal L := hlocal
  intro htop
  rw [htop, Ideal.map_top] at hradLocal
  exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top hradLocal.symm

                                                                                        
                                                                                          
                                    

                                                                                             
                                                                     
theorem radical_eq_vertexIdeal_of_localized_radical_eq_maximalIdeal
    (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K))
    (hlocal :
      (I.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι)))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    I.radical = vertexIdeal (ι := ι) (K := K) := by
  let L := VertexLocalization (K := K) (ι := ι)
  let f : MvPolynomial ι K →+* L := algebraMap _ _
  have hradLocal : I.radical.map f = IsLocalRing.maximalIdeal L := by
    calc
      I.radical.map f = (I.map f).radical :=
        IsLocalization.map_radical
          (vertexIdeal (ι := ι) (K := K)).primeCompl L I
      _ = IsLocalRing.maximalIdeal L := hlocal
  have hradProper : I.radical ≠ ⊤ :=
    radical_ne_top_of_localized_radical_eq_maximalIdeal I hlocal
  apply le_antisymm
  · exact homogeneous_le_vertexIdeal hI.radical hradProper
  · change Ideal.span (Set.range (X : ι → MvPolynomial ι K)) ≤ I.radical
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    have hxMax : f (X i) ∈ IsLocalRing.maximalIdeal L := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L
        (vertexIdeal (ι := ι) (K := K))]
      exact Ideal.subset_span (Set.mem_range_self i)
    have hxMap : f (X i) ∈ I.radical.map f := hradLocal.symm ▸ hxMax
    obtain ⟨s, hsOutside, hsMul⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (vertexIdeal (ι := ι) (K := K)).primeCompl L I.radical (X i)).mp hxMap
    have hsCoeff : s.coeff 0 ≠ 0 := by
      intro hsZero
      apply (Ideal.mem_primeCompl_iff.mp hsOutside)
      rw [mem_vertexIdeal_iff_coeff_zero]
      exact hsZero
    have hsComponent : homogeneousComponent 1 (s * X i) ∈ I.radical :=
      homogeneousComponent_mem_of_mem hI.radical hsMul 1
    rw [homogeneousComponent_one_mul_X] at hsComponent
    exact (Ideal.unit_mul_mem_iff_mem I.radical
      ((isUnit_iff_ne_zero.mpr hsCoeff).map C)).mp hsComponent

                                                                                               
                                               
theorem comap_localized_radical_eq_global_radical
    (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K))
    (hlocal :
      (I.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι)))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    (I.map (algebraMap (MvPolynomial ι K)
      (VertexLocalization (K := K) (ι := ι)))).radical.comap
        (algebraMap (MvPolynomial ι K)
          (VertexLocalization (K := K) (ι := ι))) = I.radical := by
  rw [hlocal]
  change
    (IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))).under
      (MvPolynomial ι K) = I.radical
  rw [IsLocalization.AtPrime.under_maximalIdeal
    (VertexLocalization (K := K) (ι := ι))
    (vertexIdeal (ι := ι) (K := K))]
  exact (radical_eq_vertexIdeal_of_localized_radical_eq_maximalIdeal I hI hlocal).symm

                                                                                              
          
theorem minimalPrimes_eq_singleton_vertexIdeal
    (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K))
    (hlocal :
      (I.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι)))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    I.minimalPrimes = {vertexIdeal (ι := ι) (K := K)} := by
  rw [← Ideal.radical_minimalPrimes]
  rw [radical_eq_vertexIdeal_of_localized_radical_eq_maximalIdeal I hI hlocal]
  exact Ideal.minimalPrimes_eq_subsingleton_self

                                                                                               
               
theorem ofList_isHomogeneous
    (ps : List (MvPolynomial ι K))
    (hps : ∀ p ∈ ps, ∃ n : ℕ, p.IsHomogeneous n) :
    (Ideal.ofList ps).IsHomogeneous (homogeneousSubmodule ι K) := by
  apply Ideal.homogeneous_span
  intro p hp
  obtain ⟨n, hn⟩ := hps p hp
  exact ⟨n, hn⟩

                                                                                            
                                                                               
theorem radical_ofList_eq_vertexIdeal_of_localized_radical_eq_maximalIdeal
    (ps : List (MvPolynomial ι K))
    (hps : ∀ p ∈ ps, ∃ n : ℕ, 0 < n ∧ p.IsHomogeneous n)
    (hlocal :
      (Ideal.ofList (ps.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι))))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    (Ideal.ofList ps).radical = vertexIdeal (ι := ι) (K := K) := by
  apply radical_eq_vertexIdeal_of_localized_radical_eq_maximalIdeal
    (I := Ideal.ofList ps)
  · exact ofList_isHomogeneous ps fun p hp =>
      let ⟨n, _, hn⟩ := hps p hp
      ⟨n, hn⟩
  · rw [Ideal.map_ofList]
    exact hlocal

                                                                                              
                      
theorem radical_ofList_eq_vertexIdeal_of_fixed_positive_degree
    (d : ℕ) (hd : 0 < d)
    (ps : List (MvPolynomial ι K))
    (hps : ∀ p ∈ ps, p.IsHomogeneous d)
    (hlocal :
      (Ideal.ofList (ps.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι))))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    (Ideal.ofList ps).radical = vertexIdeal (ι := ι) (K := K) :=
  radical_ofList_eq_vertexIdeal_of_localized_radical_eq_maximalIdeal ps
    (fun p hp => ⟨d, hd, hps p hp⟩) hlocal

section MatrixQuadrics

variable [Fintype ι]

                                                                                                 
theorem matrixQuadraticPolynomial_isHomogeneous
    (A : Matrix ι ι K) :
    (matrixQuadraticPolynomial A).IsHomogeneous 2 := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa only [zero_add, one_add_one_eq_two] using
    ((MvPolynomial.isHomogeneous_C (σ := ι) (A i j)).mul
      (MvPolynomial.isHomogeneous_X K i)).mul
      (MvPolynomial.isHomogeneous_X K j)

                                                                                             
                                                                                              
theorem radical_matrixQuadraticPolynomial_list_eq_vertexIdeal
    (As : List (Matrix ι ι K))
    (hlocal :
      (Ideal.ofList ((As.map matrixQuadraticPolynomial).map
        (algebraMap (MvPolynomial ι K)
          (VertexLocalization (K := K) (ι := ι))))).radical =
            IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι))) :
    (Ideal.ofList (As.map matrixQuadraticPolynomial)).radical =
      vertexIdeal (ι := ι) (K := K) := by
  apply radical_ofList_eq_vertexIdeal_of_fixed_positive_degree
    2 (by norm_num) (As.map matrixQuadraticPolynomial)
  · intro p hp
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hp
    exact matrixQuadraticPolynomial_isHomogeneous A
  · exact hlocal

end MatrixQuadrics

end MatrixSubspace.Geometry.HomogeneousParameterGlobalization
