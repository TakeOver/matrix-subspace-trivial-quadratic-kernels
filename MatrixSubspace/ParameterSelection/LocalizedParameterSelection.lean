import MatrixSubspace.Geometry.HomogeneousVertexDimension
import MatrixSubspace.ParameterSelection.LocalParameterSelection
import Mathlib.RingTheory.Localization.Ideal

set_option autoImplicit false

   
                                                                  

                                                                                              
                                                                                              
                                                                                            
                                        
  

namespace MatrixSubspace.ParameterSelection.LocalizedParameterSelection

universe u v

open MatrixSubspace.HomogeneousVertexDimension

variable {K : Type u} {ι : Type v} [Field K]

noncomputable instance vertexIdealIsPrime :
    (vertexIdeal (ι := ι) (K := K)).IsPrime :=
  vertexIdeal_isMaximal.isPrime

                                                               
abbrev VertexLocalization :=
  Localization.AtPrime (vertexIdeal (ι := ι) (K := K))

                                                                 
noncomputable def localizationLinearMap :
    MvPolynomial ι K →ₗ[K] VertexLocalization (K := K) (ι := ι) :=
  (IsScalarTower.toAlgHom K (MvPolynomial ι K)
    (VertexLocalization (K := K) (ι := ι))).toLinearMap

                                                                    
noncomputable def localizedSubmodule (W : Submodule K (MvPolynomial ι K)) :
    Submodule K (VertexLocalization (K := K) (ι := ι)) :=
  W.map (localizationLinearMap (K := K) (ι := ι))

theorem coe_localizedSubmodule (W : Submodule K (MvPolynomial ι K)) :
    (localizedSubmodule W : Set (VertexLocalization (K := K) (ι := ι))) =
      algebraMap (MvPolynomial ι K) (VertexLocalization (K := K) (ι := ι)) '' (W : Set _) := by
  ext z
  simp [localizedSubmodule, localizationLinearMap]

theorem span_localizedSubmodule (W : Submodule K (MvPolynomial ι K)) :
    Ideal.span (localizedSubmodule W : Set (VertexLocalization (K := K) (ι := ι))) =
      (Ideal.span (W : Set (MvPolynomial ι K))).map
        (algebraMap (MvPolynomial ι K) (VertexLocalization (K := K) (ι := ι))) := by
  rw [Ideal.map_span, coe_localizedSubmodule]

                                                                                          
theorem radical_span_localizedSubmodule_eq_maximalIdeal
    (W : Submodule K (MvPolynomial ι K))
    (hW : (Ideal.span (W : Set (MvPolynomial ι K))).radical =
      vertexIdeal (ι := ι) (K := K)) :
    (Ideal.span (localizedSubmodule W :
      Set (VertexLocalization (K := K) (ι := ι)))).radical =
        IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι)) := by
  rw [span_localizedSubmodule]
  rw [← IsLocalization.map_radical
    (vertexIdeal (ι := ι) (K := K)).primeCompl
    (VertexLocalization (K := K) (ι := ι))]
  rw [hW, Localization.AtPrime.map_eq_maximalIdeal]

                                                                     
theorem vertexLocalization_ringKrullDim [Finite ι] :
    ringKrullDim (VertexLocalization (K := K) (ι := ι)) = Nat.card ι := by
  calc
    ringKrullDim (VertexLocalization (K := K) (ι := ι)) =
        (vertexIdeal (ι := ι) (K := K)).height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height
        (vertexIdeal (ι := ι) (K := K))
        (VertexLocalization (K := K) (ι := ι))
    _ = Nat.card ι := congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞))
      (mvPolynomial_maximal_height_eq_natCard
        (vertexIdeal (ι := ι) (K := K)) vertexIdeal_isMaximal)

                                                                                     
theorem exists_localized_parameter_list [Infinite K] [Finite ι]
    (W : Submodule K (MvPolynomial ι K))
    (hW : (Ideal.span (W : Set (MvPolynomial ι K))).radical =
      vertexIdeal (ι := ι) (K := K)) :
    ∃ ys : List (VertexLocalization (K := K) (ι := ι)),
      ys.length = Nat.card ι ∧
      (∀ y ∈ ys, y ∈ localizedSubmodule W) ∧
      (Ideal.ofList ys).radical =
        IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι)) := by
  apply LocalParameterSelection.exists_list_mem_and_radical_ofList_eq_maximalIdeal
  · exact radical_span_localizedSubmodule_eq_maximalIdeal W hW
  · exact vertexLocalization_ringKrullDim

                                                                                            
theorem exists_list_lift_of_forall_mem_localizedSubmodule
    (W : Submodule K (MvPolynomial ι K)) :
    ∀ ys : List (VertexLocalization (K := K) (ι := ι)),
      (∀ y ∈ ys, y ∈ localizedSubmodule W) →
      ∃ xs : List (MvPolynomial ι K),
        xs.length = ys.length ∧
        (∀ x ∈ xs, x ∈ W) ∧
        xs.map (algebraMap (MvPolynomial ι K)
          (VertexLocalization (K := K) (ι := ι))) = ys := by
  intro ys hys
  induction ys with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons y ys ih =>
      have hy : y ∈ localizedSubmodule W := hys y (List.mem_cons_self)
      rw [localizedSubmodule] at hy
      obtain ⟨x, hxW, hxy⟩ := hy
      obtain ⟨xs, hxsLength, hxsW, hxsMap⟩ := ih fun z hz =>
        hys z (List.mem_cons_of_mem y hz)
      refine ⟨x :: xs, by simp [hxsLength], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxW
        · exact hxsW z hz
      · simp only [List.map_cons, hxsMap]
        congr 1

                                                                                         
                                                                                            
           
theorem exists_parameter_list_in_original_submodule [Infinite K] [Finite ι]
    (W : Submodule K (MvPolynomial ι K))
    (hW : (Ideal.span (W : Set (MvPolynomial ι K))).radical =
      vertexIdeal (ι := ι) (K := K)) :
    ∃ xs : List (MvPolynomial ι K),
      xs.length = Nat.card ι ∧
      (∀ x ∈ xs, x ∈ W) ∧
      (Ideal.ofList (xs.map (algebraMap (MvPolynomial ι K)
        (VertexLocalization (K := K) (ι := ι))))).radical =
          IsLocalRing.maximalIdeal (VertexLocalization (K := K) (ι := ι)) := by
  obtain ⟨ys, hysLength, hysW, hysRadical⟩ :=
    exists_localized_parameter_list W hW
  obtain ⟨xs, hxsLength, hxsW, hxsMap⟩ :=
    exists_list_lift_of_forall_mem_localizedSubmodule W ys hysW
  refine ⟨xs, hxsLength.trans hysLength, hxsW, ?_⟩
  rw [hxsMap]
  exact hysRadical

end MatrixSubspace.ParameterSelection.LocalizedParameterSelection
