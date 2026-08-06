import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero

set_option autoImplicit false

   
                                                             

                                                                                            
                                                                                      
                                                                                  
                                                                           
  

namespace MatrixSubspace.ParameterSelection.LocalParameterSelection

universe u v

variable {K : Type u} {R : Type v}
variable [Field K] [Infinite K]
variable [CommRing R] [Algebra K R] [IsNoetherianRing R] [IsLocalRing R]

                                                                                         
noncomputable def minimalPrimeSubspace (W : Submodule K R) (J : Ideal R)
    (p : J.minimalPrimes) : Submodule K W :=
  (p.1.restrictScalars K).comap W.subtype

@[simp]
theorem mem_minimalPrimeSubspace_iff (W : Submodule K R) (J : Ideal R)
    (p : J.minimalPrimes) (x : W) :
    x ∈ minimalPrimeSubspace W J p ↔ (x : R) ∈ p.1 := by
  rfl

                                                                                             
                                  
theorem minimalPrimeSubspace_ne_top
    (W : Submodule K R) (J : Ideal R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R)
    (hdim : 0 < ringKrullDim (R ⧸ J))
    (p : J.minimalPrimes) :
    minimalPrimeSubspace W J p ≠ ⊤ := by
  intro hpTop
  have hWleP : (W : Set R) ⊆ (p.1 : Set R) := by
    intro x hx
    let xW : W := ⟨x, hx⟩
    have : xW ∈ minimalPrimeSubspace W J p := by
      rw [hpTop]
      exact Submodule.mem_top
    exact (mem_minimalPrimeSubspace_iff W J p xW).mp this
  have hspanLe : Ideal.span (W : Set R) ≤ p.1 := Ideal.span_le.mpr hWleP
  have hmaxLe : IsLocalRing.maximalIdeal R ≤ p.1 := by
    rw [← hW]
    exact p.2.isPrime.radical_le_iff.mpr hspanLe
  have hpLeMax : p.1 ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal p.2.isPrime.ne_top
  have hpEq : p.1 = IsLocalRing.maximalIdeal R :=
    le_antisymm hpLeMax hmaxLe
  have hzero : ringKrullDim (R ⧸ J) ≤ 0 := by
    apply Ring.krullDimLE_iff.mp
    rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro q hq
    have hqLeP : q ≤ p.1 := by
      rw [hpEq]
      exact IsLocalRing.le_maximalIdeal hq.isPrime.ne_top
    have hpmin : J.IsMinimalPrime p.1 := p.2
    have hpq : p.1 = q := hpmin.eq_of_ge ⟨hq.isPrime, hq.le⟩ hqLeP
    rw [← hpq, hpEq]
    exact IsLocalRing.maximalIdeal.isMaximal R
  exact (not_lt_of_ge hzero) hdim

                                                                   
theorem exists_mem_forall_not_mem_minimalPrimes
    (W : Submodule K R) (J : Ideal R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R)
    (hdim : 0 < ringKrullDim (R ⧸ J)) :
    ∃ x : R, x ∈ W ∧ ∀ p ∈ J.minimalPrimes, x ∉ p := by
  letI : Finite J.minimalPrimes :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (minimalPrimeSubspace W J)
    (minimalPrimeSubspace_ne_top W J hW hdim)
  refine ⟨x, x.property, ?_⟩
  intro p hp
  let p' : J.minimalPrimes := ⟨p, hp⟩
  intro hxp
  exact hx p' ((mem_minimalPrimeSubspace_iff W J p' x).mpr hxp)

                                                                                            
                                                                                                
                      
theorem exists_mem_and_supportDim_quotSMulTop_succ_eq
    (W : Submodule K R) (J : Ideal R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R)
    (hdim : 0 < ringKrullDim (R ⧸ J)) :
    ∃ x : R,
      x ∈ W ∧
      Module.supportDim R (QuotSMulTop x (R ⧸ J)) + 1 =
        ringKrullDim (R ⧸ J) := by
  obtain ⟨x, hxW, hxMin⟩ := exists_mem_forall_not_mem_minimalPrimes W J hW hdim
  refine ⟨x, hxW, ?_⟩
  rw [← Module.supportDim_quotient_eq_ringKrullDim]
  apply Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
  · simpa [Ideal.annihilator_quotient] using hxMin
  · rw [← hW]
    exact Ideal.le_radical (Ideal.subset_span hxW)

                                                                                       
                                            
noncomputable def quotSMulTopQuotientEquivSupSpan (J : Ideal R) (x : R) :
    QuotSMulTop x (R ⧸ J) ≃ₗ[R] R ⧸ (J ⊔ Ideal.span {x}) :=
  Submodule.quotEquivOfEq _ _ (by
      rw [Ideal.Quotient.smul_top]
      simp [Ideal.span, Submodule.map_span]) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup J (Ideal.span {x})

                                                                                              
                                                           
theorem exists_mem_and_ringKrullDim_quotient_sup_span_succ_eq
    (W : Submodule K R) (J : Ideal R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R)
    (hdim : 0 < ringKrullDim (R ⧸ J)) :
    ∃ x : R,
      x ∈ W ∧
      ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) + 1 =
        ringKrullDim (R ⧸ J) := by
  obtain ⟨x, hxW, hxDim⟩ :=
    exists_mem_and_supportDim_quotSMulTop_succ_eq W J hW hdim
  refine ⟨x, hxW, ?_⟩
  rw [← Module.supportDim_quotient_eq_ringKrullDim]
  rw [← Module.supportDim_eq_of_equiv (quotSMulTopQuotientEquivSupSpan J x)]
  exact hxDim

private theorem withBotENat_add_one_injective :
    Function.Injective (fun d : WithBot ℕ∞ => d + 1) := by
  intro a b hab
  cases a with
  | bot =>
      cases b with
      | bot => rfl
      | coe b =>
          have hfalse : (⊥ : WithBot ℕ∞) = ((b + 1 : ℕ∞) : WithBot ℕ∞) := by
            simpa [← WithBot.coe_one, ← WithBot.coe_add] using hab
          exact (WithBot.bot_ne_coe hfalse).elim
  | coe a =>
      cases b with
      | bot => simp at hab
      | coe b =>
          apply WithBot.coe_eq_coe.mpr
          apply ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
          simpa [add_comm, ← WithBot.coe_one, ← WithBot.coe_add] using hab

                                                                                        
                                                                                          
                                                                                                 
                                                    
theorem exists_list_mem_and_ringKrullDim_quotient_sup_ofList_eq
    (W : Submodule K R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R) :
    ∀ (J : Ideal R) (n : ℕ),
      ringKrullDim (R ⧸ J) = n →
        ∃ xs : List R,
          xs.length = n ∧
          (∀ x ∈ xs, x ∈ W) ∧
          ringKrullDim (R ⧸ (J ⊔ Ideal.ofList xs)) = 0 := by
  intro J n hdim
  induction n generalizing J with
  | zero =>
      refine ⟨[], rfl, ?_, ?_⟩
      · simp
      · have hIdeal : J ⊔ Ideal.ofList ([] : List R) = J := by simp
        rw [hIdeal]
        exact hdim
  | succ n ih =>
      have hpos : 0 < ringKrullDim (R ⧸ J) := by
        rw [hdim]
        change ((0 : ℕ∞) : WithBot ℕ∞) < ((n.succ : ℕ∞) : WithBot ℕ∞)
        exact WithBot.coe_lt_coe.mpr (ENat.coe_lt_coe.mpr (Nat.zero_lt_succ n))
      obtain ⟨x, hxW, hxDim⟩ :=
        exists_mem_and_ringKrullDim_quotient_sup_span_succ_eq W J hW hpos
      have hnext :
          ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) = n := by
        apply withBotENat_add_one_injective
        calc
          ringKrullDim (R ⧸ (J ⊔ Ideal.span {x})) + 1 =
              ringKrullDim (R ⧸ J) := hxDim
          _ = n.succ := hdim
          _ = (n : WithBot ℕ∞) + 1 := by simp
      obtain ⟨xs, hxsLength, hxsW, hxsDim⟩ :=
        ih (J := J ⊔ Ideal.span {x}) hnext
      refine ⟨x :: xs, by simp [hxsLength], ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hxW
        · exact hxsW y hy
      · rw [Ideal.ofList_cons, ← sup_assoc]
        exact hxsDim

                                                                                                
                        
theorem radical_eq_maximalIdeal_of_ringKrullDim_quotient_eq_zero
    (I : Ideal R) (hdim : ringKrullDim (R ⧸ I) = 0) :
    I.radical = IsLocalRing.maximalIdeal R := by
  have hI : I ≠ ⊤ := by
    intro htop
    subst I
    have hbot : ringKrullDim (R ⧸ (⊤ : Ideal R)) = ⊥ :=
      ringKrullDim_eq_bot_of_subsingleton
    rw [hdim] at hbot
    exact WithBot.zero_ne_bot hbot
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  haveI : Ring.KrullDimLE 0 (R ⧸ I) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  have hMinMax : ∀ p ∈ I.minimalPrimes, p.IsMaximal :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mp inferInstance
  rw [← Ideal.sInf_minimalPrimes]
  apply le_antisymm
  · obtain ⟨p, hpMin, -⟩ := Ideal.exists_minimalPrimes_le
      (J := IsLocalRing.maximalIdeal R) (IsLocalRing.le_maximalIdeal hI)
    exact (sInf_le hpMin).trans_eq (IsLocalRing.eq_maximalIdeal (hMinMax p hpMin))
  · refine le_sInf fun p hpMin => ?_
    exact le_of_eq (IsLocalRing.eq_maximalIdeal (hMinMax p hpMin)).symm

                                                                                               
                                                        
theorem exists_list_mem_and_radical_sup_ofList_eq_maximalIdeal
    (W : Submodule K R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R)
    (J : Ideal R) (n : ℕ)
    (hdim : ringKrullDim (R ⧸ J) = n) :
    ∃ xs : List R,
      xs.length = n ∧
      (∀ x ∈ xs, x ∈ W) ∧
      (J ⊔ Ideal.ofList xs).radical = IsLocalRing.maximalIdeal R := by
  obtain ⟨xs, hxsLength, hxsW, hxsDim⟩ :=
    exists_list_mem_and_ringKrullDim_quotient_sup_ofList_eq W hW J n hdim
  exact ⟨xs, hxsLength, hxsW,
    radical_eq_maximalIdeal_of_ringKrullDim_quotient_eq_zero _ hxsDim⟩

                                                                                               
                                                                                                
           
theorem exists_list_mem_and_radical_ofList_eq_maximalIdeal
    (W : Submodule K R)
    (hW : (Ideal.span (W : Set R)).radical = IsLocalRing.maximalIdeal R)
    (n : ℕ) (hdim : ringKrullDim R = n) :
    ∃ xs : List R,
      xs.length = n ∧
      (∀ x ∈ xs, x ∈ W) ∧
      (Ideal.ofList xs).radical = IsLocalRing.maximalIdeal R := by
  have hdimBot : ringKrullDim (R ⧸ (⊥ : Ideal R)) = n :=
    (RingEquiv.quotientBot R).ringKrullDim.trans hdim
  obtain ⟨xs, hxsLength, hxsW, hxsRadical⟩ :=
    exists_list_mem_and_radical_sup_ofList_eq_maximalIdeal W hW ⊥ n hdimBot
  exact ⟨xs, hxsLength, hxsW, by simpa using hxsRadical⟩

end MatrixSubspace.ParameterSelection.LocalParameterSelection
