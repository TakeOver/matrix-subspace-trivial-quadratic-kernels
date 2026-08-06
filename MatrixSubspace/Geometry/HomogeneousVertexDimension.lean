import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false

   
                                          

                                                                                                
                                                                                        
                
  

open scoped nonZeroDivisors

namespace MatrixSubspace.HomogeneousVertexDimension

open MvPolynomial

variable {ι K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

section IntegralHeight

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Algebra.IsIntegral R A]

private theorem primeSpectrumComap_strictMono_of_isIntegral :
    StrictMono (PrimeSpectrum.comap (algebraMap R A)) := by
  intro P Q hPQ
  change P.asIdeal.comap (algebraMap R A) < Q.asIdeal.comap (algebraMap R A)
  have hPQideal : P.asIdeal < Q.asIdeal := hPQ
  obtain ⟨hPQle, x, hxQ, hxP⟩ := SetLike.lt_iff_le_and_exists.mp hPQideal
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hPQle ⟨hxQ, hxP⟩
    (Algebra.IsIntegral.isIntegral x)

                                                                                                
                                                                                  
theorem height_eq_height_under_of_isIntegral_of_hasGoingDown [Algebra.HasGoingDown R A]
    (P : Ideal A) [P.IsPrime] : P.height = (P.under R).height := by
  let f := PrimeSpectrum.comap (algebraMap R A)
  have hf : StrictMono f := primeSpectrumComap_strictMono_of_isIntegral
  let x : PrimeSpectrum A := ⟨P, inferInstance⟩
  have hlift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum R, b < f a →
      ∃ a' : PrimeSpectrum A, a' < a ∧ f a' = b := by
    intro a b hba
    have hba' : b.asIdeal < a.asIdeal.under R := hba
    obtain ⟨P', hP'a, hP'prime, hP'over⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt a.asIdeal hba'
    exact ⟨⟨P', hP'prime⟩, hP'a, PrimeSpectrum.ext_iff.mpr hP'over.over.symm⟩
  calc
    P.height = Order.height x := PrimeSpectrum.height_eq_orderHeight x
    _ = Order.height (f x) := Order.height_eq_of_strictMono f hf hlift x
    _ = (P.under R).height := (PrimeSpectrum.height_eq_orderHeight (f x)).symm

                                                                                                 
                                                           
theorem ringKrullDim_eq_of_isIntegral_of_hasGoingDown [FaithfulSMul R A]
    [Algebra.HasGoingDown R A] : ringKrullDim A = ringKrullDim R := by
  apply le_antisymm
  · rw [ringKrullDim, ringKrullDim]
    exact Order.krullDim_le_of_strictMono _ primeSpectrumComap_strictMono_of_isIntegral
  · rw [ringKrullDim_le_iff_height_le]
    intro p hp
    letI : p.IsPrime := hp
    let Q : p.primesOver A := Classical.choice inferInstance
    have hQ : Q.1.height = p.height := by
      rw [height_eq_height_under_of_isIntegral_of_hasGoingDown (R := R) Q.1, ← Q.2.2.over]
    rw [← hQ]
    exact Ideal.height_le_ringKrullDim_of_isPrime

end IntegralHeight

section PolynomialMaximalHeight

                                                                                               
                           
theorem mvPolynomial_maximal_height_eq_natCard [Finite ι]
    (M : Ideal (MvPolynomial ι K)) (hM : M.IsMaximal) :
    M.height = Nat.card ι := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e IH =>
      let E := MvPolynomial.renameEquiv K e
      let M' : Ideal (MvPolynomial _ K) := M.map E.symm
      letI : M.IsMaximal := hM
      letI : M'.IsMaximal := inferInstance
      calc
        M.height = M'.height := (E.symm.toRingEquiv.height_map M).symm
        _ = Nat.card _ := IH M' (by infer_instance)
        _ = Nat.card _ := by exact_mod_cast Nat.card_congr e
  | h_empty =>
      let E := MvPolynomial.isEmptyRingEquiv K PEmpty
      let M' : Ideal K := M.map E
      letI : M.IsMaximal := hM
      letI : M'.IsMaximal := inferInstance
      have hM' : M' = ⊥ := (M'.eq_bot_or_top).resolve_right (Ideal.IsMaximal.ne_top inferInstance)
      calc
        M.height = M'.height := (E.height_map M).symm
        _ = 0 := hM' ▸ Ideal.height_bot
        _ = Nat.card PEmpty := by simp
  | @h_option α _ IH =>
      let E := MvPolynomial.optionEquivLeft K α
      let P : Ideal (Polynomial (MvPolynomial α K)) := M.map E
      letI : M.IsMaximal := hM
      letI : P.IsMaximal := inferInstance
      let p : Ideal (MvPolynomial α K) := P.under (MvPolynomial α K)
      letI : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
      calc
        M.height = P.height := (E.toRingEquiv.height_map M).symm
        _ = p.height + 1 := Polynomial.height_eq_height_add_one p P
        _ = Nat.card α + 1 := by rw [IH p (by infer_instance)]
        _ = Nat.card (Option α) := by simp

theorem mvPolynomial_maximal_height_eq_ringKrullDim [Finite ι]
    (M : Ideal (MvPolynomial ι K)) (hM : M.IsMaximal) :
    (M.height : WithBot ℕ∞) = ringKrullDim (MvPolynomial ι K) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  norm_num [mvPolynomial_maximal_height_eq_natCard M hM]

end PolynomialMaximalHeight

section AffineDomainHeight

variable {A : Type*} [CommRing A] [IsDomain A]

                                                                                                 
                                                                   
theorem affineDomain_maximal_height_eq_ringKrullDim
    (K : Type*) [Field K] [Algebra K A] [Algebra.FiniteType K A]
    (M : Ideal A) (hM : M.IsMaximal) : (M.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hg_injective, hg_finite⟩ :=
    exists_finite_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin n) K
  letI : Algebra B A := g.toAlgebra
  letI : Module.Finite B A := hg_finite
  letI : FaithfulSMul B A :=
    (faithfulSMul_iff_algebraMap_injective B A).mpr hg_injective
  letI : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  letI : IsIntegrallyClosed B := UniqueFactorizationMonoid.instIsIntegrallyClosed
  letI : M.IsMaximal := hM
  let p : Ideal B := M.under B
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  have hheight : M.height = p.height :=
    height_eq_height_under_of_isIntegral_of_hasGoingDown (R := B) M
  have hp : (p.height : WithBot ℕ∞) = ringKrullDim B :=
    mvPolynomial_maximal_height_eq_ringKrullDim p (by infer_instance)
  have hdim : ringKrullDim A = ringKrullDim B :=
    ringKrullDim_eq_of_isIntegral_of_hasGoingDown (R := B) (A := A)
  calc
    (M.height : WithBot ℕ∞) = p.height := congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) hheight
    _ = ringKrullDim B := hp
    _ = ringKrullDim A := hdim.symm

end AffineDomainHeight

section QuotientHeight

variable {R : Type*} [CommRing R]

                                                                                             
          
theorem height_map_quotient_le {I P : Ideal R} [P.IsPrime] (hIP : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).height ≤ P.height := by
  letI : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hIP
  let x : PrimeSpectrum (R ⧸ I) := ⟨P.map (Ideal.Quotient.mk I), inferInstance⟩
  have h := Order.height_le_height_apply_of_strictMono
    (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) x
  calc
    (P.map (Ideal.Quotient.mk I)).height = Order.height x :=
      PrimeSpectrum.height_eq_orderHeight x
    _ ≤ Order.height (PrimeSpectrum.comap (Ideal.Quotient.mk I) x) := h
    _ = P.height := by
      rw [← PrimeSpectrum.height_eq_orderHeight]
      congr 2
      exact Ideal.comap_map_mk hIP

end QuotientHeight

                                                                              
noncomputable abbrev vertexIdeal : Ideal (MvPolynomial ι K) :=
  MvPolynomial.idealOfVars ι K

theorem mem_vertexIdeal_iff_coeff_zero (p : MvPolynomial ι K) :
    p ∈ vertexIdeal (ι := ι) (K := K) ↔ p.coeff 0 = 0 := by
  rw [show vertexIdeal (ι := ι) (K := K) = vertexIdeal (ι := ι) (K := K) ^ 1 by simp,
    MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa [this] using h

theorem vertexIdeal_eq_ker_constantCoeff :
    vertexIdeal (ι := ι) (K := K) = RingHom.ker MvPolynomial.constantCoeff := by
  ext p
  simp [mem_vertexIdeal_iff_coeff_zero, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]

theorem vertexIdeal_isMaximal :
    (vertexIdeal (ι := ι) (K := K)).IsMaximal := by
  rw [vertexIdeal_eq_ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective MvPolynomial.constantCoeff fun x =>
    ⟨MvPolynomial.C x, by simp⟩

theorem homogeneous_le_vertexIdeal {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    I ≤ vertexIdeal (ι := ι) (K := K) := by
  intro p hp
  rw [mem_vertexIdeal_iff_coeff_zero]
  by_contra hcoeff
  have hC : MvPolynomial.C (p.coeff 0) ∈ I := by
    simpa [MvPolynomial.homogeneousComponent_zero] using
      MvPolynomial.homogeneousComponent_mem_of_mem hI hp 0
  have hunit : IsUnit (MvPolynomial.C (p.coeff 0) : MvPolynomial ι K) :=
    (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C
  exact hIproper (I.eq_top_of_isUnit_mem hC hunit)

theorem minimalPrime_isHomogeneous {I P : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hP : P ∈ I.minimalPrimes) :
    P.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) := by
  rw [Ideal.IsHomogeneous.iff_eq]
  apply le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _)
  apply hP.2
  · refine ⟨hP.isPrime.homogeneousCore, ?_⟩
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono _ hP.le
  · exact Ideal.toIdeal_homogeneousCore_le _ _

theorem minimalPrime_le_vertexIdeal {I P : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hP : P ∈ I.minimalPrimes) :
    P ≤ vertexIdeal (ι := ι) (K := K) :=
  homogeneous_le_vertexIdeal (minimalPrime_isHomogeneous hI hP) hP.isPrime.ne_top

                                                         
noncomputable abbrev quotientVertexIdeal (I : Ideal (MvPolynomial ι K)) :
    Ideal (MvPolynomial ι K ⧸ I) :=
  (vertexIdeal (ι := ι) (K := K)).map (Ideal.Quotient.mk I)

                                                                                               
                                                                        
theorem map_minimalPrime_mem_minimalPrimes_quotient {I P : Ideal (MvPolynomial ι K)}
    (hP : P ∈ I.minimalPrimes) :
    P.map (Ideal.Quotient.mk I) ∈ minimalPrimes (MvPolynomial ι K ⧸ I) := by
  change P.map (Ideal.Quotient.mk I) ∈
    (⊥ : Ideal (MvPolynomial ι K ⧸ I)).minimalPrimes
  rw [← Ideal.map_bot (f := Ideal.Quotient.mk I),
    Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective,
    Ideal.mk_ker]
  simpa using (show P.map (Ideal.Quotient.mk I) ∈
    Ideal.map (Ideal.Quotient.mk I) '' I.minimalPrimes from ⟨P, hP, rfl⟩)

theorem map_minimalPrime_le_quotientVertex {I P : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hP : P ∈ I.minimalPrimes) :
    P.map (Ideal.Quotient.mk I) ≤ quotientVertexIdeal I :=
  Ideal.map_mono (minimalPrime_le_vertexIdeal hI hP)

theorem minimalPrime_quotient_le_quotientVertex {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    {Q : Ideal (MvPolynomial ι K ⧸ I)} (hQ : Q ∈ minimalPrimes (MvPolynomial ι K ⧸ I)) :
    Q ≤ quotientVertexIdeal I := by
  have hcomap : Q.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes := by
    have h := Ideal.minimalPrimes_comap_of_surjective Ideal.Quotient.mk_surjective hQ
    simpa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using h
  rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective Q]
  exact map_minimalPrime_le_quotientVertex hI hcomap

theorem quotientVertexIdeal_isMaximal {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    (quotientVertexIdeal I).IsMaximal := by
  letI : (vertexIdeal (ι := ι) (K := K)).IsMaximal := vertexIdeal_isMaximal
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact homogeneous_le_vertexIdeal hI hIproper

theorem quotientVertexIdeal_isPrime {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    (quotientVertexIdeal I).IsPrime :=
  (quotientVertexIdeal_isMaximal hI hIproper).isPrime

section DimensionFromComponents

variable {R : Type*} [CommRing R]

                                                                                         
theorem ltSeries_length_le_ringKrullDim_quotient (l : LTSeries (PrimeSpectrum R))
    {p : Ideal R} [p.IsPrime] (hp : p ≤ l.head.asIdeal) :
    (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have hp_le (i : Fin (l.length + 1)) : p ≤ (l i).asIdeal :=
    hp.trans (l.monotone (Fin.zero_le i))
  let e := p.primeSpectrumQuotientOrderIsoZeroLocus
  let L : LTSeries (PrimeSpectrum (R ⧸ p)) :=
    { length := l.length
      toFun := fun i => e.symm ⟨l i, hp_le i⟩
      step := fun i => e.symm.strictMono (l.step i) }
  simpa [ringKrullDim, L] using Order.LTSeries.length_le_krullDim L

                                                                                          
                                                    
theorem ringKrullDim_le_of_minimalPrime_quotient_le (d : WithBot ℕ∞)
    (h : ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) ≤ d) : ringKrullDim R ≤ d := by
  rw [ringKrullDim, Order.krullDim]
  apply iSup_le
  intro l
  obtain ⟨p, hp, hple⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := l.head.asIdeal) bot_le
  letI : p.IsPrime := hp.isPrime
  exact (ltSeries_length_le_ringKrullDim_quotient l hple).trans (h p hp)

end DimensionFromComponents

section AffineComponentHeight

variable {A : Type*} [CommRing A]

                                                                                                 
                                
theorem affinePrimeComponent_ringKrullDim_le_maximal_height
    (K : Type*) [Field K] [Algebra K A] [Algebra.FiniteType K A]
    {p m : Ideal A} [p.IsPrime] [m.IsMaximal] (hpm : p ≤ m) :
    ringKrullDim (A ⧸ p) ≤ (m.height : WithBot ℕ∞) := by
  let mp : Ideal (A ⧸ p) := m.map (Ideal.Quotient.mk p)
  letI : mp.IsMaximal := by
    apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    simpa [Ideal.mk_ker] using hpm
  calc
    ringKrullDim (A ⧸ p) = (mp.height : WithBot ℕ∞) :=
      (affineDomain_maximal_height_eq_ringKrullDim K mp (by infer_instance)).symm
    _ ≤ (m.height : WithBot ℕ∞) := WithBot.coe_le_coe.mpr (height_map_quotient_le hpm)

end AffineComponentHeight

                                                                                              
                                   
theorem minimalPrime_component_ringKrullDim_le_vertex_height [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤)
    {p : Ideal (MvPolynomial ι K ⧸ I)}
    (hp : p ∈ minimalPrimes (MvPolynomial ι K ⧸ I)) :
    ringKrullDim ((MvPolynomial ι K ⧸ I) ⧸ p) ≤ (quotientVertexIdeal I).height := by
  letI : Nontrivial (MvPolynomial ι K ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr hIproper
  letI : p.IsPrime := hp.isPrime
  letI : (quotientVertexIdeal I).IsMaximal := quotientVertexIdeal_isMaximal hI hIproper
  have hpm : p ≤ quotientVertexIdeal I := minimalPrime_quotient_le_quotientVertex hI hp
  exact affinePrimeComponent_ringKrullDim_le_maximal_height K hpm

                                                                                              
                                                                                          
theorem ringKrullDim_quotient_le_quotientVertex_height [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    ringKrullDim (MvPolynomial ι K ⧸ I) ≤ (quotientVertexIdeal I).height := by
  apply ringKrullDim_le_of_minimalPrime_quotient_le
  intro p hp
  exact minimalPrime_component_ringKrullDim_le_vertex_height hI hIproper hp

                                                                                           
                                                                                      
noncomputable abbrev localizationAtVertex (I : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) : Type _ :=
  let _ : (quotientVertexIdeal I).IsPrime := quotientVertexIdeal_isPrime hI hIproper
  Localization.AtPrime (quotientVertexIdeal I)

                                                                                                 
noncomputable abbrev localizedPrimeComponent (I P : Ideal (MvPolynomial ι K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    Ideal (localizationAtVertex I hI hIproper) :=
  (P.map (Ideal.Quotient.mk I)).map
    (algebraMap (MvPolynomial ι K ⧸ I) (localizationAtVertex I hI hIproper))

theorem localizedPrimeComponent_isPrime {I P : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤)
    (hP : P ∈ I.minimalPrimes) :
    (localizedPrimeComponent I P hI hIproper).IsPrime := by
  letI : (quotientVertexIdeal I).IsPrime := quotientVertexIdeal_isPrime hI hIproper
  letI : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    (map_minimalPrime_mem_minimalPrimes_quotient hP).isPrime
  exact Ideal.isPrime_map_of_isLocalizationAtPrime (quotientVertexIdeal I)
    (map_minimalPrime_le_quotientVertex hI hP)

                                                                                             
theorem localizedPrimeComponent_mem_minimalPrimes {I P : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤)
    (hP : P ∈ I.minimalPrimes) :
    localizedPrimeComponent I P hI hIproper ∈
      minimalPrimes (localizationAtVertex I hI hIproper) := by
  letI : (quotientVertexIdeal I).IsPrime := quotientVertexIdeal_isPrime hI hIproper
  letI : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    (map_minimalPrime_mem_minimalPrimes_quotient hP).isPrime
  change localizedPrimeComponent I P hI hIproper ∈
    (⊥ : Ideal (localizationAtVertex I hI hIproper)).minimalPrimes
  rw [← Ideal.map_bot (f := algebraMap (MvPolynomial ι K ⧸ I)
      (localizationAtVertex I hI hIproper)),
    IsLocalization.minimalPrimes_map (quotientVertexIdeal I).primeCompl]
  change (localizedPrimeComponent I P hI hIproper).under (MvPolynomial ι K ⧸ I) ∈
    minimalPrimes (MvPolynomial ι K ⧸ I)
  rw [Ideal.under_map_of_isLocalizationAtPrime (quotientVertexIdeal I)
    (map_minimalPrime_le_quotientVertex hI hP)]
  exact map_minimalPrime_mem_minimalPrimes_quotient hP

theorem localizationAtVertex_ringKrullDim_eq_height {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    ringKrullDim (localizationAtVertex I hI hIproper) =
      (quotientVertexIdeal I).height := by
  letI : (quotientVertexIdeal I).IsMaximal := quotientVertexIdeal_isMaximal hI hIproper
  letI : (quotientVertexIdeal I).IsPrime :=
    quotientVertexIdeal_isPrime hI hIproper
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (quotientVertexIdeal I)
    (localizationAtVertex I hI hIproper)

                                                                                              
                                                                
theorem localizationAtVertex_ringKrullDim_le {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    ringKrullDim (localizationAtVertex I hI hIproper) ≤
      ringKrullDim (MvPolynomial ι K ⧸ I) := by
  letI : (quotientVertexIdeal I).IsMaximal := quotientVertexIdeal_isMaximal hI hIproper
  letI : (quotientVertexIdeal I).IsPrime :=
    quotientVertexIdeal_isPrime hI hIproper
  rw [localizationAtVertex_ringKrullDim_eq_height hI hIproper]
  exact Ideal.height_le_ringKrullDim_of_isPrime (I := quotientVertexIdeal I)

                                                                         
theorem localizationAtVertex_ringKrullDim_eq_iff {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    ringKrullDim (localizationAtVertex I hI hIproper) =
        ringKrullDim (MvPolynomial ι K ⧸ I) ↔
      ringKrullDim (MvPolynomial ι K ⧸ I) ≤ (quotientVertexIdeal I).height := by
  rw [localizationAtVertex_ringKrullDim_eq_height hI hIproper]
  constructor
  · exact fun e => e.symm.le
  · intro h
    exact le_antisymm
      (Ideal.height_le_ringKrullDim_of_ne_top
        (I := quotientVertexIdeal I) (quotientVertexIdeal_isMaximal hI hIproper).ne_top)
      h

                                                                                               
                                                                                           
theorem localizationAtVertex_ringKrullDim_eq [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    ringKrullDim (localizationAtVertex I hI hIproper) =
      ringKrullDim (MvPolynomial ι K ⧸ I) :=
  (localizationAtVertex_ringKrullDim_eq_iff hI hIproper).mpr
    (ringKrullDim_quotient_le_quotientVertex_height hI hIproper)

                                                                                            
                       
theorem localizationAtVertex_ringKrullDim_eq_explicit [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    [_hvertex : (quotientVertexIdeal I).IsPrime]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hIproper : I ≠ ⊤) :
    ringKrullDim (Localization.AtPrime (quotientVertexIdeal I)) =
      ringKrullDim (MvPolynomial ι K ⧸ I) := by
  simpa [localizationAtVertex] using localizationAtVertex_ringKrullDim_eq hI hIproper

end MatrixSubspace.HomogeneousVertexDimension
