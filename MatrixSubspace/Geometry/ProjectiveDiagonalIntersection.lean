import MatrixSubspace.Geometry.DiagonalIntersection
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

set_option autoImplicit false

   
                                                                          

                                                                                 
                                                                                             
                                                                                    
                                                                                                 
                                                                         

                                                                    
                                                                                           
                                                                                               
                                                                                                 
                        
  

namespace MatrixSubspace.Geometry.ProjectiveDiagonalIntersection

open scoped LinearAlgebra.Projectivization

universe u v

variable {K : Type u} [Field K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

attribute [local instance] MvPolynomial.weightedGradedAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

                                                                                                
def coxWeight : BiconeIndex ι → ℕ × ℕ
  | Sum.inl _ => (1, 0)
  | Sum.inr _ => (0, 1)

                                               
def leftWeight : BiconeIndex ι → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

                                                
def rightWeight : BiconeIndex ι → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

                                                                
def weightedScale {σ : Type*} (w : σ → ℕ) (a : K) (z : σ → K) : σ → K :=
  fun i => a ^ w i * z i

                                                                              
theorem eval_weightedScale_of_isWeightedHomogeneous
    {σ : Type*} (w : σ → ℕ) (a : K) (z : σ → K)
    (p : MvPolynomial σ K) {d : ℕ}
    (hp : p.IsWeightedHomogeneous w d) :
    MvPolynomial.eval (weightedScale w a z) p =
      a ^ d * MvPolynomial.eval z p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add]
  | monomial e r he =>
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      simp only [weightedScale, Finsupp.prod, mul_pow]
      rw [Finset.prod_mul_distrib]
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      have he' : ∑ i ∈ e.support, w i * e i = d := by
        calc
          ∑ i ∈ e.support, w i * e i =
              ∑ i ∈ e.support, e i * w i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [mul_comm]
          _ = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using he
      rw [he']
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem weightedScale_leftWeight_pairCoordinates (a : K) (x y : ι → K) :
    weightedScale (leftWeight (ι := ι)) a (pairCoordinates x y) =
      pairCoordinates (a • x) y := by
  funext s
  cases s <;> simp [weightedScale, leftWeight, pairCoordinates]

omit [Fintype ι] [DecidableEq ι] in
theorem weightedScale_rightWeight_pairCoordinates (a : K) (x y : ι → K) :
    weightedScale (rightWeight (ι := ι)) a (pairCoordinates x y) =
      pairCoordinates x (a • y) := by
  funext s
  cases s <;> simp [weightedScale, rightWeight, pairCoordinates]

omit [Fintype ι] [DecidableEq ι] in
theorem fst_weight_cox (e : BiconeIndex ι →₀ ℕ) :
    (Finsupp.weight (coxWeight (ι := ι)) e).1 =
      Finsupp.weight (leftWeight (ι := ι)) e := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add s c e hse hc ih =>
      cases s <;>
        simp [map_add, Finsupp.weight_single, coxWeight, leftWeight, ih]

omit [Fintype ι] [DecidableEq ι] in
theorem snd_weight_cox (e : BiconeIndex ι →₀ ℕ) :
    (Finsupp.weight (coxWeight (ι := ι)) e).2 =
      Finsupp.weight (rightWeight (ι := ι)) e := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add s c e hse hc ih =>
      cases s <;>
        simp [map_add, Finsupp.weight_single, coxWeight, rightWeight, ih]

omit [Fintype ι] [DecidableEq ι] in
theorem weight_one_eq_left_add_right (e : BiconeIndex ι →₀ ℕ) :
    Finsupp.weight (1 : BiconeIndex ι → ℕ) e =
      Finsupp.weight (leftWeight (ι := ι)) e +
        Finsupp.weight (rightWeight (ι := ι)) e := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add s c e hse hc ih =>
      cases s <;>
        simp [map_add, Finsupp.weight_single, leftWeight, rightWeight, ih,
          add_left_comm, add_comm]

omit [Fintype ι] [DecidableEq ι] in
                                                                         
theorem isWeightedHomogeneous_left_of_cox
    (p : MvPolynomial (BiconeIndex ι) K) (a b : ℕ)
    (hp : p.IsWeightedHomogeneous (coxWeight (ι := ι)) (a, b)) :
    p.IsWeightedHomogeneous (leftWeight (ι := ι)) a := by
  intro e he
  have h := congrArg Prod.fst (hp he)
  simpa only [fst_weight_cox] using h

omit [Fintype ι] [DecidableEq ι] in
                                                                          
theorem isWeightedHomogeneous_right_of_cox
    (p : MvPolynomial (BiconeIndex ι) K) (a b : ℕ)
    (hp : p.IsWeightedHomogeneous (coxWeight (ι := ι)) (a, b)) :
    p.IsWeightedHomogeneous (rightWeight (ι := ι)) b := by
  intro e he
  have h := congrArg Prod.snd (hp he)
  simpa only [snd_weight_cox] using h

omit [Fintype ι] [DecidableEq ι] in
                                                                               
theorem isHomogeneous_of_isWeightedHomogeneous_cox
    (p : MvPolynomial (BiconeIndex ι) K) (a b : ℕ)
    (hp : p.IsWeightedHomogeneous (coxWeight (ι := ι)) (a, b)) :
    p.IsHomogeneous (a + b) := by
  intro e he
  have hleft := isWeightedHomogeneous_left_of_cox p a b hp he
  have hright := isWeightedHomogeneous_right_of_cox p a b hp he
  rw [weight_one_eq_left_add_right, hleft, hright]

                                                                                
noncomputable def coarsenHomogeneousElem
    (q : SetLike.homogeneousSubmonoid
      (MvPolynomial.weightedHomogeneousSubmodule K (coxWeight (ι := ι)))) :
    SetLike.homogeneousSubmonoid
      (MvPolynomial.homogeneousSubmodule (BiconeIndex ι) K) := by
  let d : ℕ × ℕ := Classical.choose q.2
  have hqd : q.1.IsWeightedHomogeneous (coxWeight (ι := ι)) d :=
    Classical.choose_spec q.2
  exact ⟨q.1, ⟨d.1 + d.2,
    isHomogeneous_of_isWeightedHomogeneous_cox q.1 d.1 d.2 hqd⟩⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem coe_coarsenHomogeneousElem
    (q : SetLike.homogeneousSubmonoid
      (MvPolynomial.weightedHomogeneousSubmodule K (coxWeight (ι := ι)))) :
    (coarsenHomogeneousElem q : MvPolynomial (BiconeIndex ι) K) = q :=
  rfl

                                                                                            
structure CoxClosedSubvariety where
  ideal : Ideal (MvPolynomial (BiconeIndex ι) K)
  isBihomogeneous : ideal.IsHomogeneous
    (MvPolynomial.weightedHomogeneousSubmodule K (coxWeight (ι := ι)))
  ne_top : ideal ≠ ⊤

namespace CoxClosedSubvariety

open MatrixSubspace.HomogeneousVertexDimension

omit [Fintype ι] [DecidableEq ι] in
                                                                                  
theorem isHomogeneous (C : CoxClosedSubvariety (K := K) (ι := ι)) :
    C.ideal.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (BiconeIndex ι) K) := by
  have hbi := C.isBihomogeneous
  rw [Ideal.IsHomogeneous.iff_exists] at hbi ⊢
  obtain ⟨S, hS⟩ := hbi
  refine ⟨coarsenHomogeneousElem '' S, ?_⟩
  rw [hS]
  congr 1
  ext p
  simp only [Set.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨coarsenHomogeneousElem r, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩

                                                                                        
                                                                                            
theorem le_affineVertexIdeal (C : CoxClosedSubvariety (K := K) (ι := ι)) :
    C.ideal ≤ affineVertexIdeal (K := K) (ι := ι) := by
  rw [affineVertexIdeal_eq_vertexIdeal]
  exact homogeneous_le_vertexIdeal C.isHomogeneous C.ne_top

                                                           
def toAffineIdealAtVertex (C : CoxClosedSubvariety (K := K) (ι := ι)) :
    AffineIdealAtVertex (K := K) (ι := ι) where
  ideal := C.ideal
  le_vertex := C.le_affineVertexIdeal

@[simp]
theorem toAffineIdealAtVertex_ideal
    (C : CoxClosedSubvariety (K := K) (ι := ι)) :
    C.toAffineIdealAtVertex.ideal = C.ideal :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
                                                                                           
theorem eval_pairCoordinates_smul_of_isWeightedHomogeneous_cox
    (p : MvPolynomial (BiconeIndex ι) K) (a b : ℕ)
    (hp : p.IsWeightedHomogeneous (coxWeight (ι := ι)) (a, b))
    (s t : K) (x y : ι → K) :
    MvPolynomial.eval (pairCoordinates (s • x) (t • y)) p =
      s ^ a * t ^ b * MvPolynomial.eval (pairCoordinates x y) p := by
  have hleft := isWeightedHomogeneous_left_of_cox p a b hp
  have hright := isWeightedHomogeneous_right_of_cox p a b hp
  rw [← weightedScale_rightWeight_pairCoordinates,
    eval_weightedScale_of_isWeightedHomogeneous _ _ _ _ hright,
    ← weightedScale_leftWeight_pairCoordinates,
    eval_weightedScale_of_isWeightedHomogeneous _ _ _ _ hleft]
  ring

omit [Fintype ι] [DecidableEq ι] in
                                                                                            
theorem pairCoordinates_smul_mem_zeroLocus
    (C : CoxClosedSubvariety (K := K) (ι := ι))
    (x y : ι → K) (s t : K)
    (hxy : pairCoordinates x y ∈ MvPolynomial.zeroLocus K C.ideal) :
    pairCoordinates (s • x) (t • y) ∈ MvPolynomial.zeroLocus K C.ideal := by
  have hbi := C.isBihomogeneous
  rw [Ideal.IsHomogeneous.iff_exists] at hbi
  obtain ⟨S, hS⟩ := hbi
  rw [hS, MvPolynomial.zeroLocus_span] at hxy ⊢
  intro p hpS
  obtain ⟨q, hqS, rfl⟩ := hpS
  rcases q.2 with ⟨⟨a, b⟩, hqab⟩
  change MvPolynomial.eval (pairCoordinates (s • x) (t • y)) q.1 = 0
  rw [eval_pairCoordinates_smul_of_isWeightedHomogeneous_cox q.1 a b hqab]
  have hzero := hxy q.1 ⟨q, hqS, rfl⟩
  change MvPolynomial.eval (pairCoordinates x y) q.1 = 0 at hzero
  rw [hzero, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
                                                                                             
                                       
theorem pairCoordinates_smul_mem_zeroLocus_iff
    (C : CoxClosedSubvariety (K := K) (ι := ι))
    (x y : ι → K) (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    pairCoordinates (s • x) (t • y) ∈ MvPolynomial.zeroLocus K C.ideal ↔
      pairCoordinates x y ∈ MvPolynomial.zeroLocus K C.ideal := by
  constructor
  · intro h
    have h' := C.pairCoordinates_smul_mem_zeroLocus
      (s • x) (t • y) (s ⁻¹) (t ⁻¹) h
    simpa [smul_smul, hs, ht] using h'
  · exact C.pairCoordinates_smul_mem_zeroLocus x y s t

                                                                                         
                                                                                         
def carrier (C : CoxClosedSubvariety (K := K) (ι := ι)) :
    Set (Projectivization K (ι → K) × Projectivization K (ι → K)) :=
  {q | pairCoordinates q.1.rep q.2.rep ∈ MvPolynomial.zeroLocus K C.ideal}

omit [Fintype ι] [DecidableEq ι] in
                                                                                     
theorem mk_mk_mem_carrier_iff
    (C : CoxClosedSubvariety (K := K) (ι := ι))
    (x y : ι → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (Projectivization.mk K x hx, Projectivization.mk K y hy) ∈ C.carrier ↔
      pairCoordinates x y ∈ MvPolynomial.zeroLocus K C.ideal := by
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep (K := K) x hx
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep (K := K) y hy
  change pairCoordinates
      (Projectivization.mk K x hx).rep
      (Projectivization.mk K y hy).rep ∈ MvPolynomial.zeroLocus K C.ideal ↔
    pairCoordinates x y ∈ MvPolynomial.zeroLocus K C.ideal
  change (s : K) • x = (Projectivization.mk K x hx).rep at hs
  change (t : K) • y = (Projectivization.mk K y hy).rep at ht
  rw [← hs, ← ht]
  exact C.pairCoordinates_smul_mem_zeroLocus_iff x y (s : K) (t : K)
    s.ne_zero t.ne_zero

omit [Fintype ι] [DecidableEq ι] in
                                                                                            
                                        
theorem mem_carrier_iff_of_representatives
    (C : CoxClosedSubvariety (K := K) (ι := ι))
    (q r : Projectivization K (ι → K))
    (x y : ι → K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hqx : Projectivization.mk K x hx = q)
    (hry : Projectivization.mk K y hy = r) :
    (q, r) ∈ C.carrier ↔
      pairCoordinates x y ∈ MvPolynomial.zeroLocus K C.ideal := by
  subst q
  subst r
  exact C.mk_mk_mem_carrier_iff x y hx hy

                                                           
def Nonempty (C : CoxClosedSubvariety (K := K) (ι := ι)) : Prop :=
  C.carrier.Nonempty

                                                                                
                                                                                   
theorem exists_mem_diagonal_of_dimension_ge
    [IsAlgClosed K]
    (n : ℕ)
    (C : CoxClosedSubvariety (K := K) (ι := Fin (n + 1)))
    (hdim : ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸ C.ideal)) :
    ∃ q : Projectivization K (Fin (n + 1) → K), (q, q) ∈ C.carrier := by
  obtain ⟨x, hx, hxC⟩ :=
    MatrixSubspace.Geometry.exists_nonzero_mem_affine_diagonal_fin_of_dimension_ge
      n C.toAffineIdealAtVertex C.isHomogeneous hdim
  refine ⟨Projectivization.mk K x hx, ?_⟩
  exact (C.mk_mk_mem_carrier_iff x x hx hx).2 hxC

                                                                                           
theorem nonempty_of_dimension_ge
    [IsAlgClosed K]
    (n : ℕ)
    (C : CoxClosedSubvariety (K := K) (ι := Fin (n + 1)))
    (hdim : ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸ C.ideal)) :
    C.Nonempty := by
  obtain ⟨q, hq⟩ := C.exists_mem_diagonal_of_dimension_ge n hdim
  exact ⟨(q, q), hq⟩

                                                                              
noncomputable def irrelevantCox : CoxClosedSubvariety (K := K) (ι := ι) where
  ideal := MvPolynomial.idealOfVars (BiconeIndex ι) K
  isBihomogeneous := by
    apply Ideal.homogeneous_span
    intro p hp
    obtain ⟨s, rfl⟩ := hp
    exact ⟨coxWeight s,
      MvPolynomial.isWeightedHomogeneous_X K (coxWeight (ι := ι)) s⟩
  ne_top := MatrixSubspace.HomogeneousVertexDimension.vertexIdeal_isMaximal.ne_top

omit [Fintype ι] [DecidableEq ι] in
                                                                
theorem irrelevantCox_carrier_eq_empty :
    (irrelevantCox (K := K) (ι := ι)).carrier = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  have hx : q.1.rep = 0 := by
    funext i
    have hXi := hq (MvPolynomial.X (Sum.inl i))
      (Ideal.subset_span (Set.mem_range_self (Sum.inl i)))
    change MvPolynomial.eval (pairCoordinates q.1.rep q.2.rep)
      (MvPolynomial.X (Sum.inl i)) = 0 at hXi
    simpa [pairCoordinates] using hXi
  exact q.1.rep_nonzero hx

omit [Fintype ι] [DecidableEq ι] in
                                                                                           
theorem irrelevantCox_ringKrullDim_eq_zero :
    ringKrullDim
        (MvPolynomial (BiconeIndex ι) K ⧸
          (irrelevantCox (K := K) (ι := ι)).ideal) = 0 := by
  change ringKrullDim
    (MvPolynomial (BiconeIndex ι) K ⧸
      MatrixSubspace.HomogeneousVertexDimension.vertexIdeal) = 0
  rw [MatrixSubspace.HomogeneousVertexDimension.vertexIdeal_eq_ker_constantCoeff]
  calc
    ringKrullDim
        (MvPolynomial (BiconeIndex ι) K ⧸
          RingHom.ker
            (MvPolynomial.constantCoeff : MvPolynomial (BiconeIndex ι) K →+* K)) =
      ringKrullDim K :=
        ringKrullDim_eq_of_ringEquiv
          (RingHom.quotientKerEquivOfSurjective
            (f := (MvPolynomial.constantCoeff :
              MvPolynomial (BiconeIndex ι) K →+* K))
            (fun a => ⟨MvPolynomial.C a, by simp⟩))
    _ = 0 := ringKrullDim_eq_zero_of_field K

omit [Fintype ι] [DecidableEq ι] in
                                                                                           
theorem irrelevantCox_not_dimension_ge (n : ℕ) :
    ¬ (((n + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (MvPolynomial (BiconeIndex ι) K ⧸
          (irrelevantCox (K := K) (ι := ι)).ideal)) := by
  rw [irrelevantCox_ringKrullDim_eq_zero]
  exact not_le_of_gt (by exact_mod_cast (by omega : 0 < n + 2))

                                                                                      
                                                                                     
theorem exists_mem_diagonal_of_dimension_ge_zero
    [IsAlgClosed K]
    (C : CoxClosedSubvariety (K := K) (ι := Fin 1))
    (hdim : ((2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (BiconeIndex (Fin 1)) K ⧸ C.ideal)) :
    ∃ q : Projectivization K (Fin 1 → K), (q, q) ∈ C.carrier := by
  simpa using C.exists_mem_diagonal_of_dimension_ge 0 hdim

section MatrixFamily

variable {σ : Type*}

omit [DecidableEq ι] in
                                                                 
theorem bilinearPolynomial_isWeightedHomogeneous_cox (A : Matrix ι ι K) :
    (bilinearPolynomial A).IsWeightedHomogeneous (coxWeight (ι := ι)) (1, 1) := by
  classical
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro i hi
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro j hj
  simpa [coxWeight] using
    ((MvPolynomial.isWeightedHomogeneous_C
      (coxWeight (ι := ι)) (A i j)).mul
      (MvPolynomial.isWeightedHomogeneous_X K
        (coxWeight (ι := ι)) (Sum.inl i))).mul
      (MvPolynomial.isWeightedHomogeneous_X K
        (coxWeight (ι := ι)) (Sum.inr j))

omit [DecidableEq ι] in
                                                                                      
theorem affineIncidenceIdeal_isBihomogeneous (A : σ → Matrix ι ι K) :
    (affineIncidenceIdeal A).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (coxWeight (ι := ι))) := by
  rw [affineIncidenceIdeal]
  apply Ideal.homogeneous_span
  rintro _ ⟨a, rfl⟩
  exact ⟨(1, 1), bilinearPolynomial_isWeightedHomogeneous_cox (A a)⟩

                                                                     
theorem affineIncidenceIdeal_le_affineVertexIdeal_matrixFamily
    (A : σ → Matrix ι ι K) :
    affineIncidenceIdeal A ≤ affineVertexIdeal (K := K) (ι := ι) := by
  rw [affineIncidenceIdeal, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  change bilinearPolynomial (A a) ∈
    MvPolynomial.vanishingIdeal K
      ({affineVertex (K := K) (ι := ι)} : Set (BiconeIndex ι → K))
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  change MvPolynomial.eval (affineVertex (K := K) (ι := ι))
    (bilinearPolynomial (A a)) = 0
  rw [eval_bilinearPolynomial]
  simp [leftCoordinates, rightCoordinates, affineVertex, dotProduct, Matrix.mulVec]

                                                                                         
              
noncomputable def ofMatrixFamily (A : σ → Matrix ι ι K) :
    CoxClosedSubvariety (K := K) (ι := ι) where
  ideal := affineIncidenceIdeal A
  isBihomogeneous := affineIncidenceIdeal_isBihomogeneous A
  ne_top := ne_top_of_le_ne_top
    (affineVertexIdeal_isMaximal (K := K) (ι := ι)).ne_top
    (affineIncidenceIdeal_le_affineVertexIdeal_matrixFamily A)

@[simp]
theorem ofMatrixFamily_ideal (A : σ → Matrix ι ι K) :
    (ofMatrixFamily A).ideal = affineIncidenceIdeal A :=
  rfl

                                                                                          
                                                                      
theorem mem_ofMatrixFamily_carrier_iff
    (A : σ → Matrix ι ι K)
    (q r : Projectivization K (ι → K)) :
    (q, r) ∈ (ofMatrixFamily A).carrier ↔
      ∀ a : σ, dotProduct q.rep (Matrix.mulVec (A a) r.rep) = 0 := by
  change pairCoordinates q.rep r.rep ∈
    MvPolynomial.zeroLocus K (affineIncidenceIdeal A) ↔ _
  simpa using mem_zeroLocus_affineIncidenceIdeal_iff A (pairCoordinates q.rep r.rep)

                                                                             
theorem mk_mk_mem_ofMatrixFamily_carrier_iff
    (A : σ → Matrix ι ι K)
    (x y : ι → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (Projectivization.mk K x hx, Projectivization.mk K y hy) ∈
        (ofMatrixFamily A).carrier ↔
      ∀ a : σ, dotProduct x (Matrix.mulVec (A a) y) = 0 := by
  rw [(ofMatrixFamily A).mk_mk_mem_carrier_iff]
  simpa using mem_zeroLocus_affineIncidenceIdeal_iff A (pairCoordinates x y)

                                                                                              
                                                           
theorem exists_projective_common_quadratic_zero_of_dimension_ge
    [IsAlgClosed K]
    (n : ℕ)
    (A : σ → Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hdim : ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸
          affineIncidenceIdeal A)) :
    ∃ q : Projectivization K (Fin (n + 1) → K),
      ∀ a : σ, dotProduct q.rep (Matrix.mulVec (A a) q.rep) = 0 := by
  obtain ⟨q, hq⟩ :=
    (ofMatrixFamily A).exists_mem_diagonal_of_dimension_ge n hdim
  exact ⟨q, (mem_ofMatrixFamily_carrier_iff A q q).mp hq⟩

end MatrixFamily

end CoxClosedSubvariety

end MatrixSubspace.Geometry.ProjectiveDiagonalIntersection

namespace MatrixSubspace.Geometry

open scoped LinearAlgebra.Projectivization

universe u

                                                                                               
                                                                                     
                                                                                             
                                                                   
theorem exists_mem_diagonal_of_dimension_ge
    {K : Type u} [Field K] [IsAlgClosed K]
    (n : ℕ)
    (C : ProjectiveDiagonalIntersection.CoxClosedSubvariety
      (K := K) (ι := Fin (n + 1)))
    (hdim : ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸ C.ideal)) :
    ∃ q : Projectivization K (Fin (n + 1) → K), (q, q) ∈ C.carrier := by
  exact C.exists_mem_diagonal_of_dimension_ge n hdim

end MatrixSubspace.Geometry
