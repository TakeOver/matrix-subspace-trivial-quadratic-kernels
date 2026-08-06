import Mathlib.RingTheory.GradedAlgebra.AlgHom
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

set_option autoImplicit false

open scoped BigOperators

namespace MatrixSubspace

universe u v w

theorem isHomogeneous_aeval_of_isWeightedHomogeneous
    {R : Type u} [CommRing R] {α : Type v} {β : Type w}
    (weight : α → ℕ) (g : α → MvPolynomial β R)
    (hg : ∀ i, (g i).IsHomogeneous (weight i))
    {p : MvPolynomial α R} {n : ℕ}
    (hp : p.IsWeightedHomogeneous weight n) :
    (MvPolynomial.aeval g p).IsHomogeneous n := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
      rw [map_zero]
      exact MvPolynomial.isHomogeneous_zero β R n
  | add p q hp hq ihp ihq =>
      rw [map_add]
      exact ihp.add ihq
  | monomial d r hd =>
      rw [MvPolynomial.aeval_monomial, Finsupp.prod]
      rw [← zero_add n]
      apply (MvPolynomial.isHomogeneous_C β r).mul
      convert MvPolynomial.IsHomogeneous.prod d.support
        (fun i => g i ^ d i) (fun i => weight i * d i) ?_
      · have hd' := hd
        rw [Finsupp.weight_apply, Finsupp.sum] at hd'
        simpa only [smul_eq_mul, mul_comm] using hd'.symm
      · intro i hi
        exact (hg i).pow (d i)

attribute [local instance] MvPolynomial.weightedGradedAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def weightedAevalGradedAlgHom
    {R : Type u} [CommRing R] {α : Type v} {β : Type w}
    (weight : α → ℕ) (g : α → MvPolynomial β R)
    (hg : ∀ i, (g i).IsHomogeneous (weight i)) :
    MvPolynomial.weightedHomogeneousSubmodule R weight →ₐᵍ[R]
      MvPolynomial.homogeneousSubmodule β R := by
  letI : GradedAlgebra
      (MvPolynomial.weightedHomogeneousSubmodule R weight) :=
    MvPolynomial.weightedGradedAlgebra R weight
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule β R) :=
    MvPolynomial.gradedAlgebra
  exact
    { toAlgHom := MvPolynomial.aeval g
      map_mem := fun {n p} hp =>
        isHomogeneous_aeval_of_isWeightedHomogeneous weight g hg hp }

noncomputable def weightedAevalKernelHomogeneousIdeal
    {R : Type u} [CommRing R] {α : Type v} {β : Type w}
    (weight : α → ℕ) (g : α → MvPolynomial β R)
    (hg : ∀ i, (g i).IsHomogeneous (weight i)) :
    letI : GradedAlgebra
        (MvPolynomial.weightedHomogeneousSubmodule R weight) :=
      MvPolynomial.weightedGradedAlgebra R weight
    HomogeneousIdeal
      (MvPolynomial.weightedHomogeneousSubmodule R weight) := by
  letI : GradedAlgebra
      (MvPolynomial.weightedHomogeneousSubmodule R weight) :=
    MvPolynomial.weightedGradedAlgebra R weight
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule β R) :=
    MvPolynomial.gradedAlgebra
  exact (⊥ : HomogeneousIdeal
    (MvPolynomial.homogeneousSubmodule β R)).comap
      (weightedAevalGradedAlgHom weight g hg).toGradedRingHom

theorem weightedAevalKernelHomogeneousIdeal_toIdeal
    {R : Type u} [CommRing R] {α : Type v} {β : Type w}
    (weight : α → ℕ) (g : α → MvPolynomial β R)
    (hg : ∀ i, (g i).IsHomogeneous (weight i)) :
    letI : GradedAlgebra
        (MvPolynomial.weightedHomogeneousSubmodule R weight) :=
      MvPolynomial.weightedGradedAlgebra R weight
    (weightedAevalKernelHomogeneousIdeal weight g hg).toIdeal =
      RingHom.ker (MvPolynomial.aeval g) := by
  letI : GradedAlgebra
      (MvPolynomial.weightedHomogeneousSubmodule R weight) :=
    MvPolynomial.weightedGradedAlgebra R weight
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule β R) :=
    MvPolynomial.gradedAlgebra
  ext p
  change MvPolynomial.aeval g p = 0 ↔ MvPolynomial.aeval g p = 0
  rfl

noncomputable def segreGraphCoordinate
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (y : ι → MvPolynomial σ F) (v : σ × ι) :
    MvPolynomial σ (Polynomial F) :=
  MvPolynomial.X v.1 *
    MvPolynomial.map (algebraMap F (Polynomial F)) (y v.2)

theorem segreGraphCoordinate_isHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) (v : σ × ι) :
    (segreGraphCoordinate y v).IsHomogeneous (d + 1) := by
  have hX : (MvPolynomial.X v.1 : MvPolynomial σ (Polynomial F)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X (Polynomial F) v.1
  have hy' : (MvPolynomial.map (algebraMap F (Polynomial F)) (y v.2)).IsHomogeneous d :=
    (hy v.2).map (algebraMap F (Polynomial F))
  simpa [segreGraphCoordinate, Nat.add_comm] using hX.mul hy'

noncomputable def segreGraphGradedAlgHom
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) :
    MvPolynomial.weightedHomogeneousSubmodule (Polynomial F)
        (fun _ : σ × ι => d + 1) →ₐᵍ[Polynomial F]
      MvPolynomial.homogeneousSubmodule σ (Polynomial F) :=
  weightedAevalGradedAlgHom (fun _ : σ × ι => d + 1)
    (segreGraphCoordinate y)
    (segreGraphCoordinate_isHomogeneous d y hy)

noncomputable def segreGraphKernel
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) :
    HomogeneousIdeal
      (MvPolynomial.weightedHomogeneousSubmodule (Polynomial F)
        (fun _ : σ × ι => d + 1)) :=
  weightedAevalKernelHomogeneousIdeal (fun _ : σ × ι => d + 1)
    (segreGraphCoordinate y)
    (segreGraphCoordinate_isHomogeneous d y hy)

theorem segreGraphKernel_toIdeal
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) :
    (segreGraphKernel d y hy).toIdeal =
      RingHom.ker (MvPolynomial.aeval (segreGraphCoordinate y)) :=
  weightedAevalKernelHomogeneousIdeal_toIdeal
    (fun _ : σ × ι => d + 1) (segreGraphCoordinate y)
      (segreGraphCoordinate_isHomogeneous d y hy)

instance segreGraphKernel_isPrime
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d) :
    (segreGraphKernel d y hy).toIdeal.IsPrime := by
  rw [segreGraphKernel_toIdeal]
  change (Ideal.comap (MvPolynomial.aeval (segreGraphCoordinate y)) ⊥).IsPrime
  exact Ideal.comap_isPrime _ _

noncomputable def segreAnchorQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (a : σ → F) (i : σ) : MvPolynomial (σ × ι) (Polynomial F) :=
  MvPolynomial.C (Polynomial.C (a i)) *
      (∑ b : σ, ∑ j : ι,
        MvPolynomial.X (b, j) * MvPolynomial.X (b, j)) -
    ∑ b : σ, ∑ j : ι,
      MvPolynomial.C (Polynomial.C (a b)) *
        (MvPolynomial.X (b, j) * MvPolynomial.X (i, j))

noncomputable def segreTargetQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (i : σ) :
    MvPolynomial (σ × ι) (Polynomial F) :=
  ∑ b : σ, ∑ row : ι, ∑ col : ι,
    MvPolynomial.C (Polynomial.C (B i row col)) *
      (MvPolynomial.X (b, row) * MvPolynomial.X (b, col))

noncomputable def segreGraphHomotopyQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (B : σ → Matrix ι ι F) (a : σ → F) (i : σ) :
    MvPolynomial (σ × ι) (Polynomial F) :=
  MvPolynomial.C Polynomial.X * segreAnchorQuadratic a i +
    MvPolynomial.C (1 - Polynomial.X) * segreTargetQuadratic B i

theorem segreVariable_isWeightedHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (e : ℕ) (v : σ × ι) :
    (MvPolynomial.X v : MvPolynomial (σ × ι) (Polynomial F)).IsWeightedHomogeneous
      (fun _ : σ × ι => e) e :=
  MvPolynomial.isWeightedHomogeneous_X (Polynomial F)
    (fun _ : σ × ι => e) v

theorem segreAnchorQuadratic_isWeightedHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (e : ℕ) (a : σ → F) (i : σ) :
    (segreAnchorQuadratic a i).IsWeightedHomogeneous
      (fun _ : σ × ι => e) (e + e) := by
  let weight : σ × ι → ℕ := fun _ => e
  have hnorm : (∑ b : σ, ∑ j : ι,
      MvPolynomial.X (R := Polynomial F) (b, j) *
        MvPolynomial.X (b, j)).IsWeightedHomogeneous weight (e + e) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro b _
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    exact (segreVariable_isWeightedHomogeneous e (b, j)).mul
      (segreVariable_isWeightedHomogeneous e (b, j))
  have hcross : (∑ b : σ, ∑ j : ι,
      MvPolynomial.C (Polynomial.C (a b)) *
        (MvPolynomial.X (b, j) * MvPolynomial.X (i, j))).IsWeightedHomogeneous
      weight (e + e) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro b _
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    exact ((segreVariable_isWeightedHomogeneous e (b, j)).mul
      (segreVariable_isWeightedHomogeneous e (i, j))).C_mul _
  change (MvPolynomial.C (Polynomial.C (a i)) * _ - _).IsWeightedHomogeneous
    weight (e + e)
  exact (MvPolynomial.weightedHomogeneousSubmodule (Polynomial F)
    weight (e + e)).sub_mem (hnorm.C_mul _) hcross

theorem segreTargetQuadratic_isWeightedHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (e : ℕ) (B : σ → Matrix ι ι F) (i : σ) :
    (segreTargetQuadratic B i).IsWeightedHomogeneous
      (fun _ : σ × ι => e) (e + e) := by
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro b _
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro row _
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro col _
  exact ((segreVariable_isWeightedHomogeneous e (b, row)).mul
    (segreVariable_isWeightedHomogeneous e (b, col))).C_mul _

theorem segreGraphHomotopyQuadratic_isWeightedHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (e : ℕ) (B : σ → Matrix ι ι F) (a : σ → F) (i : σ) :
    (segreGraphHomotopyQuadratic B a i).IsWeightedHomogeneous
      (fun _ : σ × ι => e) (e + e) := by
  exact (segreAnchorQuadratic_isWeightedHomogeneous e a i).C_mul _ |>.add
    ((segreTargetQuadratic_isWeightedHomogeneous e B i).C_mul _)

noncomputable def segreGraphHomotopyIdeal
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d)
    (B : σ → Matrix ι ι F) (a : σ → F) :
    HomogeneousIdeal
      (MvPolynomial.weightedHomogeneousSubmodule (Polynomial F)
        (fun _ : σ × ι => d + 1)) :=
  segreGraphKernel d y hy ⊔
    ⟨Ideal.span (Set.range (segreGraphHomotopyQuadratic B a)),
      Ideal.homogeneous_span _ _ fun p hp => by
        obtain ⟨i, rfl⟩ := hp
        exact ⟨(d + 1) + (d + 1),
          segreGraphHomotopyQuadratic_isWeightedHomogeneous (d + 1) B a i⟩⟩

noncomputable def segreMinorQuadratic
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (b c : σ) (j k : ι) : MvPolynomial (σ × ι) (Polynomial F) :=
  MvPolynomial.X (b, j) * MvPolynomial.X (c, k) -
    MvPolynomial.X (b, k) * MvPolynomial.X (c, j)

theorem segreMinorQuadratic_isWeightedHomogeneous
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (e : ℕ) (b c : σ) (j k : ι) :
    (segreMinorQuadratic (F := F) b c j k).IsWeightedHomogeneous
      (fun _ : σ × ι => e) (e + e) := by
  exact (MvPolynomial.weightedHomogeneousSubmodule (Polynomial F)
    (fun _ : σ × ι => e) (e + e)).sub_mem
      ((segreVariable_isWeightedHomogeneous e (b, j)).mul
        (segreVariable_isWeightedHomogeneous e (c, k)))
      ((segreVariable_isWeightedHomogeneous e (b, k)).mul
        (segreVariable_isWeightedHomogeneous e (c, j)))

theorem segreMinorQuadratic_aeval_coordinate
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (y : ι → MvPolynomial σ F) (b c : σ) (j k : ι) :
    MvPolynomial.aeval (segreGraphCoordinate y)
      (segreMinorQuadratic (F := F) b c j k) = 0 := by
  simp only [segreMinorQuadratic, map_sub, map_mul,
    MvPolynomial.aeval_X, segreGraphCoordinate]
  ring

theorem segreMinorQuadratic_mem_graphKernel
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d)
    (b c : σ) (j k : ι) :
    segreMinorQuadratic (F := F) b c j k ∈
      (segreGraphKernel d y hy).toIdeal := by
  rw [segreGraphKernel_toIdeal]
  exact RingHom.mem_ker.mpr
    (segreMinorQuadratic_aeval_coordinate y b c j k)

theorem segreMinorQuadratic_mem_homotopyIdeal
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d)
    (B : σ → Matrix ι ι F) (a : σ → F)
    (b c : σ) (j k : ι) :
    segreMinorQuadratic (F := F) b c j k ∈
      (segreGraphHomotopyIdeal d y hy B a).toIdeal := by
  have h := segreMinorQuadratic_mem_graphKernel d y hy b c j k
  change segreMinorQuadratic (F := F) b c j k ∈
    (segreGraphKernel d y hy).toIdeal ⊔
      Ideal.span (Set.range (segreGraphHomotopyQuadratic B a))
  exact Ideal.mem_sup_left h

theorem segreGraphHomotopyQuadratic_mem_homotopyIdeal
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    (d : ℕ) (y : ι → MvPolynomial σ F)
    (hy : ∀ j, (y j).IsHomogeneous d)
    (B : σ → Matrix ι ι F) (a : σ → F) (i : σ) :
    segreGraphHomotopyQuadratic B a i ∈
      (segreGraphHomotopyIdeal d y hy B a).toIdeal := by
  change segreGraphHomotopyQuadratic B a i ∈
    (segreGraphKernel d y hy).toIdeal ⊔
      Ideal.span (Set.range (segreGraphHomotopyQuadratic B a))
  exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))

theorem map_segreTargetQuadratic_eq_zero_of_homotopy
    {F : Type u} [Field F] {σ : Type v} {ι : Type w}
    [Fintype σ] [Fintype ι]
    {S : Type*} [CommRing S]
    (φ : MvPolynomial (σ × ι) (Polynomial F) →+* S)
    (B : σ → Matrix ι ι F) (a : σ → F) (i : σ)
    (hparameter : φ (MvPolynomial.C Polynomial.X) = 0)
    (hhomotopy : φ (segreGraphHomotopyQuadratic B a i) = 0) :
    φ (segreTargetQuadratic B i) = 0 := by
  rw [segreGraphHomotopyQuadratic, map_add, map_mul, map_mul,
    hparameter, zero_mul] at hhomotopy
  have hone : φ (MvPolynomial.C (1 - Polynomial.X)) = 1 := by
    calc
      φ (MvPolynomial.C (1 - Polynomial.X)) =
          φ (1 - MvPolynomial.C Polynomial.X) := by rw [map_sub, map_one]
      _ = 1 := by rw [map_sub, map_one, hparameter, sub_zero]
  rw [hone, one_mul] at hhomotopy
  simpa using hhomotopy

end MatrixSubspace

