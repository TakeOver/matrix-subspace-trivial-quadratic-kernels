import MatrixSubspace.PolynomialMatrix
import Mathlib.RingTheory.Nullstellensatz

set_option autoImplicit false

   
                                                  

                                                                                                 
                                                                                                  
                                                                                                
  

open scoped BigOperators

namespace MatrixSubspace.Geometry

universe u v w

variable {K : Type u} [Field K]
variable {σ : Type v}
variable {ι : Type w} [Fintype ι] [DecidableEq ι]

                                            
abbrev BiconeIndex (ι : Type w) := Sum ι ι

                                                                            
def leftCoordinates (z : BiconeIndex ι → K) : ι → K := fun i => z (Sum.inl i)
def rightCoordinates (z : BiconeIndex ι → K) : ι → K := fun i => z (Sum.inr i)

                                                                                
def pairCoordinates (x y : ι → K) : BiconeIndex ι → K := Sum.elim x y

@[simp]
theorem leftCoordinates_pairCoordinates (x y : ι → K) :
    leftCoordinates (pairCoordinates x y) = x := rfl

@[simp]
theorem rightCoordinates_pairCoordinates (x y : ι → K) :
    rightCoordinates (pairCoordinates x y) = y := rfl

theorem pairCoordinates_left_right (z : BiconeIndex ι → K) :
    pairCoordinates (leftCoordinates z) (rightCoordinates z) = z := by
  funext i
  cases i <;> rfl

                                                                                          
         
noncomputable def bilinearPolynomial (A : Matrix ι ι K) :
    MvPolynomial (BiconeIndex ι) K :=
  ∑ i : ι, ∑ j : ι,
    MvPolynomial.C (A i j) * MvPolynomial.X (Sum.inl i) *
      MvPolynomial.X (Sum.inr j)

theorem eval_bilinearPolynomial (A : Matrix ι ι K)
    (z : BiconeIndex ι → K) :
    MvPolynomial.eval z (bilinearPolynomial A) =
      dotProduct (leftCoordinates z) (Matrix.mulVec A (rightCoordinates z)) := by
  classical
  simp only [bilinearPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, dotProduct, Matrix.mulVec, leftCoordinates, rightCoordinates]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

                                                                                     
noncomputable def diagonalPolynomial (i : ι) : MvPolynomial (BiconeIndex ι) K :=
  MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i)

@[simp]
theorem eval_diagonalPolynomial (z : BiconeIndex ι → K) (i : ι) :
    MvPolynomial.eval z (diagonalPolynomial (K := K) i) =
      rightCoordinates z i - leftCoordinates z i := by
  simp [diagonalPolynomial, leftCoordinates, rightCoordinates]

                                                                             
noncomputable def affineIncidenceIdeal (A : σ → Matrix ι ι K) :
    Ideal (MvPolynomial (BiconeIndex ι) K) :=
  Ideal.span (Set.range fun a : σ => bilinearPolynomial (A a))

                                                               
noncomputable def affineDiagonalIdeal :
    Ideal (MvPolynomial (BiconeIndex ι) K) :=
  Ideal.span (Set.range (diagonalPolynomial (K := K) ( ι := ι)))

theorem mem_zeroLocus_affineIncidenceIdeal_iff (A : σ → Matrix ι ι K)
    (z : BiconeIndex ι → K) :
    z ∈ MvPolynomial.zeroLocus K (affineIncidenceIdeal A) ↔
      ∀ a : σ,
        dotProduct (leftCoordinates z) (Matrix.mulVec (A a) (rightCoordinates z)) = 0 := by
  rw [affineIncidenceIdeal, MvPolynomial.zeroLocus_span]
  constructor
  · intro h a
    have := h (bilinearPolynomial (A a)) (Set.mem_range_self a)
    change MvPolynomial.eval z (bilinearPolynomial (A a)) = 0 at this
    simpa [eval_bilinearPolynomial] using this
  · intro h p hp
    obtain ⟨a, rfl⟩ := hp
    change MvPolynomial.eval z (bilinearPolynomial (A a)) = 0
    simpa [eval_bilinearPolynomial] using h a

theorem mem_zeroLocus_affineDiagonalIdeal_iff (z : BiconeIndex ι → K) :
    z ∈ MvPolynomial.zeroLocus K (affineDiagonalIdeal (K := K) (ι := ι)) ↔
      leftCoordinates z = rightCoordinates z := by
  rw [affineDiagonalIdeal, MvPolynomial.zeroLocus_span]
  constructor
  · intro h
    funext i
    have hi := h (diagonalPolynomial (K := K) i) (Set.mem_range_self i)
    change MvPolynomial.eval z (diagonalPolynomial (K := K) i) = 0 at hi
    rw [eval_diagonalPolynomial] at hi
    exact sub_eq_zero.mp hi |>.symm
  · intro h p hp
    obtain ⟨i, rfl⟩ := hp
    change MvPolynomial.eval z (diagonalPolynomial (K := K) i) = 0
    rw [eval_diagonalPolynomial, h, sub_self]

                                                                                                
                                   
theorem mem_both_affineIncidence_diagonal_iff (A : σ → Matrix ι ι K)
    (z : BiconeIndex ι → K) :
    z ∈ MvPolynomial.zeroLocus K (affineIncidenceIdeal A) ∩
        MvPolynomial.zeroLocus K (affineDiagonalIdeal (K := K) (ι := ι)) ↔
      leftCoordinates z = rightCoordinates z ∧
        ∀ a : σ,
          dotProduct (leftCoordinates z) (Matrix.mulVec (A a) (leftCoordinates z)) = 0 := by
  rw [Set.mem_inter_iff, mem_zeroLocus_affineIncidenceIdeal_iff,
    mem_zeroLocus_affineDiagonalIdeal_iff]
  constructor
  · rintro ⟨hA, hdiag⟩
    refine ⟨hdiag, ?_⟩
    simpa [hdiag] using hA
  · rintro ⟨hdiag, hA⟩
    refine ⟨?_, hdiag⟩
    simpa [← hdiag] using hA

end MatrixSubspace.Geometry
