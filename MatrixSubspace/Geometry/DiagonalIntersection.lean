import MatrixSubspace.Geometry.AffineIdealHomogeneousVertexBridge

set_option autoImplicit false

   
                                           

                                                                                            
                                                                                                
                                                                                               
                                                                                    

                                                                                           
                                                                                    
  

namespace MatrixSubspace.Geometry

universe u v

variable {K : Type u} [Field K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

attribute [local instance] MvPolynomial.gradedAlgebra

                                                                                               
                                                                                                

                                                                                           
                                                                               
  
theorem exists_nonzero_mem_affine_diagonal_of_dimension_ge
    [IsAlgClosed K]
    (D : AffineIdealAtVertex (K := K) (ι := ι))
    (hD : D.ideal.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (BiconeIndex ι) K))
    (hdim : ((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (BiconeIndex ι) K ⧸ D.ideal)) :
    ∃ x : ι → K, x ≠ 0 ∧
      pairCoordinates x x ∈ MvPolynomial.zeroLocus K D.ideal := by
  have hlocal : ((Fintype.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (AffineIdealVertexLocalRing D) := by
    rw [affineIdealVertexLocal_ringKrullDim_eq_global D hD]
    exact hdim
  have hstrict : (Fintype.card ι : WithBot ℕ∞) <
      ringKrullDim (AffineIdealVertexLocalRing D) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (Fintype.card ι)) hlocal
  obtain ⟨z, hz, hne⟩ := exists_nonvertex_mem_zeroLocus_of_radical_ne
    (D.ideal ⊔ affineDiagonalIdeal (K := K) (ι := ι))
    (sup_le D.le_vertex affineDiagonalIdeal_le_affineVertexIdeal)
    (radical_affineIdeal_sup_diagonal_ne_affineVertexIdeal
      D (AffineIdealVertexLocalRing D) hstrict)
  have hzD : z ∈ MvPolynomial.zeroLocus K D.ideal :=
    MvPolynomial.zeroLocus_anti_mono le_sup_left hz
  have hzDiag : z ∈ MvPolynomial.zeroLocus K
      (affineDiagonalIdeal (K := K) (ι := ι)) :=
    MvPolynomial.zeroLocus_anti_mono le_sup_right hz
  have hdiag : leftCoordinates z = rightCoordinates z :=
    (mem_zeroLocus_affineDiagonalIdeal_iff z).mp hzDiag
  have hz_eq : z = pairCoordinates (leftCoordinates z) (leftCoordinates z) := by
    calc
      z = pairCoordinates (leftCoordinates z) (rightCoordinates z) :=
        (pairCoordinates_left_right z).symm
      _ = pairCoordinates (leftCoordinates z) (leftCoordinates z) := by rw [hdiag]
  refine ⟨leftCoordinates z, ?_, ?_⟩
  · intro hx
    apply hne
    rw [hz_eq]
    funext s
    cases s <;> simp [pairCoordinates, affineVertex, hx]
  · rw [← hz_eq]
    exact hzD

                                                                                              
                                                                                                
             
  
theorem exists_nonzero_mem_affine_diagonal_fin_of_dimension_ge
    [IsAlgClosed K]
    (n : ℕ)
    (D : AffineIdealAtVertex (K := K) (ι := Fin (n + 1)))
    (hD : D.ideal.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (BiconeIndex (Fin (n + 1))) K))
    (hdim : ((n + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim
        (MvPolynomial (BiconeIndex (Fin (n + 1))) K ⧸ D.ideal)) :
    ∃ x : Fin (n + 1) → K, x ≠ 0 ∧
      pairCoordinates x x ∈ MvPolynomial.zeroLocus K D.ideal := by
  apply exists_nonzero_mem_affine_diagonal_of_dimension_ge D hD
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdim

end MatrixSubspace.Geometry
