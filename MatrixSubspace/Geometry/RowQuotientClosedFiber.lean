import MatrixSubspace.Geometry.PivotChart
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

   
                                                         

                                                                                       
                                                                                        
                                                                                            
                                                                                             
                                              
  

namespace MatrixSubspace.Geometry.RowQuotientClosedFiber

open MatrixSubspace.Geometry.PivotChart

universe u

variable {R : Type u} [CommRing R]

                                                                                 
noncomputable def entryIdeal {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Ideal (MvPolynomial (Fin m) R) :=
  Ideal.span (Set.range fun p : Fin m × Fin m => MvPolynomial.C (M p.1 p.2))

theorem C_entry_mem_entryIdeal {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    MvPolynomial.C (M i j) ∈ entryIdeal M := by
  exact Ideal.subset_span ⟨(i, j), rfl⟩

                                                                         
theorem rowLinearForm_mem_entryIdeal {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (i : Fin m) :
    rowLinearForm M i ∈ entryIdeal M := by
  classical
  rw [rowLinearForm]
  exact Submodule.sum_mem _ fun j _ =>
    Ideal.mul_mem_right _ _ (C_entry_mem_entryIdeal M i j)

                                                                              
theorem rowIdeal_le_entryIdeal {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    rowIdeal M ≤ entryIdeal M := by
  rw [rowIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact rowLinearForm_mem_entryIdeal M i

                                                                        
theorem entryIdeal_transpose {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    entryIdeal M.transpose = entryIdeal M := by
  unfold entryIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨(j, i), by simp⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨(j, i), by simp⟩

                                                                 
noncomputable def entryClass {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (p : Fin m × Fin m) : RowQuotient M :=
  Ideal.Quotient.mk (rowIdeal M) (MvPolynomial.C (M p.1 p.2))

                                                                                    
theorem span_range_entryClass {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Ideal.span (Set.range (entryClass M)) =
      (entryIdeal M).map (Ideal.Quotient.mk (rowIdeal M)) := by
  rw [entryIdeal, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨MvPolynomial.C (M a.1 a.2), ⟨a, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

                                                                                          
noncomputable def closedFiberEquiv {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    (RowQuotient M ⧸ Ideal.span (Set.range (entryClass M))) ≃+*
      (MvPolynomial (Fin m) R ⧸ entryIdeal M) :=
  (Ideal.quotEquivOfEq (span_range_entryClass M)).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (rowIdeal_le_entryIdeal M))

                                                                               
noncomputable def transposeEntryClass {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (p : Fin m × Fin m) : RowQuotient M.transpose :=
  entryClass M.transpose (p.2, p.1)

                                                                                                
theorem span_range_transposeEntryClass {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Ideal.span (Set.range (transposeEntryClass M)) =
      Ideal.span (Set.range (entryClass M.transpose)) := by
  congr 1
  ext p
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨(j, i), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨(j, i), rfl⟩

                                                                                               
noncomputable def closedFiberTransposeEquiv {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    (RowQuotient M ⧸ Ideal.span (Set.range (entryClass M))) ≃+*
      (RowQuotient M.transpose ⧸ Ideal.span (Set.range (transposeEntryClass M))) :=
  (closedFiberEquiv M).trans <|
    (Ideal.quotEquivOfEq (entryIdeal_transpose M).symm).trans <|
      (closedFiberEquiv M.transpose).symm.trans <|
        Ideal.quotEquivOfEq (span_range_transposeEntryClass M).symm

end MatrixSubspace.Geometry.RowQuotientClosedFiber
