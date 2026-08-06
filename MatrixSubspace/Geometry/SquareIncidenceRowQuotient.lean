import MatrixSubspace.Geometry.SquareIncidenceDimension
import MatrixSubspace.Geometry.CodimensionExchange
import MatrixSubspace.Geometry.RowQuotientSingularLowerBound

set_option autoImplicit false

   
                                                            

                                                                                           
                                                                                            
                                                                                            
                                                                                          
                                                                                               
                                      
  

namespace MatrixSubspace.Geometry.SquareIncidenceRowQuotient

open MatrixSubspace.Geometry.SquareIncidenceDimension
open MatrixSubspace.Geometry.PivotChart
open MatrixSubspace.Geometry.RectangularIncidenceExchange
open MatrixSubspace.Geometry.RowQuotientSingularLowerBound

noncomputable section

universe u w

variable {K : Type u} {κ : Type w}

                                                                                         
                                                                                           
def incidenceSumAlgEquiv [CommSemiring K] (m : ℕ) :
    AmbientRing K (Fin m) κ ≃ₐ[K]
      MvPolynomial (Fin m) (ParameterRing K κ) :=
  AlgEquiv.ofRingEquiv (f := MvPolynomial.sumRingEquiv K (Fin m) κ) (by
    intro c
    simp)

variable [Field K] [Fintype κ]

                                                                                           
                                                         
theorem incidenceSumAlgEquiv_rightEquation {m : ℕ}
    (T : Fin m → Fin m → κ → K) (i : Fin m) :
    incidenceSumAlgEquiv (K := K) (κ := κ) m (rightEquation T i) =
      rowLinearForm (parameterMatrix T) i := by
  classical
  simp [incidenceSumAlgEquiv, rightEquation, parameterLinearForm,
    parameterMatrix, rowLinearForm]

                                                                                             
                    
theorem map_rightIdeal_incidenceSumAlgEquiv_eq_rowIdeal {m : ℕ}
    (T : Fin m → Fin m → κ → K) :
    (rightIdeal T).map (incidenceSumAlgEquiv (K := K) (κ := κ) m).toRingHom =
      rowIdeal (parameterMatrix T) := by
  rw [rightIdeal, rowIdeal, Ideal.map_span]
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (incidenceSumAlgEquiv_rightEquation T i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨rightEquation T i, ⟨i, rfl⟩,
      incidenceSumAlgEquiv_rightEquation T i⟩

                                                                                          
                                                                
def rightRingEquivRowQuotient {m : ℕ} (T : Fin m → Fin m → κ → K) :
    RightRing T ≃ₐ[K] RowQuotient (parameterMatrix T) :=
  Ideal.quotientEquivAlg
    (rightIdeal T)
    (rowIdeal (parameterMatrix T))
    (incidenceSumAlgEquiv (K := K) (κ := κ) m)
    (map_rightIdeal_incidenceSumAlgEquiv_eq_rowIdeal T).symm

@[simp]
theorem rightRingEquivRowQuotient_mk {m : ℕ}
    (T : Fin m → Fin m → κ → K) (p : AmbientRing K (Fin m) κ) :
    rightRingEquivRowQuotient T (Ideal.Quotient.mk (rightIdeal T) p) =
      Ideal.Quotient.mk (rowIdeal (parameterMatrix T))
        (incidenceSumAlgEquiv (K := K) (κ := κ) m p) := by
  rfl

                                                           
theorem right_ringKrullDim_eq_rowQuotient {m : ℕ}
    (T : Fin m → Fin m → κ → K) :
    ringKrullDim (RightRing T) =
      ringKrullDim (RowQuotient (parameterMatrix T)) :=
  ringKrullDim_eq_of_ringEquiv (rightRingEquivRowQuotient T).toRingEquiv

                                                                                             
                                  
theorem parameterMatrix_transposeTensor {m : ℕ}
    (T : Fin m → Fin m → κ → K) :
    parameterMatrix (transposeTensor T) = (parameterMatrix T).transpose :=
  parameterMatrix_transpose T

                                                                                        
                                                                   
theorem right_ringKrullDim_eq_transposeTensor {m : ℕ}
    (T : Fin m → Fin m → κ → K) :
    ringKrullDim (RightRing T) =
      ringKrullDim (RightRing (transposeTensor T)) := by
  calc
    ringKrullDim (RightRing T) =
        ringKrullDim (RowQuotient (parameterMatrix T)) :=
      right_ringKrullDim_eq_rowQuotient T
    _ = ringKrullDim (RowQuotient (parameterMatrix T).transpose) :=
      by
        have h := MatrixSubspace.Geometry.codim_incidence_swap
          (K := K) (parameterMatrix T)
        have h' := (ENat.WithBot.add_natCast_cancel (c := m)).mp h
        have hform (M : Matrix (Fin m) (Fin m) (ParameterRing K κ)) :
            rowLinearFormRect M = rowLinearForm M := by
          funext i
          rfl
        have hideal (M : Matrix (Fin m) (Fin m) (ParameterRing K κ)) :
            rowIdealRect M = rowIdeal M := by
          unfold rowIdealRect rowIdeal
          rw [hform]
        change ringKrullDim
            (MvPolynomial (Fin m) (ParameterRing K κ) ⧸
              rowIdealRect (parameterMatrix T)) =
          ringKrullDim
            (MvPolynomial (Fin m) (ParameterRing K κ) ⧸
              rowIdealRect (parameterMatrix T).transpose) at h'
        rw [hideal, hideal] at h'
        exact h'
    _ = ringKrullDim (RowQuotient (parameterMatrix (transposeTensor T))) := by
      rw [parameterMatrix_transposeTensor]
    _ = ringKrullDim (RightRing (transposeTensor T)) :=
      (right_ringKrullDim_eq_rowQuotient (transposeTensor T)).symm

                                                                                                
                    
theorem card_succ_le_right_ringKrullDim_of_parameterMatrix_det_eq_zero {m : ℕ}
    (T : Fin m → Fin m → Fin m → K)
    (hdet : (parameterMatrix T).det = 0) :
    (m + 1 : WithBot ENat) ≤ ringKrullDim (RightRing T) := by
  have hlower := ringKrullDim_add_one_le_rowQuotient_of_det_eq_zero
    (K := K) (parameterMatrix T) hdet
  calc
    (m + 1 : WithBot ENat) =
        ringKrullDim (ParameterRing K (Fin m)) + 1 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim (RowQuotient (parameterMatrix T)) := hlower
    _ = ringKrullDim (RightRing T) :=
      (right_ringKrullDim_eq_rowQuotient T).symm

end

end MatrixSubspace.Geometry.SquareIncidenceRowQuotient
