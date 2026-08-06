import MatrixSubspace.Geometry.HomogeneousParameterGlobalization

set_option autoImplicit false

   
                                                                       

                                                                                                 
                                                                                                 
                      
  

namespace MatrixSubspace.Geometry.SelectedMatrixFamily

open MatrixSubspace.HomogeneousVertexDimension
open MatrixSubspace.ParameterSelection.QuadraticParameterReduction
open MatrixSubspace.Geometry.HomogeneousParameterGlobalization

universe u v

variable {K : Type u} {ι : Type v} [Field K]
variable [Fintype ι] [DecidableEq ι]

                                                       
noncomputable def familyOfCardList
    (As : List (Matrix ι ι K)) (hAs : As.length = Fintype.card ι) :
    ι → Matrix ι ι K := fun i =>
  As.get (Fin.cast hAs.symm (Fintype.equivFin ι i))

                                                                                                
theorem range_familyOfCardList_eq
    (As : List (Matrix ι ι K)) (hAs : As.length = Fintype.card ι) :
    Set.range (familyOfCardList As hAs) = {A | A ∈ As} := by
  classical
  ext A
  constructor
  · rintro ⟨i, rfl⟩
    exact As.get_mem _
  · intro hA
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hA
    let i : ι := (Fintype.equivFin ι).symm (Fin.cast hAs k)
    refine ⟨i, ?_⟩
    rw [familyOfCardList]
    change As.get (Fin.cast hAs.symm (Fintype.equivFin ι i)) = A
    simpa [i] using hk

                                                                                         
          
theorem familyOfCardList_property
    (As : List (Matrix ι ι K)) (hAs : As.length = Fintype.card ι)
    (P : Matrix ι ι K → Prop) (hP : ∀ A ∈ As, P A) :
    ∀ i : ι, P (familyOfCardList As hAs i) := by
  intro i
  apply hP
  rw [familyOfCardList]
  exact As.get_mem _

                                                                                                
theorem ofList_quadrics_eq_span_range_family
    (As : List (Matrix ι ι K)) (hAs : As.length = Fintype.card ι) :
    Ideal.ofList (As.map matrixQuadraticPolynomial) =
      Ideal.span (Set.range fun i : ι =>
        matrixQuadraticPolynomial (familyOfCardList As hAs i)) := by
  apply congrArg Ideal.span
  ext p
  simp only [Set.mem_setOf_eq, List.mem_map, Set.mem_range]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hArange : A ∈ Set.range (familyOfCardList As hAs) := by
      rw [range_familyOfCardList_eq As hAs]
      exact hA
    obtain ⟨i, rfl⟩ := hArange
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨familyOfCardList As hAs i,
      by
        rw [familyOfCardList]
        exact As.get_mem _,
      rfl⟩

                                                                                                  
theorem radical_span_range_family_quadrics_eq_vertexIdeal
    (As : List (Matrix ι ι K)) (hAs : As.length = Fintype.card ι)
    (hrad : (Ideal.ofList (As.map matrixQuadraticPolynomial)).radical =
      vertexIdeal (ι := ι) (K := K)) :
    (Ideal.span (Set.range fun i : ι =>
      matrixQuadraticPolynomial (familyOfCardList As hAs i))).radical =
        vertexIdeal (ι := ι) (K := K) := by
  rw [← ofList_quadrics_eq_span_range_family As hAs]
  exact hrad

                                                                                           
                             
theorem common_zero_familyOfCardList_eq_zero
    (As : List (Matrix ι ι K)) (hAs : As.length = Fintype.card ι)
    (hrad : (Ideal.ofList (As.map matrixQuadraticPolynomial)).radical =
      vertexIdeal (ι := ι) (K := K))
    (x : ι → K)
    (hx : ∀ i : ι,
      dotProduct x (Matrix.mulVec (familyOfCardList As hAs i) x) = 0) :
    x = 0 := by
  let I : Ideal (MvPolynomial ι K) :=
    Ideal.span (Set.range fun i : ι =>
      matrixQuadraticPolynomial (familyOfCardList As hAs i))
  have hIrad : I.radical = vertexIdeal (ι := ι) (K := K) :=
    radical_span_range_family_quadrics_eq_vertexIdeal As hAs hrad
  have hxI : x ∈ MvPolynomial.zeroLocus K I := by
    change x ∈ MvPolynomial.zeroLocus K
      (Ideal.span (Set.range fun i : ι =>
        matrixQuadraticPolynomial (familyOfCardList As hAs i)))
    rw [MvPolynomial.zeroLocus_span]
    intro p hp
    obtain ⟨i, rfl⟩ := hp
    change MvPolynomial.eval x
      (matrixQuadraticPolynomial (familyOfCardList As hAs i)) = 0
    simpa [eval_matrixQuadraticPolynomial] using hx i
  funext i
  have hXi : MvPolynomial.X i ∈ I.radical := by
    rw [hIrad]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hvan := MvPolynomial.radical_le_vanishingIdeal_zeroLocus
    (K := K) I hXi
  have := hvan x hxI
  simpa using this

                                                                                             
                                                                                             
theorem exists_selected_matrix_family_of_basepoint_free
    [IsAlgClosed K]
    (N : Submodule K (Matrix ι ι K))
    (hbase : ∀ x : ι → K,
      (∀ A : Matrix ι ι K, A ∈ N → dotProduct x (Matrix.mulVec A x) = 0) → x = 0) :
    ∃ A : ι → Matrix ι ι K,
      (∀ i : ι, A i ∈ N) ∧
      (Ideal.span (Set.range fun i : ι =>
        matrixQuadraticPolynomial (A i))).radical =
          vertexIdeal (ι := ι) (K := K) ∧
      ∀ x : ι → K,
        (∀ i : ι, dotProduct x (Matrix.mulVec (A i) x) = 0) → x = 0 := by
  obtain ⟨As, hAsLength, hAsN, hlocal⟩ :=
    exists_matrix_parameter_list_of_basepoint_free N hbase
  have hglobal : (Ideal.ofList (As.map matrixQuadraticPolynomial)).radical =
      vertexIdeal (ι := ι) (K := K) :=
    radical_matrixQuadraticPolynomial_list_eq_vertexIdeal As hlocal
  let A := familyOfCardList As hAsLength
  refine ⟨A, ?_, ?_, ?_⟩
  · exact familyOfCardList_property As hAsLength (fun B => B ∈ N) hAsN
  · exact radical_span_range_family_quadrics_eq_vertexIdeal As hAsLength hglobal
  · intro x hx
    exact common_zero_familyOfCardList_eq_zero As hAsLength hglobal x hx

end MatrixSubspace.Geometry.SelectedMatrixFamily
