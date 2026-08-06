import MatrixSubspace.Geometry.RankStratifiedIncidenceExchange

set_option autoImplicit false

   
                                                

                                                                                              
                                                                                                 
                                                                                      
  

namespace MatrixSubspace.Geometry

open RectangularIncidenceExchange

universe u v

                                                                                         
                                                                                           
                                                                                               
                                                              
theorem codim_incidence_swap
    {K : Type v} {B : Type u}
    [Field K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) B) :
    ringKrullDim (RectRowQuotient M) + p =
      ringKrullDim (RectRowQuotient M.transpose) + q :=
  MatrixSubspace.Geometry.RankStratifiedIncidenceExchange.ringKrullDim_rectRowQuotient_add_eq_transpose_rankStratified
    (K := K) M

end MatrixSubspace.Geometry
