import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

set_option autoImplicit false

namespace DVRLocalLiftPlaceUniqueness

theorem local_base_specializations_equal
    (A F : Type*) [CommRing A] [IsLocalRing A]
    [Field F] [Algebra F A]
    (f g : A →+* F)
    (hf : ∀ c : F, f (algebraMap F A c) = c)
    (hg : ∀ c : F, g (algebraMap F A c) = c) :
    f = g := by
  have hfsurj : Function.Surjective f := fun c ↦
    ⟨algebraMap F A c, hf c⟩
  have hgsurj : Function.Surjective g := fun c ↦
    ⟨algebraMap F A c, hg c⟩
  have hkerf : RingHom.ker f = IsLocalRing.maximalIdeal A :=
    IsLocalRing.ker_eq_maximalIdeal f hfsurj
  have hkerg : RingHom.ker g = IsLocalRing.maximalIdeal A :=
    IsLocalRing.ker_eq_maximalIdeal g hgsurj
  apply RingHom.ext
  intro x
  have hx : x - algebraMap F A (f x) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, hf, sub_self]
  have hxg : x - algebraMap F A (f x) ∈ RingHom.ker g := by
    rw [hkerg, ← hkerf]
    exact hx
  rw [RingHom.mem_ker, map_sub, hg, sub_eq_zero] at hxg
  exact hxg.symm

theorem local_lift_bijective
    (A L : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (V : ValuationSubring L)
    (f : A →+* V) [IsLocalHom f]
    (hcomp : (algebraMap V L).comp f = algebraMap A L) :
    Function.Bijective f := by
  have hbij : Function.Bijective
      ((algebraMap V L).rangeRestrict.comp f) :=
    bijective_rangeRestrict_comp_of_valuationRing f
      (algebraMap V L) hcomp
  constructor
  · intro a b hab
    apply hbij.1
    exact congrArg (algebraMap V L).rangeRestrict hab
  · intro v
    let y : (algebraMap V L).range :=
      ⟨algebraMap V L v, ⟨v, rfl⟩⟩
    obtain ⟨a, ha⟩ := hbij.2 y
    refine ⟨a, ?_⟩
    have ha' := congrArg
      (fun z : (algebraMap V L).range ↦ z.1) ha
    have hL : algebraMap V L (f a) = algebraMap V L v := by
      simpa [y] using ha'
    apply Subtype.ext
    exact hL

theorem specialization_comp_eq_of_dvr_local_lifts
    (A S L F : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing S] [Field L]
    [Algebra A L] [IsFractionRing A L] [Algebra S L]
    [Field F]
    (V W : ValuationSubring L)
    (f : A →+* V) [IsLocalHom f]
    (g : A →+* W) [IsLocalHom g]
    (i : S →+* V) (j : S →+* W)
    (specializeV : V →+* F) (specializeW : W →+* F)
    (hf : (algebraMap V L).comp f = algebraMap A L)
    (hg : (algebraMap W L).comp g = algebraMap A L)
    (hi : (algebraMap V L).comp i = algebraMap S L)
    (hj : (algebraMap W L).comp j = algebraMap S L)
    (hspecialize : specializeV.comp f = specializeW.comp g) :
    specializeV.comp i = specializeW.comp j := by
  apply RingHom.ext
  intro s
  obtain ⟨a, ha⟩ := (local_lift_bijective A L V f hf).2 (i s)
  obtain ⟨b, hb⟩ := (local_lift_bijective A L W g hg).2 (j s)
  have hab : a = b := by
    apply IsFractionRing.injective A L
    calc
      algebraMap A L a = algebraMap V L (f a) :=
        (DFunLike.congr_fun hf a).symm
      _ = algebraMap V L (i s) := congrArg (algebraMap V L) ha
      _ = algebraMap S L s := DFunLike.congr_fun hi s
      _ = algebraMap W L (j s) := (DFunLike.congr_fun hj s).symm
      _ = algebraMap W L (g b) := congrArg (algebraMap W L) hb.symm
      _ = algebraMap A L b := DFunLike.congr_fun hg b
  calc
    specializeV (i s) = specializeV (f a) := congrArg specializeV ha.symm
    _ = specializeW (g a) := DFunLike.congr_fun hspecialize a
    _ = specializeW (g b) := by rw [hab]
    _ = specializeW (j s) := congrArg specializeW hb

theorem specialization_comp_eq_of_dvr_local_lifts_over_base
    (A S L F : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing S] [Field L]
    [Algebra A L] [IsFractionRing A L] [Algebra S L]
    [Field F] [Algebra F A]
    (V W : ValuationSubring L)
    (f : A →+* V) [IsLocalHom f]
    (g : A →+* W) [IsLocalHom g]
    (i : S →+* V) (j : S →+* W)
    (specializeV : V →+* F) (specializeW : W →+* F)
    (hf : (algebraMap V L).comp f = algebraMap A L)
    (hg : (algebraMap W L).comp g = algebraMap A L)
    (hi : (algebraMap V L).comp i = algebraMap S L)
    (hj : (algebraMap W L).comp j = algebraMap S L)
    (hbaseV : ∀ c : F,
      specializeV (f (algebraMap F A c)) = c)
    (hbaseW : ∀ c : F,
      specializeW (g (algebraMap F A c)) = c) :
    specializeV.comp i = specializeW.comp j := by
  apply specialization_comp_eq_of_dvr_local_lifts
    A S L F V W f g i j specializeV specializeW hf hg hi hj
  exact local_base_specializations_equal A F
    (specializeV.comp f) (specializeW.comp g) hbaseV hbaseW

end DVRLocalLiftPlaceUniqueness

