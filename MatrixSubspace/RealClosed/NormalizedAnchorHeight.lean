import MatrixSubspace.RealClosed.NormalizedAnchorChart
import Mathlib.RingTheory.KrullDimension.Polynomial

set_option autoImplicit false

namespace MatrixSubspace

universe u v

theorem mvPolynomial_evalKernel_isMaximal
    {F : Type u} [Field F] {α : Type v} (b : α → F) :
    (RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) b)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨MvPolynomial.C c, by simp⟩

theorem optionEquivLeft_rename_some
    {F : Type u} [Field F] {α : Type v} (p : MvPolynomial α F) :
    MvPolynomial.optionEquivLeft F α
        (MvPolynomial.rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvPolynomial_evalKernel_option_height
    {F : Type u} [Field F] {α : Type v} [Fintype α]
    (b : Option α → F)
    (ih : (RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F)
      (fun i : α => b (some i)))).height = Fintype.card α) :
    (RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) b)).height =
      Fintype.card (Option α) := by
  let q : Ideal (MvPolynomial (Option α) F) :=
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) b)
  let p : Ideal (MvPolynomial α F) :=
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) (fun i => b (some i)))
  let e := MvPolynomial.optionEquivLeft F α
  let Q : Ideal (Polynomial (MvPolynomial α F)) := Ideal.map e q
  have hqmax : q.IsMaximal := mvPolynomial_evalKernel_isMaximal b
  letI : q.IsMaximal := hqmax
  have hpmax : p.IsMaximal :=
    mvPolynomial_evalKernel_isMaximal (fun i : α => b (some i))
  letI : p.IsMaximal := hpmax
  have hQmax : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
  letI : Q.IsMaximal := hQmax
  have hover : p = Q.under (MvPolynomial α F) := by
    ext r
    change r ∈ p ↔ Polynomial.C r ∈ Q
    change MvPolynomial.eval (fun i : α => b (some i)) r = 0 ↔ _
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hr
      refine ⟨MvPolynomial.rename some r, ?_, optionEquivLeft_rename_some r⟩
      change MvPolynomial.eval b (MvPolynomial.rename some r) = 0
      simpa [MvPolynomial.eval_rename, Function.comp_def] using hr
    · rintro ⟨x, hx, hxeq⟩
      have hx0 : MvPolynomial.eval b x = 0 := hx
      have hev := MvPolynomial.optionEquivLeft_elim_eval F α
        (fun i : α => b (some i)) (b none) x
      have hb : (fun z : Option α => z.elim (b none)
          (fun i : α => b (some i))) = b := by
        funext z
        cases z <;> rfl
      have hpoly : e x = Polynomial.C r := hxeq
      rw [hb, hpoly, Polynomial.map_C, Polynomial.eval_C] at hev
      exact hev.symm.trans hx0
  letI : Q.LiesOver p := (Ideal.liesOver_iff Q p).mpr hover
  calc
    q.height = Q.height := (e.toRingEquiv.height_map q).symm
    _ = p.height + 1 := Polynomial.height_eq_height_add_one p Q
    _ = Fintype.card α + 1 := by rw [ih]
    _ = Fintype.card (Option α) := by simp

theorem mvPolynomial_evalKernel_height
    {F : Type u} [Field F] {α : Type v} [Finite α] (b : α → F) :
    (RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) b)).height =
      Nat.card α := by
  induction α using Finite.induction_empty_option with
  | of_equiv e ih =>
      let qα : Ideal (MvPolynomial _ F) :=
        RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) (b ∘ e))
      let qβ : Ideal (MvPolynomial _ F) :=
        RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id F) b)
      let re := MvPolynomial.renameEquiv F e
      have hmap : Ideal.map re qα = qβ := by
        ext p
        rw [Ideal.mem_map_of_equiv]
        constructor
        · rintro ⟨x, hx, rfl⟩
          change MvPolynomial.eval b (MvPolynomial.rename e x) = 0
          change MvPolynomial.eval (b ∘ e) x = 0 at hx
          simpa [MvPolynomial.eval_rename] using hx
        · intro hp
          refine ⟨MvPolynomial.rename e.symm p, ?_, ?_⟩
          · change MvPolynomial.eval (b ∘ e)
                (MvPolynomial.rename e.symm p) = 0
            change MvPolynomial.eval b p = 0 at hp
            simpa [MvPolynomial.eval_rename, Function.comp_def] using hp
          · simp [re]
      calc
        qβ.height = (Ideal.map re qα).height := by rw [hmap]
        _ = qα.height := re.toRingEquiv.height_map qα
        _ = Nat.card _ := ih (b ∘ e)
        _ = Nat.card _ := by exact_mod_cast Nat.card_congr e
  | h_empty =>
      rw [mvPolynomial_evalKernel_eq_span_X_sub_C]
      simp
  | h_option ih =>
      letI := Fintype.ofFinite α
      simpa [Nat.card_eq_fintype_card] using
        (mvPolynomial_evalKernel_option_height b
          (by simpa [Nat.card_eq_fintype_card] using
            ih (fun i => b (some i))))

end MatrixSubspace

