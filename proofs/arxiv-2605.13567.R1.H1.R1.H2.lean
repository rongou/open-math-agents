import OMAReductions.R_arxiv_2605_13567_R1_H1_R1

/-!
# A symmetric relation with no parity-reversing closed walk is 2-colourable

Colour each vertex by the parity of a walk from a fixed representative of its connected
component (chosen with `Quotient.out`). Two adjacent vertices get different colours, since
otherwise some vertex would be reachable from itself with both parities.
-/

namespace OMA.W28Bipartite

open Relation

theorem rtg_rev {α : Type} (T : α → α → Prop) (hT : ∀ a b, T a b → T b a) :
    ∀ a b, ReflTransGen T a b → ReflTransGen T b a := by
  intro a b h
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hT _ _ hbc) ih

theorem two_colour (V : Type) (R : V → V → Prop) (hR : ∀ x y, R x y → R y x)
    (hodd : ∀ e, ¬ ReflTransGen
      (fun x y : V × Bool => R x.1 y.1 ∧ x.2 ≠ y.2) (e, false) (e, true)) :
    ∃ c : V → Bool, ∀ x y, R x y → c x ≠ c y := by
  classical
  let S : V × Bool → V × Bool → Prop := fun x y => R x.1 y.1 ∧ x.2 ≠ y.2
  have hSrev : ∀ a b, ReflTransGen S a b → ReflTransGen S b a :=
    rtg_rev S (fun x y h => ⟨hR _ _ h.1, h.2.symm⟩)
  let st : Setoid V :=
    { r := ReflTransGen R
      iseqv := ⟨fun _ => ReflTransGen.refl, fun h => rtg_rev R hR _ _ h,
        fun h1 h2 => h1.trans h2⟩ }
  let r : V → V := fun x => (Quotient.mk st x).out
  have hr : ∀ x, ReflTransGen R (r x) x := fun x => Quotient.mk_out (s := st) x
  have hreq : ∀ x y, R x y → r x = r y := by
    intro x y h
    have : Quotient.mk st x = Quotient.mk st y := Quotient.sound (ReflTransGen.single h)
    simp only [r, this]
  have lift : ∀ z x, ReflTransGen R z x → ∃ b, ReflTransGen S (z, false) (x, b) := by
    intro z x h
    induction h with
    | refl => exact ⟨false, ReflTransGen.refl⟩
    | tail _ hyx ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨!b, hb.tail ⟨hyx, by cases b <;> simp⟩⟩
  refine ⟨fun x => decide (ReflTransGen S (r x, false) (x, true)), ?_⟩
  intro x y hxy
  have hz := hreq x y hxy
  have step : ∀ b, S (x, b) (y, !b) := fun b => ⟨hxy, by cases b <;> simp⟩
  by_cases hx : ReflTransGen S (r x, false) (x, true)
  · by_cases hy : ReflTransGen S (r y, false) (y, true)
    · -- both true: y is reachable from the representative with both parities
      exfalso
      have h1 : ReflTransGen S (r y, false) (y, false) := by
        rw [← hz]; exact hx.tail (step true)
      exact hodd y ((hSrev _ _ h1).trans hy)
    · simp [hx, hy]
  · by_cases hy : ReflTransGen S (r y, false) (y, true)
    · simp [hx, hy]
    · -- both false: x is reached with parity false, so y is reached with parity true
      exfalso
      obtain ⟨b, hb⟩ := lift (r x) x (hr x)
      cases b with
      | true => exact hx hb
      | false =>
        apply hy
        rw [← hz]
        exact hb.tail (step false)

end OMA.W28Bipartite

theorem OMA.solution : OMA.R_arxiv_2605_13567_R1_H1_R1.H2 := by
  intro V _ R hR hodd
  exact OMA.W28Bipartite.two_colour V R hR hodd
