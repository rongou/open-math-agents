import OMAStatements.S_mo_424346
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_424346.Pf
open OMA.S_mo_424346
universe w

theorem pred_ext {C : Obj.{w}} {P Q : Pred C} (ha : P.a = Q.a) (hb : P.b = Q.b) : P = Q := by
  cases P; cases Q; cases ha; cases hb; rfl

theorem hom_ext {C D : Obj.{w}} {g h : Hom C D} (ha : g.a = h.a) (hb : g.b = h.b) : g = h := by
  cases g; cases h; cases ha; cases hb; rfl

theorem le_iff {C : Obj.{w}} (P Q : Pred C) :
    P ≤ Q ↔ (∀ c, P.a c → Q.a c) ∧ (∀ c, P.b c → Q.b c) := Iff.rfl

theorem full : type_of% @OMA.S_mo_424346.main.{w} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    simp only [le_iff, falsity, truth, conj, disj, impl]
    refine ⟨⟨fun _ h => h.elim, fun _ h => h.elim⟩, ⟨fun _ _ => trivial, fun _ _ => trivial⟩,
      ?_, ?_, ?_⟩
    · constructor
      · intro h; exact ⟨⟨fun c hc => (h.1 c hc).1, fun c hc => (h.2 c hc).1⟩,
          ⟨fun c hc => (h.1 c hc).2, fun c hc => (h.2 c hc).2⟩⟩
      · intro h; exact ⟨fun c hc => ⟨h.1.1 c hc, h.2.1 c hc⟩, fun c hc => ⟨h.1.2 c hc, h.2.2 c hc⟩⟩
    · constructor
      · intro h; exact ⟨⟨fun c hc => h.1 c (Or.inl hc), fun c hc => h.2 c (Or.inl hc)⟩,
          ⟨fun c hc => h.1 c (Or.inr hc), fun c hc => h.2 c (Or.inr hc)⟩⟩
      · intro h; exact ⟨fun c hc => hc.elim (h.1.1 c) (h.2.1 c),
          fun c hc => hc.elim (h.1.2 c) (h.2.2 c)⟩
    · constructor
      · intro h
        exact ⟨fun c hR => ⟨fun hP => h.1 c ⟨hR, hP⟩,
            fun hP => h.2 _ ⟨R.closed c hR, hP⟩⟩, fun c hR hP => h.2 c ⟨hR, hP⟩⟩
      · intro h
        exact ⟨fun c hc => (h.1 c hc.1).1 hc.2, fun c hc => h.2 c hc.1 hc.2⟩
  · intro C X P Q
    simp only [le_iff, ex, univ, pull, proj]
    constructor
    · constructor
      · intro h
        exact ⟨fun c hc => h.1 c.1 ⟨c.2, hc⟩, fun c hc => h.2 c.1 ⟨c.2, hc⟩⟩
      · intro h
        exact ⟨fun c ⟨x, hx⟩ => h.1 (c, x) hx, fun c ⟨x, hx⟩ => h.2 (c, x) hx⟩
    · constructor
      · intro h
        exact ⟨fun c hc => ⟨fun x => h.1 (c, x) hc, fun y => h.2 (C.r c, y) (Q.closed c hc)⟩,
          fun c hc y => h.2 (c, y) hc⟩
      · intro h
        exact ⟨fun c hc => (h.1 c.1 hc).1 c.2, fun c hc => h.2 c.1 hc c.2⟩
  · intro C D X g P
    constructor
    · exact pred_ext rfl rfl
    · apply pred_ext
      · funext c
        simp only [pull, univ, times]
        rw [g.comm c]
      · rfl
  · intro X P
    simp only [le_iff, diagonal]
    constructor
    · intro h
      exact ⟨fun x => h.1 (x, x) rfl, fun x => h.2 (x, x) rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨x, y⟩ := z
        change x = y at hz
        subst hz; exact h1 x
      · obtain ⟨x, y⟩ := z
        change x = y at hz
        subst hz; exact h2 x
  · intro C X P
    refine ⟨⟨fun c => ⟨fun x => P.a (c, x), fun y => P.b (C.r c, y),
        fun x h => P.closed (c, x) h⟩, fun c y => P.b (c, y), fun _ => rfl⟩, ?_, ?_⟩
    · exact pred_ext rfl rfl
    · intro g hg
      have ha : ∀ c x, (g.a c).a x = P.a (c, x) := fun c x => by
        rw [← hg]; rfl
      have hb : ∀ c y, g.b c y = P.b (c, y) := fun c y => by
        rw [← hg]; rfl
      apply hom_ext
      · funext c
        apply pred_ext
        · funext x; exact ha c x
        · funext y
          have := g.comm c
          change (g.a c).b = g.b (C.r c) at this
          rw [this, hb]
      · funext c y; exact hb c y
  · intro X T
    constructor
    · refine ⟨⟨fun g => g.b, fun f => ⟨fun x => f (X.r x), f, fun _ => rfl⟩, ?_, ?_⟩, fun _ => rfl⟩
      · intro g
        apply hom_ext
        · funext x; exact (g.comm x).symm
        · rfl
      · intro f; rfl
    · refine ⟨⟨fun g => g.a, fun f => ⟨f, fun t => X.r (f t), fun _ => rfl⟩, ?_, ?_⟩, fun _ => rfl⟩
      · intro g
        apply hom_ext
        · rfl
        · funext t; exact (g.comm t)
      · intro f; rfl

end OMA.S_mo_424346.Pf

theorem OMA.solution : type_of% @OMA.S_mo_424346.main := OMA.S_mo_424346.Pf.full
