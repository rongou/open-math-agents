import OMAReductions.R_Green14_W_3_17_R1_H1_R1
import Mathlib.Tactic
/-! Extend the fixed suffix using pairs with steps three, five and six. -/
-- Source: reductions/Green14.W_3_17.R1.H1.R1.lean

namespace OMA.R_Green14_W_3_17_R1_H1_R1_H3_R1

private lemma ap_false (r : Fin 278 → Bool)
    (hred : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true)
    (a b c d : ℕ) (hd : 0 < d) (hb : b = a + d) (hc : c = a + 2 * d) (hc' : c < 278)
    (h1 : r (Fin.ofNat 278 b) = true) (h2 : r (Fin.ofNat 278 c) = true) :
    r (Fin.ofNat 278 a) = false := by
  subst b c
  cases h0 : r (Fin.ofNat 278 a)
  · rfl
  · exfalso
    apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd hc'
    intro t
    fin_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2

private lemma wit (r : Fin 278 → Bool) (d : ℕ) (hd0 : 0 < d) (hd : d < 140)
    (ha : r (Fin.ofNat 278 (278 - 2 * d)) = true)
    (hb : r (Fin.ofNat 278 (278 - d)) = true) :
    ∃ d' : Fin 140, 0 < d'.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d'.val)) = true := by
  refine ⟨⟨d, hd⟩, hd0, fun t => ?_⟩
  fin_cases t
  · simpa using ha
  · simpa using hb

def H1 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = true →
    r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 275) = true →
    r (Fin.ofNat 278 272) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = true →
    r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 275) = false →
    r (Fin.ofNat 278 273) = true →
    r (Fin.ofNat 278 268) = false →
    r (Fin.ofNat 278 270) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = true →
    r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 275) = false →
    r (Fin.ofNat 278 273) = false →
    r (Fin.ofNat 278 272) = true →
    r (Fin.ofNat 278 266) = false →
    r (Fin.ofNat 278 268) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = true →
    r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 275) = false →
    r (Fin.ofNat 278 273) = false →
    r (Fin.ofNat 278 272) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 r hr hb _ _ b1 b2 b4
  cases b3 : r (Fin.ofNat 278 275)
  · cases b5 : r (Fin.ofNat 278 273)
    · cases b6 : r (Fin.ofNat 278 272)
      · exact h4 r hr hb b1 b2 b4 b3 b5 b6
      · cases b12 : r (Fin.ofNat 278 266)
        · exact h3 r hr hb b1 b2 b4 b3 b5 b6 b12
            (ap_false r hr 268 272 276 4 (by decide) rfl rfl (by decide) b6 b2)
        · exact wit r 6 (by decide) (by decide) b12 b6
    · cases b10 : r (Fin.ofNat 278 268)
      · exact h2 r hr hb b1 b2 b4 b3 b5 b10
          (ap_false r hr 270 273 276 3 (by decide) rfl rfl (by decide) b5 b2)
      · exact wit r 5 (by decide) (by decide) b10 b5
  · cases b6 : r (Fin.ofNat 278 272)
    · exact h1 r hr hb b1 b2 b4 b3 b6
    · exact wit r 3 (by decide) (by decide) b6 b3

end OMA.R_Green14_W_3_17_R1_H1_R1_H3_R1
