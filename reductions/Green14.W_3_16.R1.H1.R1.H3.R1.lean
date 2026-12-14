import OMAReductions.R_Green14_W_3_16_R1_H1_R1
import Mathlib.Tactic
/-! Extend the fixed suffix using pairs with steps three, five and six. -/
-- Source: reductions/Green14.W_3_16.R1.H1.R1.lean

namespace OMA.R_Green14_W_3_16_R1_H1_R1_H3_R1

private lemma ap_false (r : Fin 237 → Bool)
    (hred : ∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true)
    (a b c d : ℕ) (hd : 0 < d) (hb : b = a + d) (hc : c = a + 2 * d) (hc' : c < 237)
    (h1 : r (Fin.ofNat 237 b) = true) (h2 : r (Fin.ofNat 237 c) = true) :
    r (Fin.ofNat 237 a) = false := by
  subst b c
  cases h0 : r (Fin.ofNat 237 a)
  · rfl
  · exfalso
    apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd hc'
    intro t
    fin_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2

private lemma wit (r : Fin 237 → Bool) (d : ℕ) (hd0 : 0 < d) (hd : d < 119)
    (ha : r (Fin.ofNat 237 (237 - 2 * d)) = true)
    (hb : r (Fin.ofNat 237 (237 - d)) = true) :
    ∃ d' : Fin 119, 0 < d'.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d'.val)) = true := by
  refine ⟨⟨d, hd⟩, hd0, fun t => ?_⟩
  fin_cases t
  · simpa using ha
  · simpa using hb

def H1 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = true →
    r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 234) = true →
    r (Fin.ofNat 237 231) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = true →
    r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 234) = false →
    r (Fin.ofNat 237 232) = true →
    r (Fin.ofNat 237 227) = false →
    r (Fin.ofNat 237 229) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = true →
    r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 234) = false →
    r (Fin.ofNat 237 232) = false →
    r (Fin.ofNat 237 231) = true →
    r (Fin.ofNat 237 225) = false →
    r (Fin.ofNat 237 227) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = true →
    r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 234) = false →
    r (Fin.ofNat 237 232) = false →
    r (Fin.ofNat 237 231) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 r hr hb _ _ b1 b2 b4
  cases b3 : r (Fin.ofNat 237 234)
  · cases b5 : r (Fin.ofNat 237 232)
    · cases b6 : r (Fin.ofNat 237 231)
      · exact h4 r hr hb b1 b2 b4 b3 b5 b6
      · cases b12 : r (Fin.ofNat 237 225)
        · exact h3 r hr hb b1 b2 b4 b3 b5 b6 b12
            (ap_false r hr 227 231 235 4 (by decide) rfl rfl (by decide) b6 b2)
        · exact wit r 6 (by decide) (by decide) b12 b6
    · cases b10 : r (Fin.ofNat 237 227)
      · exact h2 r hr hb b1 b2 b4 b3 b5 b10
          (ap_false r hr 229 232 235 3 (by decide) rfl rfl (by decide) b5 b2)
      · exact wit r 5 (by decide) (by decide) b10 b5
  · cases b6 : r (Fin.ofNat 237 231)
    · exact h1 r hr hb b1 b2 b4 b3 b6
    · exact wit r 3 (by decide) (by decide) b6 b3

end OMA.R_Green14_W_3_16_R1_H1_R1_H3_R1
