import OMAReductions.R_Green14_W_3_16_R1_H1_R1
import Mathlib.Tactic
/-! Extend the fixed suffix using pairs with steps four through six. -/
-- Source: reductions/Green14.W_3_16.R1.H1.R1.lean

namespace OMA.R_Green14_W_3_16_R1_H1_R1_H2_R1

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

/-- d=4 pair blocked: 233 red, 229 not red; forced 230 not red. -/
def H1 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = true → r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = false → r (Fin.ofNat 237 233) = true →
    r (Fin.ofNat 237 229) = false → r (Fin.ofNat 237 230) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

/-- d=5 pair blocked: 233 not red, 232 red, 227 not red; forced 228 not red. -/
def H2 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = true → r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = false → r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 232) = true → r (Fin.ofNat 237 227) = false →
    r (Fin.ofNat 237 228) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

/-- d=6 pair blocked: 233, 232 not red, 231 red, 225 not red; forced 226 not red. -/
def H3 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = true → r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = false → r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 232) = false → r (Fin.ofNat 237 231) = true →
    r (Fin.ofNat 237 225) = false → r (Fin.ofNat 237 226) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

/-- Cells 231..235 all not red, 236 red. -/
def H4 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 237 236) = true → r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = false → r (Fin.ofNat 237 233) = false →
    r (Fin.ofNat 237 232) = false → r (Fin.ofNat 237 231) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 r hred hblue _ _ b236 b235 b234
  cases b233 : r (Fin.ofNat 237 233)
  · cases b232 : r (Fin.ofNat 237 232)
    · cases b231 : r (Fin.ofNat 237 231)
      · exact h4 r hred hblue b236 b235 b234 b233 b232 b231
      · cases b225 : r (Fin.ofNat 237 225)
        · exact h3 r hred hblue b236 b235 b234 b233 b232 b231 b225
            (ap_false r hred 226 231 236 5 (by omega) (by omega) (by omega) (by omega) b231 b236)
        · exact wit r 6 (by omega) (by omega) b225 b231
    · cases b227 : r (Fin.ofNat 237 227)
      · exact h2 r hred hblue b236 b235 b234 b233 b232 b227
          (ap_false r hred 228 232 236 4 (by omega) (by omega) (by omega) (by omega) b232 b236)
      · exact wit r 5 (by omega) (by omega) b227 b232
  · cases b229 : r (Fin.ofNat 237 229)
    · exact h1 r hred hblue b236 b235 b234 b233 b229
        (ap_false r hred 230 233 236 3 (by omega) (by omega) (by omega) (by omega) b233 b236)
    · exact wit r 4 (by omega) (by omega) b229 b233

end OMA.R_Green14_W_3_16_R1_H1_R1_H2_R1
