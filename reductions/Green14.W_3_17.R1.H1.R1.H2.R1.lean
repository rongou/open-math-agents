import OMAReductions.R_Green14_W_3_17_R1_H1_R1
import Mathlib.Tactic
/-! Extend the fixed suffix using pairs with steps four through six. -/
-- Source: reductions/Green14.W_3_17.R1.H1.R1.lean

namespace OMA.R_Green14_W_3_17_R1_H1_R1_H2_R1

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

/-- d=4 pair blocked: 274 red, 270 not red; forced 271 not red. -/
def H1 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = true → r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = false → r (Fin.ofNat 278 274) = true →
    r (Fin.ofNat 278 270) = false → r (Fin.ofNat 278 271) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

/-- d=5 pair blocked: 274 not red, 273 red, 268 not red; forced 269 not red. -/
def H2 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = true → r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = false → r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 273) = true → r (Fin.ofNat 278 268) = false →
    r (Fin.ofNat 278 269) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

/-- d=6 pair blocked: 274, 273 not red, 272 red, 266 not red; forced 267 not red. -/
def H3 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = true → r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = false → r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 273) = false → r (Fin.ofNat 278 272) = true →
    r (Fin.ofNat 278 266) = false → r (Fin.ofNat 278 267) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

/-- Cells 272..276 all not red, 277 red. -/
def H4 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    r (Fin.ofNat 278 277) = true → r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = false → r (Fin.ofNat 278 274) = false →
    r (Fin.ofNat 278 273) = false → r (Fin.ofNat 278 272) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 r hred hblue _ _ b277 b276 b275
  cases b274 : r (Fin.ofNat 278 274)
  · cases b273 : r (Fin.ofNat 278 273)
    · cases b272 : r (Fin.ofNat 278 272)
      · exact h4 r hred hblue b277 b276 b275 b274 b273 b272
      · cases b266 : r (Fin.ofNat 278 266)
        · exact h3 r hred hblue b277 b276 b275 b274 b273 b272 b266
            (ap_false r hred 267 272 277 5 (by omega) (by omega) (by omega) (by omega) b272 b277)
        · exact wit r 6 (by omega) (by omega) b266 b272
    · cases b268 : r (Fin.ofNat 278 268)
      · exact h2 r hred hblue b277 b276 b275 b274 b273 b268
          (ap_false r hred 269 273 277 4 (by omega) (by omega) (by omega) (by omega) b273 b277)
      · exact wit r 5 (by omega) (by omega) b268 b273
  · cases b270 : r (Fin.ofNat 278 270)
    · exact h1 r hred hblue b277 b276 b275 b274 b270
        (ap_false r hred 271 274 277 3 (by omega) (by omega) (by omega) (by omega) b274 b277)
    · exact wit r 4 (by omega) (by omega) b270 b274

end OMA.R_Green14_W_3_17_R1_H1_R1_H2_R1
