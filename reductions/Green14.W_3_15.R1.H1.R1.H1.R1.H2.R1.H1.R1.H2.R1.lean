import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Reduction Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 116) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 116 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 142) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 116) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 116 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 142) = false →
    r (Fin.ofNat 217 154) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 116) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 116 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 142) = false →
    r (Fin.ofNat 217 154) = false →
    (r (Fin.ofNat 217 130) = true ∨ r (Fin.ofNat 217 136) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 116) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 116 → r i = false) →
    r (Fin.ofNat 217 103) = false →
    r (Fin.ofNat 217 142) = false →
    r (Fin.ofNat 217 154) = false →
    r (Fin.ofNat 217 130) = false →
    r (Fin.ofNat 217 136) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro part1 part2 part3 part4 r midpoint picked earlier hb103 noRed noBlue
  cases h142 : r (Fin.ofNat 217 142) with
  | true => exact part1 r midpoint picked earlier hb103 h142 noRed noBlue
  | false =>
    cases h154 : r (Fin.ofNat 217 154) with
    | true => exact part2 r midpoint picked earlier hb103 h142 h154 noRed noBlue
    | false =>
      cases h130 : r (Fin.ofNat 217 130) with
      | true => exact part3 r midpoint picked earlier hb103 h142 h154 (Or.inl h130) noRed noBlue
      | false =>
        cases h136 : r (Fin.ofNat 217 136) with
        | true => exact part3 r midpoint picked earlier hb103 h142 h154 (Or.inr h136) noRed noBlue
        | false => exact part4 r midpoint picked earlier hb103 h142 h154 h130 h136 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
