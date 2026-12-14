import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1

/-! Split the endpoint extension by two observed colors. -/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R2

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = true → r 57 = true →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = true → r 57 = false →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = false → r 134 = true →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = false → r 134 = false →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro tt tf ft ff r
  cases first : r 126 with
  | false =>
    cases second : r 134 with
    | false => exact ff r first second
    | true => exact ft r first second
  | true =>
    cases second : r 57 with
    | false => exact tf r first second
    | true => exact tt r first second

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R2
