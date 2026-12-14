import OMAReductions.R_Green14_W_3_20_R1

-- Reduction Green14.W_3_20.R1.H2.R1 of step Green14.W_3_20.R1.H2
-- Credit: @sauronsoul-bit

namespace OMA.R_Green14_W_3_20_R1_H2_R1

def H1 : Prop := ∀ r : Fin 389 → Bool,
  r (Fin.ofNat 389 (194 - 3)) = true →
  (∀ i : Fin 389, 194 - 3 < i.val → i.val < 194 + 3 → r i = false) →
  ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
    ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

def H2 : Prop := ∀ r : Fin 389 → Bool,
  r (Fin.ofNat 389 (194 - 4)) = true →
  (∀ i : Fin 389, 194 - 4 < i.val → i.val < 194 + 4 → r i = false) →
  ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
    ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

def H3 : Prop := ∀ r : Fin 389 → Bool,
  r (Fin.ofNat 389 (194 - 5)) = true →
  (∀ i : Fin 389, 194 - 5 < i.val → i.val < 194 + 5 → r i = false) →
  ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
    ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_20_R1.H2 := by
  intro h1 h2 h3 r j hj3 hj5 hr hi
  have hj : j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
  rcases hj with h | h | h
  · rw [h] at hr hi
    exact h1 r hr hi
  · rw [h] at hr hi
    exact h2 r hr hi
  · rw [h] at hr hi
    exact h3 r hr hi

end OMA.R_Green14_W_3_20_R1_H2_R1
