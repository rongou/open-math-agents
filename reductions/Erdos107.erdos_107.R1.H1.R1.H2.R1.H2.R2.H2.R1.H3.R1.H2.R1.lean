import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1

/-! A five-point cap isolates a smaller branch of the anchored cup-cap step. -/
-- Credit: @jangsa

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

private theorem middle_false {b c : Bool}
    (h : (false = b ∧ b = c) ∨ (false = b ∧ c = false) ∨ (b = c ∧ c = false)) :
    b = false ∧ c = false := by
  cases b <;> cases c <;> simp_all

private theorem prefix_false {a b : Bool}
    (h : (a = b ∧ b = false) ∨ (a = b ∧ false = true) ∨ (b = false ∧ false = true)) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all

private theorem suffix_false {c d : Bool}
    (h : (true = false ∧ false = c) ∨ (true = false ∧ c = d) ∨ (false = c ∧ c = d)) :
    c = false ∧ d = false := by
  cases c <;> cases d <;> simp_all

/-- The two negative signs force both five-point caps to end at 8,9. -/
private theorem forced_caps {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (h678 : g 6 7 8 = true) (h345 : g 3 4 5 = true)
    (h346 : g 3 4 6 = false) (h578 : g 5 7 8 = false) :
    g 3 4 7 = false ∧ g 4 7 8 = false ∧ g 4 5 7 = false ∧ g 5 7 8 = false := by
  have p5678 := hp 5 6 7 8 (by decide) (by decide) (by decide)
  rw [h578, h678] at p5678
  have h567 := (prefix_false p5678).1
  have p3456 := hp 3 4 5 6 (by decide) (by decide) (by decide)
  rw [h345, h346] at p3456
  obtain ⟨h356, h456⟩ := suffix_false p3456
  have p3567 := hp 3 5 6 7 (by decide) (by decide) (by decide)
  rw [h356, h567] at p3567
  have h367 := (middle_false p3567).2
  have p4567 := hp 4 5 6 7 (by decide) (by decide) (by decide)
  rw [h456, h567] at p4567
  obtain ⟨h457, h467⟩ := middle_false p4567
  have p3467 := hp 3 4 6 7 (by decide) (by decide) (by decide)
  rw [h346, h467] at p3467
  have h347 := (middle_false p3467).1
  have p4578 := hp 4 5 7 8 (by decide) (by decide) (by decide)
  rw [h457, h578] at p4578
  exact ⟨h347, (middle_false p4578).2, h457, h578⟩

/-- A fixed five-point cap and a single positive turn force an opposite-chain pair. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → ¬ mono false 6 →
  (g 6 8 9 = true ∧ g 4 5 7 = false ∧ g 5 7 8 = false ∧ g 7 8 9 = false) →
  joined 4 4 ∨ joined 5 3

/-- The cap fails, and either the turn at 5,7,8 or both other separating turns are positive. -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true) →
  (g 5 7 8 = true ∨ (g 4 5 7 = true ∧ g 3 4 6 = true)) →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro hcap hremaining g
  dsimp only
  intro hp hpos5 hneg5 hneg6 ha
  cases h578 : g 5 7 8 with
  | true => exact hremaining g hp hpos5 hneg5 hneg6 ha (Or.inl h578)
  | false =>
    cases h457 : g 4 5 7 with
    | false => exact hcap g hp hpos5 hneg6 ⟨ha.2.2.2.1, h457, h578, ha.2.1⟩
    | true =>
      have h346 : g 3 4 6 = true := by
        cases h : g 3 4 6 with
        | true => rfl
        | false =>
          have hcontr := (forced_caps hp ha.1 ha.2.2.2.2 h h578).2.2.1
          rw [h457] at hcontr
          cases hcontr
      exact hremaining g hp hpos5 hneg5 hneg6 ha (Or.inr ⟨h457, h346⟩)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
