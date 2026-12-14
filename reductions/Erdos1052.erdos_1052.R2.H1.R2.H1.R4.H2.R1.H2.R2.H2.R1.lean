import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n →
    ∃ a : List ℕ, a.length = n.primeFactors.card ∧ a.prod = n ∧
      (a.map Nat.succ).prod = 2 * a.prod

def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ a : List ℕ, a.length ≤ k →
    (a.map Nat.succ).prod = 2 * a.prod → a.prod ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2.H2 := by
  intro hfac hbound k
  obtain ⟨B, hb⟩ := hbound k
  refine ⟨B, ?_⟩
  intro n hn hk
  by_cases hz : n = 0
  · simp [hz]
  obtain ⟨a, ha, hp, he⟩ := hfac n hn (Nat.pos_of_ne_zero hz)
  exact hp ▸ hb a (ha.trans_le hk) he

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1
