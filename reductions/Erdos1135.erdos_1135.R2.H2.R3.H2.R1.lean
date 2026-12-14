-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ s k : ℕ, 95 ≤ s → s ≤ 134 → 3 ^ s < 2 ^ k → ¬ (2 ^ k * 2048 ^ s ≤ 6145 ^ s)

def H2 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k →
    (S.card = 94 ∨ S.card = 135 ∨ S.card = 147 ∨ 188 ≤ S.card) →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R3.H2 := by
  intro h1 h2 k n S hn hS hcard hlt hle
  by_cases hmid : 95 ≤ S.card ∧ S.card ≤ 134
  · exact False.elim (h1 S.card k hmid.1 hmid.2 hlt hle)
  · exact h2 k n S hn hS (by omega) hlt hle

end OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1
