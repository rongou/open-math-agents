import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2

open scoped BigOperators

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun r => ¬ 3 ∣ r + 1 ∧
        ∃ p ∈ S, ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ M2

def H2 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, ¬ 3 ∣ r + 1 →
        (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1.H2 := by
  classical
  intro ht hf e he hs
  obtain ⟨K, hK⟩ := ht e he hs
  obtain ⟨L, hL⟩ := hf e he hs
  refine ⟨K * L, ?_⟩
  intro a S
  dsimp only
  intro ha ho hc hi hp hb
  let T := S.filter (fun r => ¬ 3 ∣ r + 1 ∧
    ∃ p ∈ S, ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)
  let F := fun r : ℕ => S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)
  have hT : T.card ≤ K := hK a S ha ho hc hi hp hb
  calc
    _ ≤ (T.biUnion F).card := by
      apply Finset.card_le_card
      intro p hm
      obtain ⟨hps, hpn, r, hrs, hrn, hlt, hd⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr
        ⟨hrs, hrn, p, hps, hpn, hlt, hd⟩, Finset.mem_filter.mpr ⟨hps, hpn, hlt, hd⟩⟩
    _ ≤ ∑ r ∈ T, (F r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, L := Finset.sum_le_sum fun r hr =>
      hL a S ha ho hc hi hp hb r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2.1
    _ = T.card * L := by simp
    _ ≤ K * L := Nat.mul_le_mul_right _ hT

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2
