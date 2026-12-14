import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1

/-! Classify the prime powers contributing a factor of five by the residue of their base. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 5 = 4 ∧ n.factorization p % 2 = 1)).card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p =>
      (p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2)).card ≤ B

private lemma residues (p e : ℕ) (h : 5 ∣ 1 + p ^ e) :
    (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2) := by
  have hm : p ^ e % 5 = 4 := by omega
  rw [Nat.pow_mod] at hm
  have hp := Nat.mod_lt p (by decide : 0 < 5)
  have he := Nat.mod_lt e (by decide : 0 < 4)
  have de : e = 4 * (e / 4) + e % 4 := by omega
  generalize hr : p % 5 = r at *
  interval_cases r
  · cases e <;> norm_num at hm
  · simp at hm
  all_goals
    conv at hm => lhs; arg 1; rw [de, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (_ ^ 4)] at hm
    norm_num at hm
    generalize hs : e % 4 = s at hm he
    interval_cases s <;> norm_num at hm <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, fun n hn => ?_⟩
  apply le_trans _ (Nat.add_le_add (ha n hn) (hb n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
  rcases residues p (n.factorization p) hd with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H1_R1
