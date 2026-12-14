import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 5 = 4 ∧ n.factorization p % 2 = 1)).card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p =>
      (p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2)).card ≤ B

lemma classify (p a : ℕ) (h : 5 ∣ 1 + p ^ a) :
    (p % 5 = 4 ∧ a % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ a % 4 = 2) := by
  have hr := Nat.mod_lt p (by decide : 0 < 5)
  have hs := Nat.mod_lt a (by decide : 0 < 4)
  have he : a = 4 * (a / 4) + a % 4 := by omega
  have hh : (1 + p ^ a) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.pow_mod, he, pow_add, pow_mul, Nat.mul_mod] at hh
  generalize hx : p % 5 = x at *
  by_cases hz : x = 0
  · subst x
    by_cases ha : a = 0
    · simp [ha] at h
    · have hh' : (1 + p ^ a) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
      simp [Nat.add_mod 1, Nat.pow_mod p, hz, zero_pow ha] at hh'
  · have hfour : x ^ 4 % 5 = 1 := by interval_cases x <;> norm_num at *
    rw [Nat.pow_mod (x ^ 4), hfour, one_pow] at hh
    generalize hy : a % 4 = y at hh hs
    interval_cases x <;> interval_cases y <;> norm_num at * <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn => ?_⟩
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hA n hn) (hB n hn)))
  intro p hp
  obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
  rcases classify p _ hd with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H1_R1
