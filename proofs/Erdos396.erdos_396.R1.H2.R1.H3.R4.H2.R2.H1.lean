import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2.H1 := by
  intro L n p hLn hp hLp hcarry
  have hval := Nat.factorization_choose' (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hbound : n.centralBinom.factorization p =
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hinterval (b : ℕ) : Ico 1 (b + 1) = Icc 1 b := by
      ext j
      simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
    simpa [Nat.centralBinom, two_mul, hinterval] using hval
  rw [hbound, Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply]
  · have hindex (i : ℕ) (hi : i ∈ range L) (hd : p ∣ n - i) : i = n % p := by
      have hiL := mem_range.mp hi
      have hm := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).2 hd
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (show i < p by omega)] using hm
    by_cases hex : ∃ i ∈ range L, p ∣ n - i
    · obtain ⟨i, hi, hd⟩ := hex
      rw [sum_eq_single i]
      · exact hcarry i (mem_range.mp hi) hd
      · intro j hj hji
        apply Nat.factorization_eq_zero_of_not_dvd
        exact fun hjd => hji ((hindex j hj hjd).trans (hindex i hi hd).symm)
      · simp [hi]
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi
        exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hex ⟨i, hi, hd⟩)
  · intro i hi
    have := mem_range.mp hi
    omega
