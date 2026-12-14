import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2

/- Induction on P: each p ≡ 2 (mod 3) with odd exponent contributes a factor 3 to 1 + p^e. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.prod_insert ha, Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr fun x _ => by positivity), Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      have h3 : 3 ∣ 1 + a ^ e a := by
        rcases hc with ⟨hp, k, hk⟩
        rw [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, pow_succ, pow_mul,
          Nat.mul_mod, show (2:ℕ)^2 = 4 by norm_num, Nat.pow_mod]
        norm_num
      have := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
      omega
    · omega
