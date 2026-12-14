import OMAStatements.S_oeis_a010055

private theorem lcm_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).properDivisors.lcm id = p ^ (k - 1) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hdk, hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdk
    have : i < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    exact pow_dvd_pow p (by omega)
  · apply Finset.dvd_lcm (s := (p ^ k).properDivisors) (f := id)
    rw [Nat.mem_properDivisors]
    exact ⟨pow_dvd_pow p (by omega), Nat.pow_lt_pow_right hp.one_lt (by omega)⟩

private theorem lcm_not_prime_pow (n : ℕ) (hn : 1 < n) (hnp : ¬ IsPrimePow n) :
    n.properDivisors.lcm id = n :=
  Nat.dvd_antisymm (Finset.lcm_dvd fun d hd => (Nat.mem_properDivisors.mp hd).1)
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp h => by
      rcases k with _ | k
      · simp
      · exact Finset.dvd_lcm (Nat.mem_properDivisors.2 ⟨h, (Nat.le_of_dvd (by omega) h).lt_of_ne
          fun e => hnp ⟨p, k + 1, hp.prime, by omega, e⟩⟩))

open OMA.S_oeis_a010055 in
theorem OMA.solution : type_of% @OMA.S_oeis_a010055.main := by
  intro n hn
  unfold a lcmProper
  by_cases hpp : IsPrimePow n
  · rw [if_pos (Or.inr hpp)]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hφ : ((p ^ k).totient : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos k)).ne'
    rw [lcm_prime_pow p k hp hk, Nat.cast_one, eq_div_iff hφ, one_mul, Nat.totient_prime_pow hp hk]
    push_cast [Nat.cast_sub hp.one_le]
    cases k with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
  · simp [hn.ne', hpp, lcm_not_prime_pow n hn hpp]
