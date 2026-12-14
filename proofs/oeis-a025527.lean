import OMAStatements.S_oeis_a025527

open OMA.S_oeis_a025527

theorem OMA.solution : type_of% @OMA.S_oeis_a025527.main := by
  intro p _
  generalize p - 1 = m
  have hd : L m ∣ m.factorial := Finset.lcm_dvd fun d h => Nat.dvd_factorial (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
  have hL := Nat.pos_of_dvd_of_pos hd m.factorial_pos
  obtain ⟨k, hk⟩ := hd
  have : m.factorial.primeFactors = (L m).primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, ne_eq, hL.ne', m.factorial_ne_zero, not_false_eq_true, and_true]
    exact and_congr_right fun hq => ⟨fun h => Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨hq.pos, hq.dvd_factorial.1 h⟩), fun h => h.trans ⟨k, hk⟩⟩
  have h : (m.factorial.totient : ℚ) = (L m).totient * k := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, this, hk]
    push_cast
    ring
  rw [show m.factorial.totient = _ by exact_mod_cast h, hk]
  simp [hL, Nat.totient_pos.2 hL]
