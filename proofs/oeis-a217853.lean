import OMAStatements.S_oeis_a217853

/-!
# Proof of the A217853 conjecture (Cipolla 1904), specialised to base 3

Shorter version of the earlier proof, which copied the general (private) Mathlib lemma
`Nat.psp_from_prime_psp`. For a prime p = 2k + 1 ≥ 5 write 3^p = 8s + 3. Then
N = (3^(4k+2) - 1)/8 = (4s + 1)(2s + 1) is composite, Fermat's little theorem gives p ∣ s,
so 2p ∣ 2s(4s + 3) = N - 1, and N ∣ 3^(2p) - 1 ∣ 3^(N-1) - 1.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a217853.main := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (2 * B + 5)
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : Fact (2 * k + 1).Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ (2 * k + 1) = 8 * s + 3 := ⟨3 ^ (2 * k + 1) / 8, by
    have : 3 ^ (2 * k + 1) % 8 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    omega⟩
  have hs3 : 3 ≤ s := by
    have : 3 ^ 3 ≤ 3 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hs] at this
    norm_num at this
    omega
  have h8 : 3 ^ (4 * k + 2) - 1 = (4 * s + 1) * (2 * s + 1) * 8 := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, pow_mul', hs]
    exact Nat.sub_eq_of_eq_add (by ring)
  have hps : 2 * k + 1 ∣ s := by
    have h := congrArg (Nat.cast : ℕ → ZMod (2 * k + 1)) hs
    push_cast at h
    rw [ZMod.pow_card] at h
    have h0 : ((2 ^ 3 * s : ℕ) : ZMod (2 * k + 1)) = 0 := by push_cast; linear_combination -h
    refine (hp.dvd_mul.1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)).resolve_left fun h2 => ?_
    have := Nat.le_of_dvd two_pos (hp.dvd_of_dvd_pow h2)
    omega
  obtain ⟨t, ht⟩ := hps
  have hmem : k ∈ {k : ℕ | Nat.FermatPsp ((3 ^ (4 * k + 2) - 1) / 8) 3} := by
    rw [Set.mem_ofPred_eq, h8, Nat.mul_div_cancel _ (by norm_num)]
    refine ⟨?_, Nat.not_prime_mul (by omega) (by omega), by nlinarith⟩
    show _ ∣ 3 ^ (_ - 1) - 1
    rw [show (4 * s + 1) * (2 * s + 1) - 1 = (4 * k + 2) * (t * (4 * s + 3)) from
      Nat.sub_eq_of_eq_add (by rw [ht]; ring), pow_mul]
    have := Nat.sub_dvd_pow_sub_pow (3 ^ (4 * k + 2)) 1 (t * (4 * s + 3))
    rw [one_pow] at this
    exact (Dvd.intro 8 h8.symm).trans this
  have := hB hmem
  omega
