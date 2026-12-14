import OMAStatements.S_oeis_a204983

open OMA.S_oeis_a204983

-- With n = 2^v m (m odd) and d the order of 2 mod m: 2^v (2^d - 1) is admissible, and any
-- admissible 2^j (2^e - 1) has v ≤ j (2^e - 1 is odd) and d ≤ e (m ∣ 2^e - 1).
theorem OMA.solution : type_of% @OMA.S_oeis_a204983.main := by
  intro n hn
  set v := padicValNat 2 n
  set m := oddPart n
  have hm : m = ordCompl[2] n := by simp [m, oddPart, ← Nat.factorization_def n Nat.prime_two]
  have hsplit : n = 2 ^ v * m := by
    simpa only [v, hm, Nat.factorization_def n Nat.prime_two] using
      (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hcop : Nat.Coprime 2 m := hm ▸ Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hd : 0 < a007733 n ∧ m ∣ 2 ^ a007733 n - 1 := Nat.sInf_mem (s := {d | 0 < d ∧ m ∣ 2 ^ d - 1}) ⟨m.totient,
    Nat.totient_pos.2 (hm ▸ Nat.ordCompl_pos 2 (by omega)),
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 (Nat.ModEq.pow_totient hcop).symm⟩
  have e j d : 2 ^ (j + d) - 2 ^ j = 2 ^ j * (2 ^ d - 1) := by
    rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
  have hmem : 2 ^ v * (2 ^ a007733 n - 1) ∈ {x : ℕ | ∃ j k : ℕ, j < k ∧ x = 2 ^ k - 2 ^ j ∧ n ∣ x} :=
    ⟨v, v + a007733 n, by omega, (e _ _).symm, by nth_rw 1 [hsplit]; exact mul_dvd_mul_left _ hd.2⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨j, k, hjk, rfl, hdiv⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
  rw [e] at hdiv ⊢
  rw [hsplit] at hdiv
  have hcop' : Nat.Coprime 2 (2 ^ d - 1) := Nat.coprime_two_left.2
    (Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, by omega⟩) odd_one)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ((Nat.pow_dvd_pow_iff_le_right one_lt_two).1
    ((hcop'.pow_left _).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hdiv))))
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.sInf_le (s := {d | 0 < d ∧ m ∣ 2 ^ d - 1}) ⟨by omega,
      (hcop.symm.pow_right j).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hdiv)⟩)) 1)
