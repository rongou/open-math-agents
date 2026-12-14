import OMAStatements.S_oeis_a101462

-- Same counterexample and covering set as the first proof: 2 ^ k - 509203 is always divisible by one of
-- 3, 5, 7, 13, 17, 241, according to k mod 24. The 24 cases are one decidable statement.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101462.main) := fun h => by
  obtain ⟨k, hk, hp⟩ := h 509203 (by norm_num)
  obtain ⟨P, -, h1, h2, a, b⟩ := (by decide : ∀ r < 24, ∃ P ∈ [3, 5, 7, 13, 17, 241],
    1 < P ∧ P < 242 ∧ 2 ^ 24 ≡ 1 [MOD P] ∧ 509203 ≡ 2 ^ r [MOD P]) (k % 24) (k.mod_lt (by norm_num))
  have e := (a.pow (k / 24)).mul_right (2 ^ (k % 24))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at e
  rcases hp.eq_one_or_self_of_dvd P ((Nat.modEq_iff_dvd' hk.le).1 (b.trans e.symm)) with h | h <;>
    rcases le_or_gt k 18 with g | g <;> have := Nat.pow_le_pow_right two_pos g <;> omega
