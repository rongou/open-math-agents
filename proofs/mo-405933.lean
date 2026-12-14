import OMAStatements.S_mo_405933

open OMA.S_mo_405933 in
theorem OMA.solution : type_of% @OMA.S_mo_405933.main := by
  have t (b n : ℕ) (hb : 2 ≤ b) : hasZero b n ↔ ∃ j, b ^ j ≤ n ∧ n % b ^ (j + 1) < b ^ j :=
    exists_congr fun j => by
      rw [pow_succ, ← Nat.mod_mul_right_div_self, Nat.div_eq_zero_iff_lt (by positivity : 0 < b ^ j)]
  -- 2 ^ 312500 fixes 6847488 modulo 10 ^ 8, so the residue repeats along 256359 + 312500 q
  have r (q : ℕ) : 2 ^ (256359 + 312500 * q) ≡ 6847488 [MOD 100000000] := by
    induction q with
    | zero => decide +kernel
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
      exact (ih.mul_right _).trans (by decide +kernel)
  have z (e : ℕ) (h24 : 24 ≤ e) (hr : e % 312500 = 256359) : hasZero 10 (2 ^ e) := by
    refine (t 10 _ (by decide)).2 ⟨7, (Nat.pow_le_pow_right (by decide) h24).trans' (by decide), ?_⟩
    rw [← Nat.mod_add_div e 312500, hr]
    exact lt_of_eq_of_lt (r _) (by decide)
  exact ⟨t, z _ (by decide +kernel) (by decide +kernel)⟩
