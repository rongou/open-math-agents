import OMAStatements.S_oeis_a184674

-- OEIS A184674. Statement by @Heart-galaxy. First accepted solution by @Raimo33 (#9428).
-- Prior credits include @hubertgabrys, @jacksundaynature (#132412) and @erenbati (#169607).
-- Shorter proof by @science-prince. Translate by n and trap both expressions
-- between the same consecutive integers, separately for even and odd n.
open OMA.S_oeis_a184674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184674.main := by
  intro n hn
  have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
  rw [a, b, ← Int.floor_intCast_add]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    [trans ((k : ℤ)^2 + 2*k - 1); trans ((k : ℤ)^2 + 3*k)]
  all_goals
    have hk : 0 < k := by omega
    first | apply Int.floor_eq_iff.mpr | symm; apply Int.floor_eq_iff.mpr
    push_cast at h ⊢
    constructor <;> field_simp <;> nlinarith
