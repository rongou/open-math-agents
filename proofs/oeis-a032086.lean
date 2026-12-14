import OMAStatements.S_oeis_a032086

-- Builds on the accepted proofs by @ivillar, @takanashi898, and @vubui.
open OMA.S_oeis_a032086 PowerSeries

-- Splitting the offset by parity reduces the recurrence to identities of powers.
private theorem step m : a (m + 5) = 3 * a (m + 4) + 3 * a (m + 3) - 9 * a (m + 2) := by
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd' <;>
    simp [a, Nat.add_div, Nat.add_mod, pow_succ] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a032086.main := by
  refine ⟨fun n h => by convert step (n - 5) using 5 <;> omega,
    ?_, fun _ _ ⟨k, e⟩ => ?_, fun _ _ ⟨k, e⟩ => ?_⟩
  -- The numerator fixes the first five coefficients; the rest follow from step.
  · ext (_ | _ | _ | _ | _ | m) <;>
      simp [sub_mul, mul_sub, mul_assoc, mul_left_comm X, series, coeff_X_pow_mul', step] <;>
      first | ring1 | norm_num [a]
  all_goals
    rw [a, if_neg (by omega), if_neg (by omega), e]
    simp [Nat.add_div, ← two_mul]
    ring
