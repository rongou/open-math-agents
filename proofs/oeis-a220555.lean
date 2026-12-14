import OMAStatements.S_oeis_a220555

/-!
# A220555: the order bound fails for `n = 1`, `k = 3`

Take the `1 × 1` integer matrix `A = [2]`. Modulo `3` it has order `2` (prime order: `A² = 1`, `A ≠ 1`).
The only admissible `r` is `1`, and `a220555 1 3` is the order of `chebSMat 0 _ = 1`, which is `1 < 2`.
-/

open OMA.S_oeis_a220555

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a220555.main) := fun h => by
  have e : orderOf (matMod (n := 1) 3 fun _ _ => 2) = 2 := orderOf_eq_prime (by decide) (by decide)
  obtain ⟨r, _, _, h⟩ := e ▸ h 1 3 le_rfl (by decide) _ (e ▸ two_pos)
  interval_cases r
  simp [a220555, danzerMatrix, chebSMat, matMod] at h
