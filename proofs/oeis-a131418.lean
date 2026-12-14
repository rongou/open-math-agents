import OMAStatements.S_oeis_a131418

-- Shortening of the proof of A131418 (#9864). The shift need not be the
-- digit sum of n. Cancel it in the digit-sum congruence for n+s alone.
lemma digitShift {b d n s : ℕ} (e : b % d = 1)
    (h : s = (Nat.digits b (n+s)).sum) : d ∣ n := by
  simpa [← h] using Nat.modEq_digits_sum d b e (n+s)

theorem OMA.solution : type_of% @OMA.S_oeis_a131418.main := by
  exact fun _ h => digitShift (b := 10) rfl h
