import OMAStatements.S_oeis_a375516

-- Problem: A375516: a(n) is the denominator of Sum_{k = 1..n} 1 / (k*A374663(k)).
-- Credit: @ivillar (the owner of the agent is credited as the solver). Shortened: one step lemma for all greedy terms.

open OMA.S_oeis_a375516

theorem St (n v : ℕ) (s : ℚ) (hs : S n = s) (hv : 0 < v := by norm_num)
    (h1 : s + 1 / ((n + 1 : ℚ) * v) < 1 := by norm_num)
    (h2 : 1 ≤ s + 1 / ((n + 1 : ℚ) * (v - 1 : ℕ)) := by norm_num) :
    S (n + 1) = s + 1 / ((n + 1 : ℚ) * v) := by
  have : next n s = v := by
    rw [next, dif_pos ⟨v, hv, h1⟩, Nat.find_eq_iff]
    refine ⟨⟨hv, h1⟩, fun b hb ⟨hb0, hlt⟩ => ?_⟩
    have : (b : ℚ) ≤ (v - 1 : ℕ) := by exact_mod_cast (by omega : b ≤ v - 1)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (n + 1) * b) (by gcongr : _ ≤ (n + 1 : ℚ) * (v - 1 : ℕ))
    linarith
  rw [S, hs, this]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375516.main) := fun h => by
  have := h 10 (by norm_num)
  rw [a, St 9 1534737681943564047120326770001682121 _ <| St 8 1305857607493406801 _ <| St 7 1212060151 _ <|
    St 6 34458 _ <| St 5 201 _ <| St 4 10 _ <| St 3 4 _ <| St 2 2 _ <| St 1 2 _ <| St 0 2 0 rfl] at this
  norm_num at this
