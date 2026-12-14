import OMAStatements.S_oeis_a395235

/-!
The first term of OEIS A395235 and Wouter van Doorn's Pell construction
appear in section 3.2 of arXiv:2605.06697 and in @romechenko's proof
for Left to Solve (PR #55279). The proof below uses the original seed
and a direct cubic identity on all terms of the conjecture.
-/
open OMA.S_oeis_a395235

private theorem powerful_times_square (s : ℕ) {n : ℕ} (hs : 0 < s) (hn : IsPowerful n) :
    IsPowerful (n * s^2) := by
  refine ⟨mul_pos hn.1 (by positivity), fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (hn.2 p hp h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _

private theorem seed : IsTerm 130576327 := by
  refine ⟨?_, 11427, by decide, by decide⟩
  apply powerful_times_square 617 (by decide) (n := 343)
  refine ⟨by decide, fun f hf hd => ?_⟩
  have h := hf.dvd_of_dvd_pow (show f ∣ 7 ^ 3 from hd)
  have eq := (Nat.prime_dvd_prime_iff_eq hf (by decide)).mp h
  exact eq ▸ (by decide)

/-- If N is a term with N + 2 = k², then N(2N+3)² is a larger term. -/
private theorem grow {n : ℕ} (h : IsTerm n) : ∃ m, IsTerm m ∧ n < m := by
  rcases h with ⟨ha, k, hk, h⟩
  have hc : k^2 = n+2 := by have := Nat.pow_le_pow_left hk 2; omega
  have cross : (k*(2*n+1))^2 = n*(2*n+3)^2 + 2 := by
    rw [mul_pow, hc]
    ring
  refine ⟨n*(2*n+3)^2, ⟨powerful_times_square _ (by omega) ha, k*(2*n+1), ?_, by omega⟩, ?_⟩
  · exact hk.trans (Nat.le_mul_of_pos_right k (by omega))
  · exact lt_mul_of_one_lt_right ha.1 (by nlinarith)

theorem OMA.solution : type_of% @OMA.S_oeis_a395235.main := by
  intro h
  obtain ⟨a, ha, hmax⟩ := h.exists_maximal ⟨_, seed⟩
  obtain ⟨b, hb, hlt⟩ := grow ha
  exact hlt.not_ge (hmax hb hlt.le)

