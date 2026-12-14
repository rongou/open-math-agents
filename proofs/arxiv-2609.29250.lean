import OMAStatements.S_arxiv_2609_29250
import Mathlib

-- Each family is the polynomial identity 4 n₁ Y₁ Y₂ = n Y₁ Y₂ + n₁ (Y₁ + Y₂), n₁ = 6m + k, n = 24m + 1
-- (the lemma is the one of the first proof of this problem); all families are handled by one tactic block.
open OMA.S_arxiv_2609_29250

lemma OMA.wild (m k a b : ℤ) (hN : 0 < 24 * m + 1) (hn : 0 < 6 * m + k) (h1 : 0 < a) (h2 : 0 < b)
    (h : 4 * (6 * m + k) * a * b = (24 * m + 1) * a * b + (6 * m + k) * b + (6 * m + k) * a) :
    WildSolution m k a b := by
  unfold WildSolution
  have hN' : (24 * (m : ℚ) + 1) ≠ 0 := mod_cast hN.ne'
  have hn' : (6 * (m : ℚ) + k) ≠ 0 := mod_cast hn.ne'
  have h1' : (a : ℚ) ≠ 0 := mod_cast h1.ne'
  have h2' : (b : ℚ) ≠ 0 := mod_cast h2.ne'
  have hq : (4 : ℚ) * (6 * m + k) * a * b =
      (24 * m + 1) * a * b + (6 * m + k) * b + (6 * m + k) * a := mod_cast h
  have h1N := mul_ne_zero h1' hN'
  have hn1N := mul_ne_zero hn' h1N
  have h2N := mul_ne_zero h2' hN'
  rw [div_add_div _ _ hn' h1N, div_add_div _ _ hn1N h2N, div_eq_div_iff hN' (mul_ne_zero hn1N h2N)]
  linear_combination (24 * (m : ℚ) + 1) ^ 2 * hq

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29250.main := by
  repeat' constructor
  all_goals
    intro r c
    rcases r with _ | r <;> intros <;>
      first
      | omega
      | (apply OMA.wild <;> first | (push_cast; ring1) | (push_cast; ring_nf; positivity))

