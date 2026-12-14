import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

-- The descent and block-checking lemmas come from the original proof by @Twalways.
-- Checking every seed in one interval removes the separate residue class arguments.

open CollatzConjecture

private def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | k + 1, x => decide (x < n) || drops n k (collatzStep x)

private lemma drops_spec (n : ℕ) : ∀ k x, drops n k x = true →
    ∃ i, collatzStep^[i] x < n
  | 0, x, h => ⟨0, of_decide_eq_true h⟩
  | k + 1, x, h => by
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := drops_spec n k (collatzStep x) h
      exact ⟨i + 1, hi⟩

private lemma positive {x : ℕ} (hx : 0 < x) : ∀ i, 0 < collatzStep^[i] x
  | 0 => hx
  | i + 1 => by
    rw [Function.iterate_succ_apply', collatzStep]
    have h := positive hx i
    split
    · rename_i even
      have := Nat.even_iff.mp even
      omega
    · omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1.H1 := by
  have cert : ∀ q : Fin 50, ∀ r : Fin 1000,
      2 ≤ q.val * 1000 + r.val → drops (q.val * 1000 + r.val) 220 (q.val * 1000 + r.val) = true := by
    decide +kernel
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hp hn
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    have h := cert ⟨n / 1000, by omega⟩ ⟨n % 1000, Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    rw [Nat.mul_comm, Nat.div_add_mod] at h
    obtain ⟨i, hi⟩ := drops_spec n 220 n (h (by omega))
    obtain ⟨t, ht⟩ := ih _ hi (positive hp i) (hi.trans hn)
    exact ⟨t + i, by rw [Function.iterate_add_apply, ht]⟩
