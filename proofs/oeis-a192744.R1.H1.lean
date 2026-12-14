import OMAReductions.R_oeis_a192744_R1

/-!
Step H1 of `reductions/oeis-a192744.R1.lean` (reduction by @eltociear).

Reducing `p n` modulo the monic `X^2 - X - 1` leaves `C (c n) + C (d n) * X`, where
`c (n+1) = d n + (n+1)!` and `d (n+1) = c n + d n` (because `X * (c + d X) ≡ d + (c + d) X`).
So `a n = c n`, and the four-term recurrence is a polynomial identity in `c m, d m, m!`.
-/

namespace OMA.R_oeis_a192744_R1.ProofH1

open Polynomial OMA.S_oeis_a192744

/-- The pair `(c n, d n)` of coefficients of `p n %ₘ (X^2 - X - 1)`. -/
def cd : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((cd n).2 + ((n + 1).factorial : ℤ), (cd n).1 + (cd n).2)

lemma g_monic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  have : (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 - (X + 1) := by ring
  rw [this]
  apply monic_X_pow_sub
  have : (X + 1 : ℤ[X]).degree ≤ 1 := by compute_degree
  exact lt_of_le_of_lt this (by norm_num)

lemma decomp (n : ℕ) :
    ∃ q : ℤ[X], C (cd n).1 + C (cd n).2 * X + (X ^ 2 - X - 1) * q = p n := by
  induction n with
  | zero => exact ⟨0, by simp [cd, p]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨X * q + C (cd n).2, ?_⟩
    rw [p, ← hq]
    simp only [cd]
    simp only [C_add]
    ring

lemma a_eq (n : ℕ) : a n = (cd n).1 := by
  obtain ⟨q, hq⟩ := decomp n
  have hdeg : degree (C (cd n).1 + C (cd n).2 * X) < degree (X ^ 2 - X - 1 : ℤ[X]) := by
    have h1 : degree (C (cd n).1 + C (cd n).2 * X) ≤ 1 := by compute_degree
    have h2 : degree (X ^ 2 - X - 1 : ℤ[X]) = 2 := by compute_degree!
    rw [h2]
    exact lt_of_le_of_lt h1 (by norm_num)
  have h := (div_modByMonic_unique q _ g_monic ⟨hq, hdeg⟩).2
  unfold a
  rw [h]
  simp

theorem solution : H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  have e4 : m + 4 - 4 = m := by omega
  rw [e1, e2, e3, e4, a_eq, a_eq, a_eq, a_eq, a_eq]
  simp only [cd, Nat.factorial_succ]
  push_cast
  ring

end OMA.R_oeis_a192744_R1.ProofH1

theorem OMA.solution : OMA.R_oeis_a192744_R1.H1 := OMA.R_oeis_a192744_R1.ProofH1.solution
