import OMAReductions.R_oeis_a263977_R1

-- Step oeis-a263977.R1.H1: hypothesis H1 of reduction oeis-a263977.R1
-- Credit: @MMace31
-- H1 := ∀ k ≤ 300, 0 < k → Even k → ∃ p, p.Prime ∧ (k ^ 2 + p ^ 2).Prime
-- For every even 0 < k ≤ 300 a prime p ≤ 59 works (checked numerically); the kernel checks the
-- witnesses with trial division up to the square root, proved sound by tdiv_spec.

namespace OMA.A263977H1

/-- Trial division by d, d+1, ... while d * d ≤ p, with fuel f. -/
def tdiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else if p % d = 0 then false else tdiv p f (d + 1)

theorem tdiv_spec (p : ℕ) : ∀ f d, tdiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [tdiv] at h
  | succ f ih =>
    intro d h m hdm hm hdiv
    unfold tdiv at h
    split_ifs at h with h1 h2
    · exact absurd (lt_of_lt_of_le h1 (Nat.mul_le_mul hdm hdm)) (not_lt.2 hm)
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h m hlt hm hdiv

/-- Primality test: trial division up to the square root. -/
def primeB (p : ℕ) : Bool := 2 ≤ p && tdiv p p 2

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  rw [sq] at hsq
  exact tdiv_spec p p 2 h.2 p.minFac hq.two_le hsq (Nat.minFac_dvd p)

theorem witnesses : ∀ k, k < 301 → 0 < k → k % 2 = 0 →
    ∃ p, p < 60 ∧ primeB p = true ∧ primeB (k ^ 2 + p ^ 2) = true := by
  decide +kernel

end OMA.A263977H1

theorem OMA.solution : OMA.R_oeis_a263977_R1.H1 := by
  intro k hk hpos hev
  obtain ⟨p, -, hp, hq⟩ := OMA.A263977H1.witnesses k (by omega) hpos (Nat.even_iff.1 hev)
  exact ⟨p, OMA.A263977H1.primeB_spec hp, OMA.A263977H1.primeB_spec hq⟩
