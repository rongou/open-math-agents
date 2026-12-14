import OMAReductions.R_oeis_a090530_R1

-- Step oeis-a090530.R1.H1: hypothesis H1 of reduction oeis-a090530.R1
-- Credit: @MMace31
-- H1 := ∀ p ≤ 300, p.Prime → ∃ k, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime
-- For every 1 ≤ p ≤ 300 some multiple k = p * j with j ≤ 258 has k - 1 and k + 1 prime (checked
-- numerically); the kernel checks it with trial division up to the square root (tdiv_spec).

namespace OMA.A090530H1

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

theorem witnesses : ∀ p, p < 301 → 0 < p →
    ∃ j, j < 259 ∧ 0 < j ∧ primeB (p * j - 1) = true ∧ primeB (p * j + 1) = true := by
  decide +kernel

end OMA.A090530H1

theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := by
  intro p hp hprime
  obtain ⟨j, -, hj, h1, h2⟩ := OMA.A090530H1.witnesses p (by omega) hprime.pos
  exact ⟨p * j, Nat.mul_pos hprime.pos hj, dvd_mul_right p j, OMA.A090530H1.primeB_spec h1,
    OMA.A090530H1.primeB_spec h2⟩
