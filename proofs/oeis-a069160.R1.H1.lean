import OMAReductions.R_oeis_a069160_R1
import Mathlib

-- Step oeis-a069160.R1.H1: for each n <= 300 the kernel finds a prime n^2+1+k with k < 2n (trial division up to the square root, in chunks).

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

open OMAHelp_np in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a069160_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 1 ≤ n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 1 ≤ n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 0 166 r0 (by decide +kernel)
  have r2 := ext_range ((fun n => 1 ≤ n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 166 73 r1 (by decide +kernel)
  have r3 := ext_range ((fun n => 1 ≤ n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 239 53 r2 (by decide +kernel)
  have r4 := ext_range ((fun n => 1 ≤ n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true)) 292 9 r3 (by decide +kernel)
  have key : ∀ n < 301, 1 ≤ n → ∃ k < 2 * n, isP (n ^ 2 + 1 + k) = true := fun n hn => r4 n (by omega)
  intro n hn h1
  obtain ⟨k, hk, hp⟩ := key n (by omega) h1
  have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  exact ⟨n ^ 2 + 1 + k, prime_of_isP hp, by omega, by omega⟩
