import OMAReductions.R_oeis_a255472_R1
import Mathlib

-- Step oeis-a255472.R1.H1: for 3 < n <= 300 the kernel finds p <= n with p and 2n - p prime and one of them a lesser sexy prime. Checked in 2 kernel chunks.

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

namespace OMAHelp_ck

open OMAHelp_np OMA.S_oeis_a255472

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck1 : ∀ i < 264, ((fun n => 3 < n → ∃ p < n + 1, isP p = true ∧ isP (2 * n - p) = true ∧ (isP (p + 6) = true ∨ isP (2 * n - p + 6) = true))) (0 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : ∀ i < 37, ((fun n => 3 < n → ∃ p < n + 1, isP p = true ∧ isP (2 * n - p) = true ∧ (isP (p + 6) = true ∨ isP (2 * n - p + 6) = true))) (264 + i) := by decide +kernel

end OMAHelp_ck

open OMAHelp_np OMA.S_oeis_a255472 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a255472_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 3 < n → ∃ p < n + 1, isP p = true ∧ isP (2 * n - p) = true ∧ (isP (p + 6) = true ∨ isP (2 * n - p + 6) = true)) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 3 < n → ∃ p < n + 1, isP p = true ∧ isP (2 * n - p) = true ∧ (isP (p + 6) = true ∨ isP (2 * n - p + 6) = true))) 0 264 r0 OMAHelp_ck.ck1
  have r2 := ext_range ((fun n => 3 < n → ∃ p < n + 1, isP p = true ∧ isP (2 * n - p) = true ∧ (isP (p + 6) = true ∨ isP (2 * n - p + 6) = true))) 264 37 r1 OMAHelp_ck.ck2
  have key : ∀ n < 301, 3 < n → ∃ p < n + 1, isP p = true ∧ isP (2 * n - p) = true ∧ (isP (p + 6) = true ∨ isP (2 * n - p + 6) = true) := fun n hn => r2 n (by omega)
  intro n hn h3
  obtain ⟨p, hp, a, b, c⟩ := key n (by omega) h3
  refine ⟨p, 2 * n - p, prime_of_isP a, prime_of_isP b, by omega, by omega, ?_⟩
  exact c.imp (fun h => ⟨prime_of_isP a, prime_of_isP h⟩) (fun h => ⟨prime_of_isP b, prime_of_isP h⟩)
