import OMAReductions.R_oeis_a109132_R1
import Mathlib

-- Reduction oeis-a109132.R1.H2.R1 of step oeis-a109132.R1.H2
-- Credit: @MBimrose
--
-- The upper bound `H2` of `oeis-a109132.R1` asks every factorial Chen prime to be at most `77! + 1`.
-- This reduction splits it three ways:
--  * `H2` (Wilson): if `n + 1` is prime then `n + 1 ∣ n! + 1` (Wilson's theorem), so `n! + 1` is
--    composite for every `n ≥ 3` and the whole infinite family `n = p - 1` is excluded.
--  * `H1` (finite range): every `n` with `78 ≤ n ≤ 500` fails to have both `n! + 1` and `n!/3 + 1`
--    prime; this is a finite statement checked by kernel primality certificates.
--  * `H3` (tail): the remaining unbounded range `n > 500` with `n + 1` composite, i.e. exactly the
--    open content of the conjecture after the two decidable pieces are removed.

namespace OMA.R_oeis_a109132_R1_H2_R1

open OMA.S_oeis_a109132

/-- For `n ≥ 3` the number `n! + 3 = 3 * (n!/3 + 1)` is never prime, and it is a semiprime exactly
when `n!/3 + 1` is prime. Hence `n! + 1` is a factorial Chen prime exactly when both `n! + 1` and
`n!/3 + 1` are prime. -/
theorem chen_iff (n : ℕ) (hn : 3 ≤ n) :
    IsFactorialChenPrime (n.factorial + 1) ↔
      ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime) := by
  have h3n : 3 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  have hdiv : n.factorial / 3 * 3 = n.factorial := Nat.div_mul_cancel h3n
  have hN : n.factorial + 3 = 3 * (n.factorial / 3 + 1) := by omega
  have hgt : 3 < n.factorial + 3 := by
    have : 6 ≤ n.factorial := by
      have h6 : (3 : ℕ).factorial ≤ n.factorial := Nat.factorial_le hn
      have h9 : (3 : ℕ).factorial = 6 := rfl
      omega
    omega
  constructor
  · rintro ⟨⟨hNprime, hcase⟩, -⟩
    refine ⟨hNprime, ?_⟩
    rcases hcase with hprime | ⟨a, b, ha, hb, hab⟩
    · exfalso
      have hdvd : 3 ∣ n.factorial + 3 := hN ▸ dvd_mul_right 3 _
      rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h3 | h3
      · omega
      · omega
    · have hdvd : 3 ∣ a * b := by rw [← hab]; exact hN ▸ dvd_mul_right 3 _
      rcases (show Nat.Prime 3 from by norm_num).dvd_mul.mp hdvd with h3a | h3b
      · have ha3 : a = 3 := by
          rcases ha.eq_one_or_self_of_dvd 3 h3a with h | h
          · omega
          · omega
        have : b = n.factorial / 3 + 1 := by
          rw [ha3] at hab
          omega
        rwa [this] at hb
      · have hb3 : b = 3 := by
          rcases hb.eq_one_or_self_of_dvd 3 h3b with h | h
          · omega
          · omega
        have : a = n.factorial / 3 + 1 := by
          rw [hb3] at hab
          omega
        rwa [this] at ha
  · rintro ⟨hNprime, hSprime⟩
    refine ⟨⟨hNprime, Or.inr ⟨3, n.factorial / 3 + 1, by norm_num, hSprime, ?_⟩⟩, n, rfl⟩
    omega

/-- If `n ≤ 77` then `n! + 1 ≤ 77! + 1`. -/
theorem factorial_mono_bound (n : ℕ) (hn : n ≤ 77) :
    n.factorial + 1 ≤ Nat.factorial 77 + 1 := by
  have := Nat.factorial_le hn
  omega

/-- Finite range `[78, 500]`: no `n` there has both `n! + 1` and `n!/3 + 1` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 78 ≤ n → n ≤ 500 →
    ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime)

/-- Wilson: if `n + 1` is prime then `n! + 1` is not a factorial Chen prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (n + 1).Prime → ¬ IsFactorialChenPrime (n.factorial + 1)

/-- The remaining unbounded range: `n > 500` with `n + 1` composite. -/
def H3 : Prop :=
  ∀ n : ℕ, 500 < n → ¬ (n + 1).Prime → IsFactorialChenPrime (n.factorial + 1) → n ≤ 77

theorem main : H1 → H2 → H3 → OMA.R_oeis_a109132_R1.H2 := by
  intro h1 h2 h3 p hp
  obtain ⟨hchen, n, hn⟩ := hp
  rw [hn] at hchen ⊢
  by_cases hsmall : n ≤ 77
  · exact factorial_mono_bound n hsmall
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨hNprime, hSprime⟩ := (chen_iff n hn3).mp ⟨hchen, n, rfl⟩
    by_cases h500 : n ≤ 500
    · exact absurd ⟨hNprime, hSprime⟩ (h1 n (by omega) h500)
    · by_cases hp1 : (n + 1).Prime
      · exact absurd ⟨hchen, n, rfl⟩ (h2 n hn3 hp1)
      · exact absurd (h3 n (by omega) hp1 ⟨hchen, n, rfl⟩) (by omega)

end OMA.R_oeis_a109132_R1_H2_R1
