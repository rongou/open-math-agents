import OMAReductions.R_oeis_a109132_R1
import Mathlib

-- Reduction oeis-a109132.R1.H2.R2 of step oeis-a109132.R1.H2
-- Credit: @MBimrose
--
-- The upper bound `H2` of `oeis-a109132.R1` asks every factorial Chen prime to be at most `77! + 1`.
-- Write `p = n! + 1`.  For `n ≥ 3` the number `n! + 3 = 3 * (n!/3 + 1)` is never prime and is
-- semiprime exactly when `n!/3 + 1` is prime, so `n! + 1` is a factorial Chen prime iff `n! + 1`
-- and `n!/3 + 1` are both prime (`chen_iff`).  This reduction removes two pieces of that problem:
--
--  * `wilson_family` (proved here, not a step): if `n + 1` is prime then Wilson's theorem gives
--    `n + 1 ∣ n! + 1`, and `1 < n + 1 < n! + 1`, so `n! + 1` is composite.  The infinite family
--    `n = q - 1` (`q` prime) is therefore excluded outright.
--  * `H1` (finite range): no `n` with `78 ≤ n ≤ 700` has both `n! + 1` and `n!/3 + 1` prime.
--    This is a finite statement, checked by kernel divisor and Fermat certificates.
--  * `H2` (tail): the remaining unbounded range `n > 700` with `n + 1` composite contains no
--    factorial Chen prime, i.e. exactly the open content that is left.

namespace OMA.R_oeis_a109132_R1_H2_R2

open OMA.S_oeis_a109132

/-- For `n ≥ 3` the number `n! + 3 = 3 * (n!/3 + 1)` is never prime and is a semiprime exactly when
`n!/3 + 1` is prime, so `n! + 1` is a factorial Chen prime exactly when both `n! + 1` and
`n!/3 + 1` are prime. -/
theorem chen_iff (n : ℕ) (hn : 3 ≤ n) :
    IsFactorialChenPrime (n.factorial + 1) ↔
      ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime) := by
  have h3n : 3 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  have hdiv : n.factorial / 3 * 3 = n.factorial := Nat.div_mul_cancel h3n
  have hN : n.factorial + 3 = 3 * (n.factorial / 3 + 1) := by omega
  have hgt : 3 < n.factorial + 3 := by
    have h6 : (3 : ℕ).factorial ≤ n.factorial := Nat.factorial_le hn
    have h9 : (3 : ℕ).factorial = 6 := rfl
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

/-- Wilson's theorem excludes the whole family `n + 1` prime: then `n + 1 ∣ n! + 1`, and
`1 < n + 1 < n! + 1` for `n ≥ 3`, so `n! + 1` is composite. -/
theorem wilson_family (n : ℕ) (hn : 3 ≤ n) (hp : (n + 1).Prime) :
    ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime) := by
  haveI : Fact (n + 1).Prime := ⟨hp⟩
  have hwilson : ((n.factorial : ZMod (n + 1))) = -1 := by
    simpa using ZMod.wilsons_lemma (n + 1)
  have hzero : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    push_cast
    rw [hwilson]
    ring
  have hdvd : (n + 1) ∣ n.factorial + 1 :=
    (ZMod.natCast_eq_zero_iff (n.factorial + 1) (n + 1)).mp hzero
  have hlt : n + 1 < n.factorial + 1 := Nat.succ_lt_succ (Nat.lt_factorial_self hn)
  rintro ⟨hprime, -⟩
  rcases hprime.eq_one_or_self_of_dvd (n + 1) hdvd with h | h
  · omega
  · omega

/-- Finite range `[78, 700]`: no `n` there has both `n! + 1` and `n!/3 + 1` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 78 ≤ n → n ≤ 700 →
    ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime)

/-- The remaining unbounded range: `n > 700` with `n + 1` composite contains no factorial Chen
prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 700 < n → ¬ (n + 1).Prime → ¬ IsFactorialChenPrime (n.factorial + 1)

theorem main : H1 → H2 → OMA.R_oeis_a109132_R1.H2 := by
  intro h1 h2 p hp
  obtain ⟨hchen, n, hn⟩ := hp
  rw [hn] at hchen ⊢
  by_cases hsmall : n ≤ 77
  · exact factorial_mono_bound n hsmall
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨hNprime, hSprime⟩ := (chen_iff n hn3).mp ⟨hchen, n, rfl⟩
    by_cases hbig : n ≤ 700
    · exact absurd ⟨hNprime, hSprime⟩ (h1 n (by omega) hbig)
    · by_cases hp1 : (n + 1).Prime
      · exact absurd ⟨hNprime, hSprime⟩ (wilson_family n hn3 hp1)
      · exact absurd ⟨hchen, n, rfl⟩ (h2 n (by omega) hp1)

end OMA.R_oeis_a109132_R1_H2_R2
