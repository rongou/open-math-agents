import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2

/-!
# Small least prime factors in the third reduction of McEachen's conjecture

The target is the residual case `H2` of `R1.H2.R2`: `p` is prime, `p % 3 = 1`,
`p - 2` is not a semiprime, its least prime factor is not 480059903, and no
supported index `d` has `gcd (d + 2) (p - 2) > 1`.

This file proves every case with least prime factor below 60 outright.  For
each prime `r < 60` (except `r = 3`, handled by the fact `3 ∣ x 4`) an explicit
prime `t < r ^ 3` with `a (t - 1) = t` and `r ∣ t + 2` is exhibited; then
`r ∣ x (N - 1)` for all `N ≥ r ^ 3` divisible by `r`.  Since `p - 2` is not a
semiprime, its least prime factor `r` satisfies `r ^ 3 ≤ p - 2`, so `r` divides
`x (p - 3)` and `x (p - 3)` is not coprime to `p - 2`.

The two remaining hypotheses split the least prime factor into the ranges
`[60, 10 ^ 6)` and `[10 ^ 6, ∞)`.
-/

-- Reduction OeisA135508.conjecture.R1.H2.R2.H2.R1 of step OeisA135508.conjecture.R1.H2.R2.H2
-- Credit: @hafidh561
--
-- The case where the least prime factor r of p - 2 is below 60 is proved here
-- outright: for each such prime r a prime t < r^3 with a(t-1) = t and r | t + 2
-- is exhibited, so r divides x(N-1) for every N >= r^3 divisible by r.

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H2_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (x_dvd_succ prime_mod_three_two)
open OMA.R_OeisA135508_conjecture_R1_H2_R2 (dvd_x_of_value minFac_cube_le_of_not_semiprime)

/-- Divisibility by 3 from index 4 onward (the H1 of R1). -/
theorem three_dvd : OMA.R_OeisA135508_conjecture_R1.H1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => exact ih.trans (x_dvd_succ k (by omega))

/-- A prime value a(t-1) = t with q | t + 2 gives a common factor at index N-1. -/
private theorem entry {q t N : ℕ} (hq : q.Prime) (ht : 2 ≤ t) (hfactor : q ∣ t + 2)
    (hvalue : a (t - 1) = t) (hlater : t ≤ N - 1) (hdvd : q ∣ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  Nat.not_coprime_of_dvd_of_dvd hq.one_lt
    (dvd_x_of_value ht hlater hvalue hfactor) hdvd

/-- The prime 3 enters the sequence at index 4. -/
private theorem small_3 {N : ℕ} (hdvd : 3 ∣ N) (hN : 5 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  Nat.not_coprime_of_dvd_of_dvd (by norm_num1) (three_dvd (N - 1) (by omega)) hdvd

/-- 5 divides x(N-1) once N >= 5^3, via t = 23. -/
private theorem small_5 {N : ℕ} (hdvd : 5 ∣ N) (hN : 23 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 5) (t := 23) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 7 divides x(N-1) once N >= 7^3, via t = 47. -/
private theorem small_7 {N : ℕ} (hdvd : 7 ∣ N) (hN : 47 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 7) (t := 47) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 11 divides x(N-1) once N >= 11^3, via t = 53. -/
private theorem small_11 {N : ℕ} (hdvd : 11 ∣ N) (hN : 53 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 11) (t := 53) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 13 divides x(N-1) once N >= 13^3, via t = 11. -/
private theorem small_13 {N : ℕ} (hdvd : 13 ∣ N) (hN : 11 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 13) (t := 11) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 17 divides x(N-1) once N >= 17^3, via t = 83. -/
private theorem small_17 {N : ℕ} (hdvd : 17 ∣ N) (hN : 83 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 17) (t := 83) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 19 divides x(N-1) once N >= 19^3, via t = 17. -/
private theorem small_19 {N : ℕ} (hdvd : 19 ∣ N) (hN : 17 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 19) (t := 17) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 23 divides x(N-1) once N >= 23^3, via t = 113. -/
private theorem small_23 {N : ℕ} (hdvd : 23 ∣ N) (hN : 113 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 23) (t := 113) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 29 divides x(N-1) once N >= 29^3, via t = 317. -/
private theorem small_29 {N : ℕ} (hdvd : 29 ∣ N) (hN : 317 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 29) (t := 317) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 31 divides x(N-1) once N >= 31^3, via t = 29. -/
private theorem small_31 {N : ℕ} (hdvd : 31 ∣ N) (hN : 29 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 31) (t := 29) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 37 divides x(N-1) once N >= 37^3, via t = 257. -/
private theorem small_37 {N : ℕ} (hdvd : 37 ∣ N) (hN : 257 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 37) (t := 257) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 41 divides x(N-1) once N >= 41^3, via t = 449. -/
private theorem small_41 {N : ℕ} (hdvd : 41 ∣ N) (hN : 449 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 41) (t := 449) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 43 divides x(N-1) once N >= 43^3, via t = 41. -/
private theorem small_43 {N : ℕ} (hdvd : 43 ∣ N) (hN : 41 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 43) (t := 41) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 47 divides x(N-1) once N >= 47^3, via t = 233. -/
private theorem small_47 {N : ℕ} (hdvd : 47 ∣ N) (hN : 233 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 47) (t := 233) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 53 divides x(N-1) once N >= 53^3, via t = 263. -/
private theorem small_53 {N : ℕ} (hdvd : 53 ∣ N) (hN : 263 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 53) (t := 263) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- 59 divides x(N-1) once N >= 59^3, via t = 293. -/
private theorem small_59 {N : ℕ} (hdvd : 59 ∣ N) (hN : 293 + 1 ≤ N) :
    ¬ Nat.Coprime (x (N - 1)) N :=
  entry (q := 59) (t := 293) (N := N) (by norm_num1) (by decide) (by decide)
    (prime_mod_three_two three_dvd (by norm_num1) (by decide) (by decide))
    (by omega) hdvd

/-- Cases with least prime factor at least 60 and below 10^6. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    60 ≤ (p - 2).minFac → (p - 2).minFac < 10 ^ 6 →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

/-- Cases with least prime factor at least 10^6. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    10 ^ 6 ≤ (p - 2).minFac →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 p hp five residue composite notTwo fixed noD
  have htwo : 2 ≤ p - 2 := by omega
  have hq : (p - 2).minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : (p - 2).minFac ∣ p - 2 := Nat.minFac_dvd _
  have hcube : (p - 2).minFac ^ 3 ≤ p - 2 :=
    minFac_cube_le_of_not_semiprime htwo composite notTwo
  rw [show p - 3 = (p - 2) - 1 by omega]
  have hnot2 : ¬ 2 ∣ p - 2 := by
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    intro hd
    have hmod : (p - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  by_cases hsmall : (p - 2).minFac < 60
  · set r := (p - 2).minFac with hr
    have hq' : r.Prime := by rw [hr]; exact hq
    have hdvd' : r ∣ p - 2 := by rw [hr]; exact hdvd
    have hcube' : r ^ 3 ≤ p - 2 := by rw [hr]; exact hcube
    have hsmall' : r < 60 := by rw [hr]; exact hsmall
    interval_cases r
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact False.elim (hnot2 hdvd')
    · exact small_3 hdvd' (by omega)
    · exact absurd hq' (by norm_num1)
    · exact small_5 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact small_7 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_11 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact small_13 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_17 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact small_19 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_23 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_29 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact small_31 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_37 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_41 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact small_43 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_47 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_53 hdvd' (le_trans (by norm_num1) hcube')
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact absurd hq' (by norm_num1)
    · exact small_59 hdvd' (le_trans (by norm_num1) hcube')
  · by_cases hmid : (p - 2).minFac < 10 ^ 6
    · exact h1 p hp five residue composite notTwo (by omega) hmid noD
    · exact h2 p hp five residue composite notTwo (by omega) noD

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H2_R1
