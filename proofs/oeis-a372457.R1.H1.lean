import OMAReductions.R_oeis_a372457_R1
import Mathlib

/-!
# oeis-a372457.R1.H1: the exponents `4 ≤ n ≤ 10`

Let `k₇(n)` be the least root of `k ^ 2 + k + 1 ≡ 0 (mod 7 ^ n)`. If `k` is least with some prime
power `p ^ n ∣ k ^ 2 + k + 1`, then `k ≤ k₇(n)`, so `p ^ n ≤ k₇(n) ^ 2 + k₇(n) + 1` bounds `p`.
The reduction gives `p % 3 = 1` and `p ≠ 3`. For each remaining prime `p ≠ 7`, if `p ^ n` divides
both `k ^ 2 + k + 1` and `r ^ 2 + r + 1`, then `p ^ n` divides `(k - r) (k + r + 1)` and `p` cannot
divide both factors (it would divide `(2k+1)^2 - 4(k^2+k+1) = -3`), so `k ≡ r` or
`k ≡ -1 - r (mod p ^ n)`. With `r` the least root mod `p ^ n`, both are impossible for `k ≤ k₇(n)`.
-/

namespace OMA.P_oeis_a372457_R1_H1

private lemma key {p n k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hn : n ≠ 0)
    (hk : p ^ n ∣ k ^ 2 + k + 1) (hr : p ^ n ∣ r ^ 2 + r + 1) :
    (p : ℤ) ^ n ∣ (k : ℤ) - r ∨ (p : ℤ) ^ n ∣ (k : ℤ) + r + 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hk' : (p : ℤ) ^ n ∣ (k : ℤ) ^ 2 + k + 1 := by exact_mod_cast hk
  have hr' : (p : ℤ) ^ n ∣ (r : ℤ) ^ 2 + r + 1 := by exact_mod_cast hr
  have hprod : (p : ℤ) ^ n ∣ ((k : ℤ) - r) * ((k : ℤ) + r + 1) := by
    have e : ((k : ℤ) - r) * ((k : ℤ) + r + 1) =
        ((k : ℤ) ^ 2 + k + 1) - ((r : ℤ) ^ 2 + r + 1) := by ring
    rw [e]
    exact dvd_sub hk' hr'
  have hpk : (p : ℤ) ∣ (k : ℤ) ^ 2 + k + 1 := (dvd_pow_self (p : ℤ) hn).trans hk'
  have hboth : ¬ ((p : ℤ) ∣ (k : ℤ) - r ∧ (p : ℤ) ∣ (k : ℤ) + r + 1) := by
    rintro ⟨h1, h2⟩
    have h3 : (p : ℤ) ∣ 3 := by
      have e : (3 : ℤ) = 4 * ((k : ℤ) ^ 2 + k + 1) - (((k : ℤ) - r) + ((k : ℤ) + r + 1)) ^ 2 := by
        ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hpk _) (dvd_pow (dvd_add h1 h2) two_ne_zero)
    have h3' : p ∣ 3 := by exact_mod_cast h3
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3')
  by_cases h2 : (p : ℤ) ∣ (k : ℤ) + r + 1
  · right
    have h1 : ¬ (p : ℤ) ∣ (k : ℤ) - r := fun h1 => hboth ⟨h1, h2⟩
    first
      | exact hpZ.pow_dvd_of_dvd_mul_left n h1 hprod
      | exact hpZ.pow_dvd_of_dvd_mul_right n h1 hprod
      | exact (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 h1).pow_left).dvd_of_dvd_mul_left hprod
      | exact (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 h1).pow_left).dvd_of_dvd_mul_right hprod
  · left
    first
      | exact hpZ.pow_dvd_of_dvd_mul_right n h2 hprod
      | exact hpZ.pow_dvd_of_dvd_mul_left n h2 hprod
      | exact (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 h2).pow_left).dvd_of_dvd_mul_right hprod
      | exact (((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 h2).pow_left).dvd_of_dvd_mul_left hprod

/-- A root `k` of `k ^ 2 + k + 1 ≡ 0 (mod p ^ n)` below the least root `r` is impossible
(as long as `k + r + 1 < p ^ n`, which rules out the companion root `p ^ n - 1 - r`). -/
private lemma no_smaller_root {p n k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hn : n ≠ 0)
    (hk : p ^ n ∣ k ^ 2 + k + 1) (hr : p ^ n ∣ r ^ 2 + r + 1)
    (hkr : k < r) (hsum : k + r + 1 < p ^ n) : False := by
  have hcast : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := (Nat.cast_pow p n).symm
  rcases key hp hp3 hn hk hr with h | h
  · rw [hcast] at h
    have h' : ((p ^ n : ℕ) : ℤ) ∣ (r : ℤ) - k := by
      have := dvd_neg.mpr h
      rwa [neg_sub] at this
    have hpos : (0 : ℤ) < (r : ℤ) - k := by omega
    have hle := Int.le_of_dvd hpos h'
    generalize p ^ n = P at *
    omega
  · rw [hcast] at h
    have hpos : (0 : ℤ) < (k : ℤ) + r + 1 := by omega
    have hle := Int.le_of_dvd hpos h
    generalize p ^ n = P at *
    omega

/-- The common frame: `k ≤ k₇`, and every prime other than `7` below `B` is excluded. -/
private lemma frame (n k k₇ B : ℕ) (hn : 2 ≤ n)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ n ∣ k ^ 2 + k + 1} k)
    (h7 : 7 ^ n ∣ k₇ ^ 2 + k₇ + 1) (hB : k₇ ^ 2 + k₇ + 1 < B ^ n)
    (hall : ∀ p : ℕ, p < B → p.Prime → p % 3 = 1 → p ≠ 7 →
      p ^ n ∣ k ^ 2 + k + 1 → k ≤ k₇ → False) :
    7 ^ n ∣ k ^ 2 + k + 1 := by
  have hle : k ≤ k₇ := hk.2 ⟨7, by norm_num, h7⟩
  obtain ⟨p, hp, hdvd⟩ := hk.1
  by_cases hp7 : p = 7
  · subst hp7; exact hdvd
  exfalso
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h9 : 9 ∣ k ^ 2 + k + 1 := by
      have : 3 ^ 2 ∣ k ^ 2 + k + 1 := (Nat.pow_dvd_pow 3 hn).trans hdvd
      simpa using this
    exact OMA.R_oeis_a372457_R1.not_nine_dvd_sq_add_add_one k h9
  have hmod : p % 3 = 1 :=
    OMA.R_oeis_a372457_R1.prime_dvd_sq_add_add_one_mod_three hp hp3
      ((dvd_pow_self p (by omega)).trans hdvd)
  have hpB : p < B := by
    by_contra hcon
    have h1 : B ^ n ≤ p ^ n := Nat.pow_le_pow_left (by omega) n
    have h2 : p ^ n ≤ k ^ 2 + k + 1 := Nat.le_of_dvd (by omega) hdvd
    have h3 : k ^ 2 + k + 1 ≤ k₇ ^ 2 + k₇ + 1 := by
      have := Nat.pow_le_pow_left hle 2
      omega
    first | omega | linarith
  exact hall p hpB hp hmod hp7 hdvd hle


private lemma case_4 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 4 ∣ k ^ 2 + k + 1} k) :
    7 ^ 4 ∣ k ^ 2 + k + 1 := by
  refine frame 4 k 1047 33 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 ∨ p = 19 ∨ p = 31 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl | rfl | rfl
  · exact no_smaller_root (r := 7627) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 2819) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 261831) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

private lemma case_5 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 5 ∣ k ^ 2 + k + 1} k) :
    7 ^ 5 ∣ k ^ 2 + k + 1 := by
  refine frame 5 k 1353 18 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl
  · exact no_smaller_root (r := 150432) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

private lemma case_6 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 6 ∣ k ^ 2 + k + 1} k) :
    7 ^ 6 ∣ k ^ 2 + k + 1 := by
  refine frame 6 k 34967 33 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 ∨ p = 19 ∨ p = 31 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl | rfl | rfl
  · exact no_smaller_root (r := 963446) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 2342958) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 40373092) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

private lemma case_7 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 7 ∣ k ^ 2 + k + 1} k) :
    7 ^ 7 ∣ k ^ 2 + k + 1 := by
  refine frame 7 k 82681 26 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 ∨ p = 19 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl | rfl
  · exact no_smaller_root (r := 20270682) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 44702922) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

private lemma case_8 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 8 ∣ k ^ 2 + k + 1} k) :
    7 ^ 8 ∣ k ^ 2 + k + 1 := by
  refine frame 8 k 2387947 40 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl | rfl | rfl | rfl
  · exact no_smaller_root (r := 271264750) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 3620189878) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 354961099307) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 300330031126) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

private lemma case_9 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 9 ∣ k ^ 2 + k + 1} k) :
    7 ^ 9 ∣ k ^ 2 + k + 1 := by
  refine frame 9 k 14906455 40 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl | rfl | rfl | rfl
  · exact no_smaller_root (r := 3807388854) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 132248314449) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 8030980436276) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 24287026146320) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

private lemma case_10 (k : ℕ)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p ^ 10 ∣ k ^ 2 + k + 1} k) :
    7 ^ 10 ∣ k ^ 2 + k + 1 := by
  refine frame 10 k 135967276 43 (by norm_num) hk
    (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num) (by norm_num) ?_
  intro p hpB hp hmod hp7 hdvd hle
  have hcase : p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 := by
    interval_cases p <;> first | omega | (norm_num at hp)
  rcases hcase with rfl | rfl | rfl | rfl
  · exact no_smaller_root (r := 46225386346) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 1803877872224) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 378185690685670) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))
  · exact no_smaller_root (r := 24287026146320) hp (by norm_num) (by norm_num) hdvd
      (by first | decide | (rw [Nat.dvd_iff_mod_eq_zero]; norm_num) | norm_num)
      (by omega) (by first | omega | (norm_num; omega))

end OMA.P_oeis_a372457_R1_H1

open OMA.P_oeis_a372457_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a372457_R1.H1 := by
  intro n k hn4 hn10 hk
  interval_cases n
  · exact case_4 k hk
  · exact case_5 k hk
  · exact case_6 k hk
  · exact case_7 k hk
  · exact case_8 k hk
  · exact case_9 k hk
  · exact case_10 k hk
