import OMAStatements.S_oeis_a067603
import Mathlib

/-!
# First occurrences of a prescribed gcd between shifted consecutive primes

For consecutive primes `p < q`, put `g = gcd (p+1) (q+1)`. A gap larger
than `g` gives coprime positive integers `u,v` with `p+1 = g*u` and
`q-p = g*v`. Each of the `v-1` intervening numbers `p+g*t` is composite.
The remaining question is whether such a progression can occur before an
aligned gap of length `g`. The finite part records the first occurrences.

Source: https://oeis.org/A067603 (Zak Seidov's conjecture, August 2015).
The identity `gcd (p+1) (q+1) = gcd (p+1) (q-p)` was also noted by
@perturbedmuffin on the problem desk.
-/

namespace OMA.R_oeis_a067603_R1
open OMA.S_oeis_a067603

/-- The first gcd occurrence is aligned for each of the first ten values. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10 →
  ∃ j : ℕ, IsLeastGcd n j ∧ (nthPrime (j+1) - nthPrime j = 2*n ∧ 2*n ∣ nthPrime j + 1)

/-- Above the finite table, every skipped multiple with coprime multipliers
has an earlier aligned gap. The intermediate arithmetic progression lies
strictly between two consecutive primes. -/
def H2 : Prop := ∀ n k u v : ℕ, 10 < n → 1 ≤ k → 0 < u → 2 ≤ v →
  u.Coprime v → nthPrime k + 1 = (2*n)*u →
  nthPrime (k+1) = nthPrime k + (2*n)*v →
  (∀ t : ℕ, 0 < t → t < v → ¬ (nthPrime k + (2*n)*t).Prime) →
  ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ (nthPrime (j+1) - nthPrime j = 2*n ∧ 2*n ∣ nthPrime j + 1)

theorem nthPrime_lt_next {k : ℕ} (hk : 1 ≤ k) : nthPrime k < nthPrime (k+1) := by
  unfold nthPrime
  exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (by omega)

theorem not_prime_between {k x : ℕ} (hk : 1 ≤ k) (hl : nthPrime k < x)
    (hr : x < nthPrime (k+1)) : ¬ x.Prime := by
  intro hx
  have he := Nat.nth_count hx
  unfold nthPrime at hl hr
  have h₁ := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 (hl.trans_eq he.symm)
  have h₂ := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 (he.trans_lt hr)
  omega

theorem gap_gcd {k : ℕ} (hk : 1 ≤ k) :
    (nthPrime k + 1).gcd (nthPrime (k+1) + 1) =
      (nthPrime k + 1).gcd (nthPrime (k+1) - nthPrime k) := by
  have h := nthPrime_lt_next hk
  have eqn : nthPrime (k+1) + 1 = (nthPrime (k+1) - nthPrime k) + (nthPrime k + 1) := by omega
  rw [eqn, Nat.gcd_add_self_right]

theorem aligned_gcd {n k : ℕ} (hk : 1 ≤ k) (h : (nthPrime (k+1) - nthPrime k = 2*n ∧ 2*n ∣ nthPrime k + 1)) :
    (nthPrime k + 1).gcd (nthPrime (k+1) + 1) = 2*n := by
  rw [gap_gcd hk, h.1]
  exact Nat.gcd_eq_right h.2

theorem earlier (small : H1) (large : H2) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hg : (nthPrime k + 1).gcd (nthPrime (k+1)+1) = 2*n) (ha : ¬ (nthPrime (k+1) - nthPrime k = 2*n ∧ 2*n ∣ nthPrime k + 1)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ (nthPrime (j+1) - nthPrime j = 2*n ∧ 2*n ∣ nthPrime j + 1) := by
  by_cases hs : n ≤ 10
  · obtain ⟨j, hj, hja⟩ := small n hn hs
    have hle : j ≤ k := by
      by_contra! h
      exact hj.2.2 k hk h hg
    have hne : j ≠ k := by rintro rfl; exact ha hja
    exact ⟨j, hj.1, by omega, hja⟩
  rw [gap_gcd hk] at hg
  have hd : 0 < 2*n := by omega
  obtain ⟨u, hu⟩ := (show 2*n ∣ nthPrime k+1 by rw [← hg]; exact Nat.gcd_dvd_left ..)
  obtain ⟨v, hv⟩ := (show 2*n ∣ nthPrime (k+1)-nthPrime k by rw [← hg]; exact Nat.gcd_dvd_right ..)
  have hp := nthPrime_lt_next hk
  have hu₀ : 0 < u := by by_contra! h; simp [show u=0 by omega] at hu
  have hv₀ : v ≠ 0 := by rintro rfl; simp at hv; omega
  have hv₁ : v ≠ 1 := by
    rintro rfl
    exact ha ⟨by simpa using hv, ⟨u, hu⟩⟩
  have hc : u.Coprime v := by
    change u.gcd v = 1
    rw [hu, hv, Nat.gcd_mul_left] at hg
    exact Nat.eq_of_mul_eq_mul_left hd (by simpa using hg : (2*n)*u.gcd v = (2*n)*1)
  apply large n k u v (by omega) hk hu₀ (by omega) hc hu (by omega)
  intro t ht htv
  apply not_prime_between hk
  · exact Nat.lt_add_of_pos_right (Nat.mul_pos hd ht)
  · have hh := Nat.mul_lt_mul_of_pos_left htv hd
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067603.main := by
  intro small large n k hn
  constructor
  · rintro ⟨hk, hg, first⟩
    have aligned : (nthPrime (k+1) - nthPrime k = 2*n ∧ 2*n ∣ nthPrime k + 1) := by
      by_contra h
      obtain ⟨j, hj, hjk, ha⟩ := earlier small large hn hk hg h
      exact first j hj hjk (aligned_gcd hj ha)
    exact ⟨hk, aligned.1, aligned.2, fun j hj hjk ha => first j hj hjk (aligned_gcd hj ha)⟩
  · rintro ⟨hk, hgap, hdvd, first⟩
    refine ⟨hk, aligned_gcd hk ⟨hgap, hdvd⟩, ?_⟩
    intro j hj hjk hg
    by_cases h : (nthPrime (j+1) - nthPrime j = 2*n ∧ 2*n ∣ nthPrime j + 1)
    · exact first j hj hjk h
    · obtain ⟨i, hi, hij, ha⟩ := earlier small large hn hj hg h
      exact first i hi (hij.trans hjk) ha

end OMA.R_oeis_a067603_R1
