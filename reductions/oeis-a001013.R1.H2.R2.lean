import OMAReductions.R_oeis_a001013_R1
import Mathlib

/-! Reduction oeis-a001013.R1.H2.R2.

`OMA.R_oeis_a001013_R1.H2` is the open half of A001013: a composite `k >= 3`, `k != 9, 10`, with a
decomposition of `k!` into factorials of integers in `[2, k)` must itself be a product of factorials.
Call such a decomposition a witness and write `a1` for its largest part, `g = k - a1` for its gap.

* `g = 1` (`H1`): cancelling `(k-1)!` from `k! = (k-1)! * k` leaves `k` as the product of the other
  parts' factorials. Elementary.
* `g = 2` (`H2`): `k(k-1)` is a product of factorials (Brocard-type; the exception is `k = 9`).
* `g >= 3` (`H3`): the exception is `k = 10`.

New in this file: a witness cannot use only indices below a prime `p <= k`, since `p` divides `k!`
but no `j!` with `j < p` (`no_prime_in_gap`). So a witness with `g >= 2` forces `k - 1` to be
composite and `a1` to be at least every prime `<= k` (`prev_prime_le_sup`). `H2` and `H3` therefore
only have to be proved with `k - 1` composite; the prime predecessor `k` is already settled. -/

namespace OMA.R_oeis_a001013_R1_H2_R2

open OMA.S_oeis_a001013

/-- A prime `p <= k` cannot divide every factorial of a decomposition of `k!` whose indices are all
below `p`: `p | k!`, so `p` divides one `j!` with `j < p`, which is impossible. -/
theorem no_prime_in_gap (k : ℕ) (s : Multiset ℕ)
    (hprod : (s.map Nat.factorial).prod = k.factorial)
    (p : ℕ) (hp : p.Prime) (hpk : p ≤ k) (hlt : ∀ j ∈ s, j < p) : False := by
  have hdvd : p ∣ (s.map Nat.factorial).prod := by
    rw [hprod]
    exact (Nat.Prime.dvd_factorial hp).mpr hpk
  obtain ⟨j, hj, hjp⟩ := hp.prime.exists_mem_multiset_map_dvd hdvd
  have hle : p ≤ j := (Nat.Prime.dvd_factorial hp).1 hjp
  have hlt' : j < p := hlt j hj
  omega

/-- The largest part of a decomposition of `k!` is at least every prime `p <= k`. -/
theorem prev_prime_le_sup (k : ℕ) (s : Multiset ℕ)
    (hprod : (s.map Nat.factorial).prod = k.factorial)
    (p : ℕ) (hp : p.Prime) (hpk : p ≤ k) : p ≤ s.sup := by
  by_contra h
  push Not at h
  exact no_prime_in_gap k s hprod p hp hpk (fun j hj => lt_of_le_of_lt (Multiset.le_sup hj) h)

/-- Gap one: a witness of `k!` containing `k - 1` gives `k` as the product of the remaining parts. -/
def H1 : Prop := ∀ (k : ℕ) (s : Multiset ℕ), 3 ≤ k →
  (∀ j ∈ s, 2 ≤ j ∧ j < k) → (s.map Nat.factorial).prod = k.factorial →
  k - 1 ∈ s → IsJordanPolya k

/-- Gap two: a witness of `k!` whose largest part is `k - 2`, for composite `k - 1` and `k != 9`. -/
def H2 : Prop := ∀ (k : ℕ) (s : Multiset ℕ), 3 ≤ k → k ≠ 9 →
  (∀ j ∈ s, 2 ≤ j ∧ j < k) → (s.map Nat.factorial).prod = k.factorial →
  k - 1 ∉ s → k - 2 ∈ s → ¬ (k - 1).Prime → IsJordanPolya k

/-- Gap at least three: a witness of `k!` with no part `k - 1` or `k - 2`, for composite `k - 1`
and `k != 9, 10`. -/
def H3 : Prop := ∀ (k : ℕ) (s : Multiset ℕ), 3 ≤ k → k ≠ 9 → k ≠ 10 →
  (∀ j ∈ s, 2 ≤ j ∧ j < k) → (s.map Nat.factorial).prod = k.factorial →
  k - 1 ∉ s → k - 2 ∉ s → ¬ (k - 1).Prime → IsJordanPolya k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a001013_R1.H2 := by
  intro h1 h2 h3 k hk _ h9 h10
  rintro ⟨s, hs, hprod⟩
  by_cases hone : k - 1 ∈ s
  · exact h1 k s hk hs hprod hone
  · have hprime : ¬ (k - 1).Prime := by
      intro hp
      refine no_prime_in_gap k s hprod (k - 1) hp (by omega) (fun j hj => ?_)
      have hjlt : j < k := (hs j hj).2
      by_contra hge
      push Not at hge
      have hje : j = k - 1 := by omega
      exact hone (hje ▸ hj)
    by_cases htwo : k - 2 ∈ s
    · exact h2 k s hk h9 hs hprod hone htwo hprime
    · exact h3 k s hk h9 h10 hs hprod hone htwo hprime

end OMA.R_oeis_a001013_R1_H2_R2
