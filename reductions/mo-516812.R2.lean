-- Citation: reused small-base witness block (2≤b≤18) from reductions/mo-516812.R1.lean.
-- Credit: @MBimrose
import OMAStatements.S_mo_516812

/-!
# Reduction R2 of mo-516812: even-length witnesses only

The problem asks, for every base `b ≥ 2`, for a *composite* repunit `R n b` and an internal
position `1 ≤ k ≤ n - 2` such that the deletion `R n b - b ^ k` is prime.

This reduction removes the compositeness side condition and the odd lengths from the problem,
and splits the remaining question into its two structurally different base regimes.

Key fact (`even_length_not_prime`): a repunit of *even* length `n ≥ 4` is always composite,
because `R (2 * m) b = R m b * (b ^ m + 1)` and both factors are `> 1`.  So a prime deletion at
even length already produces a witness of the original problem for that base: the repunit is
composite without being asked to be, and `1 < R n b` is automatic for `n ≥ 3`, `b ≥ 2`.

The finite part `2 ≤ b ≤ 18` is settled by explicit witnesses (`small_bases`), so what remains is

* `H1`: every even base `b ≥ 19` has a prime deletion at an even length `n ≥ 4`, and
* `H2`: every odd base `b ≥ 19` has one.

Each is a proper sub-case of the original statement (one parity class of bases), and in each the
length `n` is additionally restricted to even values, where the repunit's compositeness is free.
For an odd base an even length makes `R n b` even, so no prime-repunit pair can occur there at
all (compare reduction R1's `simultaneous_prime_forces_base_exponent`).

Source: https://mathoverflow.net/questions/516812
-/

open Finset
open OMA.S_mo_516812

namespace OMA.NearRepunitR2

/-- `R (m + m) b = R m b * (b ^ m + 1)`: the doubling identity for repunits. -/
theorem R_two_mul (b m : ℕ) : R (m + m) b = R m b * (b ^ m + 1) := by
  unfold R
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range m, b ^ (m + x) = b ^ m * ∑ x ∈ Finset.range m, b ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_add]
  rw [h, mul_add, mul_one]
  ring

/-- A repunit of length `n ≥ 2` over a base `b ≥ 2` exceeds `1`. -/
theorem one_lt_R (b n : ℕ) (hb : 2 ≤ b) (hn : 2 ≤ n) : 1 < R n b := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ ↦ Nat.zero_le (b ^ i)) (f := fun i ↦ b ^ i)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at h
  simp only [pow_zero, pow_one] at h
  unfold R
  omega

/-- A repunit of even length `n ≥ 4` is composite. -/
theorem even_length_not_prime (b n : ℕ) (hb : 2 ≤ b) (hev : Even n) (hn : 4 ≤ n) :
    ¬ (R n b).Prime := by
  obtain ⟨m, rfl⟩ := hev
  have hm : 2 ≤ m := by omega
  have hid : R (m + m) b = R m b * (b ^ m + 1) := R_two_mul b m
  have hone_lt : 1 < R m b := one_lt_R b m hb hm
  have hone : 1 < b ^ m + 1 := by
    have : 0 < b ^ m := pow_pos (by omega) m
    omega
  have hlt : R m b < R (m + m) b := by
    rw [hid]
    exact lt_mul_of_one_lt_right (by omega) hone
  exact Nat.not_prime_of_dvd_of_lt ⟨b ^ m + 1, hid⟩ (by omega) hlt

/-- Explicit witnesses for the bases `2 ≤ b ≤ 18`: a composite repunit and an internal deletion
that is prime. -/
theorem small_bases (b : ℕ) (hb : 2 ≤ b) (hB : b ≤ 18) :
    ∃ n k : ℕ, 3 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧
      1 < R n b ∧ ¬ (R n b).Prime ∧ (R n b - b ^ k).Prime := by
  interval_cases b
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨3, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 2, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨6, 2, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨3, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨6, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨5, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 2, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨3, 1, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 2, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩
  · exact ⟨4, 2, by decide, by decide, by decide, by norm_num [R, Finset.sum_range_succ],
      by norm_num [R, Finset.sum_range_succ], by norm_num [R, Finset.sum_range_succ]⟩

end OMA.NearRepunitR2

open OMA.S_mo_516812
open OMA.NearRepunitR2

namespace OMA.R_mo_516812_R2

/-- Every even base `b ≥ 19` has a prime after deleting one internal digit `b ^ k`
(`1 ≤ k ≤ n - 2`) from a repunit of even length `n ≥ 4`.  The repunit's compositeness is then
automatic (`even_length_not_prime`), so this asks for strictly less than the original problem. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Even b → ∃ n k : ℕ,
    4 ≤ n ∧ Even n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- Every odd base `b ≥ 19` has a prime after deleting one internal digit `b ^ k` from a repunit
of even length `n ≥ 4`.  There the repunit is even, hence composite, and no prime repunit can
occur at all. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → ∃ n k : ℕ,
    4 ≤ n ∧ Even n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- The two even-length questions together settle the problem. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_516812.main := by
  intro h1 h2 b hb
  by_cases hB : b ≤ 18
  · exact small_bases b hb hB
  have h19 : 19 ≤ b := by omega
  obtain ⟨n, k, hn4, hnev, hk1, hk2, hP⟩ :=
    if hbE : Even b then h1 b h19 hbE else h2 b h19 (Nat.not_even_iff_odd.mp hbE)
  exact ⟨n, k, by omega, hk1, by omega, one_lt_R b n hb (by omega),
    even_length_not_prime b n hb hnev hn4, hP⟩

end OMA.R_mo_516812_R2
