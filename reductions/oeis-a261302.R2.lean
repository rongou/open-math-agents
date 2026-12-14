import OMAStatements.S_oeis_a261302

/-!
# A261302, reduction R2: zeros split by how they arise

`a (n+1) = 0` can only happen when `a n = gcd (a n) (2n+1)`, i.e. when `a n` divides `2n+1`.
Writing `m = n - 1`, every zero at index `m + 1` therefore comes from a pre-zero value `a m > 0`
with `a m ∣ 2m + 1`, and there are exactly two mechanisms:

* a descent step with `a m = 1` (unit gcd), leaving `2m + 3` to be prime: `H1`;
* a full jump, where `a m > 1` divides `2m + 1`. `H2` (the same statement as step H2 of R1)
  asserts that this never happens.

The finite range `n ≤ 101` is proved here by computation, so only the two mechanisms remain.
-/

namespace OMA.R_oeis_a261302_R2

open OMA.S_oeis_a261302 (a)

/-- A zero reached at the end of a unit-gcd descent starts from `a n = 1`
and forces `2n + 3` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → a n = 1 → (2 * n + 3).Prime

/-- A positive value larger than one never divides the candidate: no full jump. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 1 < a n → ¬ a n ∣ (2 * n + 1)

theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) =
      Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2 * n + 1) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem eq_gcd_of_zero (j : ℕ) (hj : 1 ≤ j) (hz : a (j + 1) = 0) :
    a j = Nat.gcd (a j) (2 * j + 1) := by
  have h := recurrence j hj
  rw [h] at hz
  have h0 : (a j : ℤ) - (Nat.gcd (a j) (2 * j + 1) : ℤ) = 0 :=
    Int.natAbs_eq_zero.mp hz
  have h1 : (a j : ℤ) = (Nat.gcd (a j) (2 * j + 1) : ℤ) := sub_eq_zero.mp h0
  exact_mod_cast h1

theorem prev_positive_dvd (j : ℕ) (hj : 1 ≤ j) (hz : a (j + 1) = 0) :
    0 < a j ∧ a j ∣ 2 * j + 1 := by
  have he := eq_gcd_of_zero j hj hz
  constructor
  · by_contra h
    have h0 : a j = 0 := by omega
    rw [h0] at he
    have hg : Nat.gcd 0 (2 * j + 1) = 2 * j + 1 := Nat.gcd_zero_left _
    rw [hg] at he
    omega
  · rw [he]
    exact Nat.gcd_dvd_right _ _

/-- The target on the finite range `n ≤ 101`, by computation. -/
theorem base (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 101) :
    a k = 0 → (2 * k + 1).Prime := by
  interval_cases k <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261302.main := by
  intro h1 h2 k hk hz
  by_cases hN : k ≤ 101
  · exact base k hk hN hz
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : 100 < j := by omega
    obtain ⟨hpos, hdvd⟩ := prev_positive_dvd j (by omega) hz
    have hD : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [hD]
    by_cases ha1 : a j = 1
    · exact h1 j hj ha1
    · have hlt : 1 < a j := by omega
      exact False.elim (absurd hdvd (h2 j hj hlt))

end OMA.R_oeis_a261302_R2
