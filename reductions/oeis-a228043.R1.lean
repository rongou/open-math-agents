
import OMAStatements.S_oeis_a228043

/-!
Reduction of A228043 (irrationality of the sums of reciprocals of the rows of the Wythoff array).

Rows 1 and 5 of the Wythoff array are proved irrational here from a single classical input:

* `H1` is Andre-Jeannin's theorem (C. R. Acad. Sci. Paris 308 (1989) 539-541, quoted at A079586):
  the reciprocal Fibonacci constant `c = sum 1/F(k)` is irrational. It is not in Mathlib.

Inside this file we prove the exact rows
* row 1: `wythoff 1 k = fib (k+2)`, so its sum is `c - 1`;
* row 5 (the row of A228043 itself): `wythoff 5 k = 4 * fib (k+4)`, so its sum is
  `(c - 5/2)/4 = c/4 - 5/8` (the formula `A228043 = A079586/4 - 5/8` of Amiram Eldar, May 22 2021).

Thus irrationality of rows 1 and 5 follows from `H1`, and the remaining open part is every other row
(n >= 1, n != 1, n != 5), which is `H2`.
-/

namespace OMA.R_oeis_a228043_R1
open OMA.S_oeis_a228043

/-- Andre-Jeannin (1989): the sum of the reciprocals of the Fibonacci numbers is irrational. -/
def H1 : Prop := Irrational (∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 1) : ℝ))

/-- The open part: every row of the Wythoff array except rows 1 and 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 5 →
    Irrational (∑' k : ℕ, (1 : ℝ) / (wythoff n k : ℝ))

lemma sqrt5_gt : (11 : ℝ) / 5 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt5_lt_13 : Real.sqrt 5 < (13 : ℝ) / 5 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt5_lt_9_4 : Real.sqrt 5 < (9 : ℝ) / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma phi_eq : phi = (1 + Real.sqrt 5) / 2 := rfl

lemma phi_pos : (0 : ℝ) < phi := by
  rw [phi_eq]; positivity

lemma one_lt_phi : (1 : ℝ) < phi := by
  rw [phi_eq]; exact Real.one_lt_goldenRatio

lemma phi_lt_two : phi < 2 := by
  rw [phi_eq]; exact Real.goldenRatio_lt_two

lemma phi_sq : phi ^ 2 = phi + 1 := by
  rw [phi_eq]; exact Real.goldenRatio_sq

lemma floor_phi : ⌊phi⌋₊ = 1 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff]; rw [Nat.floor_lt phi_pos.le]; push_cast; exact phi_lt_two
  · rw [Nat.le_floor_iff phi_pos.le]; push_cast; exact le_of_lt one_lt_phi

lemma floor_phi_sq : ⌊phi ^ 2⌋₊ = 2 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff]; rw [Nat.floor_lt (by positivity)]; push_cast
    nlinarith [phi_sq, phi_lt_two]
  · rw [Nat.le_floor_iff (by positivity)]; push_cast
    nlinarith [phi_sq, one_lt_phi]

lemma floor_5phi : ⌊5 * phi⌋₊ = 8 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff]; rw [Nat.floor_lt (by nlinarith [phi_pos])]; push_cast
    rw [phi_eq]; nlinarith [sqrt5_lt_13]
  · rw [Nat.le_floor_iff (by nlinarith [phi_pos])]; push_cast
    rw [phi_eq]; nlinarith [sqrt5_gt]

lemma floor_8phi : ⌊8 * phi⌋₊ = 12 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff]; rw [Nat.floor_lt (by nlinarith [phi_pos])]; push_cast
    rw [phi_eq]; nlinarith [sqrt5_lt_9_4]
  · rw [Nat.le_floor_iff (by nlinarith [phi_pos])]; push_cast
    rw [phi_eq]; nlinarith [sqrt5_gt]

lemma floor_8phi_sq : ⌊8 * phi ^ 2⌋₊ = 20 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff]; rw [Nat.floor_lt (by positivity)]; push_cast
    rw [phi_sq, phi_eq]; nlinarith [sqrt5_lt_9_4]
  · rw [Nat.le_floor_iff (by positivity)]; push_cast
    rw [phi_sq, phi_eq]; nlinarith [sqrt5_gt]

lemma first_one : first 1 = 1 := by
  simp [first, floor_phi]

lemma second_one : second 1 = 2 := by
  simp [second, floor_phi, floor_phi_sq]

lemma first_five : first 5 = 12 := by
  simp [first, floor_5phi, floor_8phi]

lemma second_five : second 5 = 20 := by
  simp [second, floor_5phi, floor_8phi_sq]

lemma wythoff_one (k : ℕ) : wythoff 1 k = Nat.fib (k + 2) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [wythoff, first_one]
  | one => norm_num [wythoff, second_one]
  | more k ih1 ih2 =>
      rw [wythoff, ih1, ih2, show k + 1 + 2 = (k + 2) + 1 by omega,
        show k + 2 + 2 = (k + 2) + 2 by omega]
      exact Nat.fib_add_two.symm

lemma wythoff_five (k : ℕ) : wythoff 5 k = 4 * Nat.fib (k + 4) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [wythoff, first_five]
  | one => norm_num [wythoff, second_five]
  | more k ih1 ih2 =>
      rw [wythoff, ih1, ih2, show k + 1 + 4 = (k + 4) + 1 by omega,
        show k + 4 + 2 = (k + 4) + 2 by omega]
      rw [Nat.fib_add_two (n := k + 4)]
      ring

lemma summable_fib (h : H1) : Summable (fun j : ℕ => (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) := by
  by_contra hns
  have hz : (∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) = 0 :=
    tsum_eq_zero_of_not_summable hns
  have h' : Irrational (∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) := h
  rw [hz] at h'
  exact h' ⟨0, by norm_num⟩

lemma tsum_shift (h : H1) (m : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + m + 1) : ℝ))
      = (∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ))
        - ∑ i ∈ Finset.range m, (1 : ℝ) / (Nat.fib (i + 1) : ℝ) := by
  have hs := summable_fib h
  have hk := hs.sum_add_tsum_nat_add m
  have e : (∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + m + 1) : ℝ))
      = (∑' i : ℕ, (1 : ℝ) / (Nat.fib ((i + m) + 1) : ℝ)) := by
    apply tsum_congr
    intro k
    rw [show k + m + 1 = (k + m) + 1 by omega]
  rw [e]
  linarith

lemma row_one (h : H1) :
    (∑' k : ℕ, (1 : ℝ) / (wythoff 1 k : ℝ))
      = (∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) - 1 := by
  calc (∑' k : ℕ, (1 : ℝ) / (wythoff 1 k : ℝ))
      = ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 2) : ℝ) := by
        apply tsum_congr
        intro k
        rw [wythoff_one]
    _ = ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 1 + 1) : ℝ) := by
        apply tsum_congr
        intro k
        rw [show k + 1 + 1 = k + 2 by omega]
    _ = (∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ))
          - ∑ i ∈ Finset.range 1, (1 : ℝ) / (Nat.fib (i + 1) : ℝ) := tsum_shift h 1
    _ = (∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) - 1 := by
        simp [Finset.sum_range_succ, Nat.fib_one]

lemma row_five (h : H1) :
    (∑' k : ℕ, (1 : ℝ) / (wythoff 5 k : ℝ))
      = ((∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) - 5 / 2) / 4 := by
  calc (∑' k : ℕ, (1 : ℝ) / (wythoff 5 k : ℝ))
      = ∑' k : ℕ, (1 / 4 : ℝ) * ((1 : ℝ) / (Nat.fib (k + 4) : ℝ)) := by
        apply tsum_congr
        intro k
        rw [wythoff_five]
        push_cast
        field_simp
    _ = (1 / 4 : ℝ) * ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ) := tsum_mul_left
    _ = (1 / 4 : ℝ) * ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 3 + 1) : ℝ) := by
        have e : (∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ))
            = ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 3 + 1) : ℝ) := by
          apply tsum_congr
          intro k
          rw [show k + 3 + 1 = k + 4 by omega]
        rw [e]
    _ = (1 / 4 : ℝ) * ((∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ))
          - ∑ i ∈ Finset.range 3, (1 : ℝ) / (Nat.fib (i + 1) : ℝ)) := by
        rw [tsum_shift h 3]
    _ = ((∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) - 5 / 2) / 4 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]
        norm_num [Nat.fib]
        ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228043.main := by
  intro h1 h2 n hn
  by_cases h1n : n = 1
  · subst h1n
    rw [row_one h1]
    simpa using h1.sub_ratCast (1 : ℚ)
  · by_cases h5n : n = 5
    · subst h5n
      rw [row_five h1]
      have hc : Irrational ((∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)) - (5 / 2 : ℚ)) :=
        h1.sub_ratCast (5 / 2 : ℚ)
      have := hc.div_ratCast (q := (4 : ℚ)) (by norm_num)
      convert this using 1
      push_cast
      ring
    · exact h2 n hn h1n h5n

end OMA.R_oeis_a228043_R1
