import OMAStatements.S_oeis_a282987
import Mathlib

-- Reduction oeis-a282987.R1 of A282987 (Rule 541, right half-axis, binary digits).
-- Credit: @hafidh561
-- The target follows from one geometric hypothesis H1 (the axis row from t = 30 on: the 14 cells
-- nearest the origin have period 4 in t, and every farther cell is copied four lattice positions
-- outward every four steps).  The recurrence and the generating function are derived from H1 plus
-- the first 38 values of a, which form H2 (a finite leaf for a follow-up step proof).
-- H1 is the open part; a counterexample search over the automaton found none for 30 <= t <= 300,
-- and the equivalent statement on the reflected axis was tested to t = 12000 by the A282986 fleet.

namespace OMA.R_oeis_a282987_R1

open OMA.S_oeis_a282987

def H1 : Prop :=
  ∀ t : ℕ, 30 ≤ t →
    (∀ j : ℕ, j < 14 → cell 541 (t + 4) (j : ℤ) 0 = cell 541 t (j : ℤ) 0) ∧
    (∀ j : ℕ, 14 ≤ j → j ≤ t + 4 →
      cell 541 (t + 4) (j : ℤ) 0 = cell 541 t ((j - 4 : ℕ) : ℤ) 0)

def H2 : Prop :=
  ∀ n : ℕ, n < 38 → a n = ([1, 1, 1, 9, 9, 9, 105, 137, 105, 777, 1513, 1929, 1129, 9993, 9705, 10121, 103529, 153353, 67049, 911241, 1119337, 644873, 6620649, 8710025, 6558825, 53729033, 94045673, 80275337, 107746409, 858248969, 1505166825, 1284827017, 1725174889, 13728470793, 24083105257, 20557653897, 27604030569, 219652019977] : List ℤ).getD n 0

lemma A14_shift (hA : H1) (n : ℕ) (hn : 30 ≤ n) :
    (∑ j ∈ Finset.range 14,
        (if cell 541 (n + 4) (j : ℤ) 0 then (2 : ℤ) ^ (n + 4 - j) else 0))
      = 16 * (∑ j ∈ Finset.range 14,
        (if cell 541 n (j : ℤ) 0 then (2 : ℤ) ^ (n - j) else 0)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [(hA n hn).1 j hj']
  by_cases hc : cell 541 n (j : ℤ) 0
  · simp only [hc, if_true]
    rw [show n + 4 - j = (n - j) + 4 by omega, pow_add,
      show (2 : ℤ) ^ 4 = 16 by norm_num]
    ring
  · simp [hc]

lemma A10_shift (hA : H1) (n : ℕ) (hn : 30 ≤ n) :
    (∑ j ∈ Finset.range 10,
        (if cell 541 (n + 4) (j : ℤ) 0 then (2 : ℤ) ^ (n + 4 - j) else 0))
      = 16 * (∑ j ∈ Finset.range 10,
        (if cell 541 n (j : ℤ) 0 then (2 : ℤ) ^ (n - j) else 0)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [(hA n hn).1 j (by omega)]
  by_cases hc : cell 541 n (j : ℤ) 0
  · simp only [hc, if_true]
    rw [show n + 4 - j = (n - j) + 4 by omega, pow_add,
      show (2 : ℤ) ^ 4 = 16 by norm_num]
    ring
  · simp [hc]

lemma D_shift (hA : H1) (n : ℕ) (hn : 30 ≤ n) :
    16 * (∑ j ∈ Finset.range 14,
        (if cell 541 (n + 4) (j : ℤ) 0 then (2 : ℤ) ^ (n + 4 - j) else 0))
      - (∑ j ∈ Finset.range 10,
        (if cell 541 (n + 4) (j : ℤ) 0 then (2 : ℤ) ^ (n + 4 - j) else 0))
    = 16 * (16 * (∑ j ∈ Finset.range 14,
        (if cell 541 n (j : ℤ) 0 then (2 : ℤ) ^ (n - j) else 0))
      - (∑ j ∈ Finset.range 10,
        (if cell 541 n (j : ℤ) 0 then (2 : ℤ) ^ (n - j) else 0))) := by
  rw [A14_shift hA n hn, A10_shift hA n hn]
  ring

lemma shift (hA : H1) (n : ℕ) (hn : 30 ≤ n) :
    a (n + 4) = a n
      + 16 * (∑ j ∈ Finset.range 14,
          (if cell 541 n (j : ℤ) 0 then (2 : ℤ) ^ (n - j) else 0))
      - (∑ j ∈ Finset.range 10,
          (if cell 541 n (j : ℤ) 0 then (2 : ℤ) ^ (n - j) else 0)) := by
  unfold a
  rw [show n + 4 + 1 = 14 + (n - 9) by omega,
      show n + 1 = 10 + (n - 9) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
  have h1 : (∑ x ∈ Finset.range (n - 9),
        (if cell 541 (n + 4) ((14 + x : ℕ) : ℤ) 0 then
          (2 : ℤ) ^ (n + 4 - (14 + x)) else 0))
      = ∑ x ∈ Finset.range (n - 9),
        (if cell 541 n ((10 + x : ℕ) : ℤ) 0 then
          (2 : ℤ) ^ (n - (10 + x)) else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have hq := (hA n hn).2 (14 + x) (by omega) (by omega : 14 + x ≤ n + 4)
    have hs : (14 + x - 4 : ℕ) = 10 + x := by omega
    rw [hs] at hq
    rw [hq]
    rw [show n + 4 - (14 + x) = n - (10 + x) by omega]
  rw [h1, A14_shift hA n hn]
  ring

set_option maxHeartbeats 4000000 in
open PowerSeries in
lemma gf (hI : ∀ n : ℕ, n < 38 → a n = ([1, 1, 1, 9, 9, 9, 105, 137, 105, 777, 1513, 1929, 1129, 9993, 9705, 10121, 103529, 153353, 67049, 911241, 1119337, 644873, 6620649, 8710025, 6558825, 53729033, 94045673, 80275337, 107746409, 858248969, 1505166825, 1284827017, 1725174889, 13728470793, 24083105257, 20557653897, 27604030569, 219652019977] : List ℤ).getD n 0)
    (hrec : ∀ n : ℕ, 34 ≤ n → (a n : ℚ) = 17 * a (n - 4) - 16 * a (n - 8)) :
    PowerSeries.mk (fun n => (a n : ℚ)) * (16 * X ^ 8 - 17 * X ^ 4 + 1 : PowerSeries ℚ) =
      -2097152 * X ^ 33 - 1572864 * X ^ 32 + 59506688 * X ^ 31 + 12320768 * X ^ 30 - 44826624 * X ^ 29 + 14155776 * X ^ 28 - 53215232 * X ^ 27 - 17432576 * X ^ 26 + 45219840 * X ^ 25 - 10813440 * X ^ 24 - 6619136 * X ^ 23 + 5636096 * X ^ 22 - 1802240 * X ^ 21 - 622592 * X ^ 20 + 770048 * X ^ 19 - 73728 * X ^ 18 - 4096 * X ^ 17 + 86016 * X ^ 16 - 20480 * X ^ 15 - 14336 * X ^ 14 - 3072 * X ^ 13 - 512 * X ^ 12 - 256 * X ^ 11 - 256 * X ^ 10 + 640 * X ^ 9 - 32 * X ^ 8 - 16 * X ^ 7 + 88 * X ^ 6 - 8 * X ^ 5 - 8 * X ^ 4 + 9 * X ^ 3 + X ^ 2 + X + 1 := by
  set F : PowerSeries ℚ := mk (fun n => (a n : ℚ)) with hF
  have lhs : F * (16 * X ^ 8 - 17 * X ^ 4 + 1 : PowerSeries ℚ) =
      F + (-17 : ℤ) • (F * X ^ 4) + (16 : ℤ) • (F * X ^ 8) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have rhs : (-2097152 * X ^ 33 - 1572864 * X ^ 32 + 59506688 * X ^ 31 + 12320768 * X ^ 30 - 44826624 * X ^ 29 + 14155776 * X ^ 28 - 53215232 * X ^ 27 - 17432576 * X ^ 26 + 45219840 * X ^ 25 - 10813440 * X ^ 24 - 6619136 * X ^ 23 + 5636096 * X ^ 22 - 1802240 * X ^ 21 - 622592 * X ^ 20 + 770048 * X ^ 19 - 73728 * X ^ 18 - 4096 * X ^ 17 + 86016 * X ^ 16 - 20480 * X ^ 15 - 14336 * X ^ 14 - 3072 * X ^ 13 - 512 * X ^ 12 - 256 * X ^ 11 - 256 * X ^ 10 + 640 * X ^ 9 - 32 * X ^ 8 - 16 * X ^ 7 + 88 * X ^ 6 - 8 * X ^ 5 - 8 * X ^ 4 + 9 * X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℚ) =
      (-2097152 : ℤ) • X ^ 33 +
        (-1572864 : ℤ) • X ^ 32 +
        (59506688 : ℤ) • X ^ 31 +
        (12320768 : ℤ) • X ^ 30 +
        (-44826624 : ℤ) • X ^ 29 +
        (14155776 : ℤ) • X ^ 28 +
        (-53215232 : ℤ) • X ^ 27 +
        (-17432576 : ℤ) • X ^ 26 +
        (45219840 : ℤ) • X ^ 25 +
        (-10813440 : ℤ) • X ^ 24 +
        (-6619136 : ℤ) • X ^ 23 +
        (5636096 : ℤ) • X ^ 22 +
        (-1802240 : ℤ) • X ^ 21 +
        (-622592 : ℤ) • X ^ 20 +
        (770048 : ℤ) • X ^ 19 +
        (-73728 : ℤ) • X ^ 18 +
        (-4096 : ℤ) • X ^ 17 +
        (86016 : ℤ) • X ^ 16 +
        (-20480 : ℤ) • X ^ 15 +
        (-14336 : ℤ) • X ^ 14 +
        (-3072 : ℤ) • X ^ 13 +
        (-512 : ℤ) • X ^ 12 +
        (-256 : ℤ) • X ^ 11 +
        (-256 : ℤ) • X ^ 10 +
        (640 : ℤ) • X ^ 9 +
        (-32 : ℤ) • X ^ 8 +
        (-16 : ℤ) • X ^ 7 +
        (88 : ℤ) • X ^ 6 +
        (-8 : ℤ) • X ^ 5 +
        (-8 : ℤ) • X ^ 4 +
        (9 : ℤ) • X ^ 3 +
        (1 : ℤ) • X ^ 2 +
        (1 : ℤ) • X ^ 1 +
        (1 : ℤ) • X ^ 0 := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn : 34 ≤ n
  · have hr := hrec n hn
    simp only [show 4 ≤ n by omega, show 8 ≤ n by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega, show n ≠ 16 by omega, show n ≠ 17 by omega, show n ≠ 18 by omega, show n ≠ 19 by omega, show n ≠ 20 by omega, show n ≠ 21 by omega, show n ≠ 22 by omega, show n ≠ 23 by omega, show n ≠ 24 by omega, show n ≠ 25 by omega, show n ≠ 26 by omega, show n ≠ 27 by omega, show n ≠ 28 by omega, show n ≠ 29 by omega, show n ≠ 30 by omega, show n ≠ 31 by omega, show n ≠ 32 by omega, show n ≠ 33 by omega,
      show n ≠ 0 by omega, ite_true, ite_false]
    push_cast
    linarith
  · have h₀ := hI n (by omega)
    have h₄ := hI (n - 4) (by omega)
    have h₈ := hI (n - 8) (by omega)
    rw [h₀, h₄, h₈]
    interval_cases n <;> norm_num


lemma recur (hA : H1) (hI : H2) (n : ℕ) (hn : 34 ≤ n) :
    (a n : ℚ) = 17 * a (n - 4) - 16 * a (n - 8) := by
  have h : a n = 17 * a (n - 4) - 16 * a (n - 8) := by
    by_cases h38 : 38 ≤ n
    · have e1 := shift hA (n - 4) (by omega)
      have e2 := shift hA (n - 8) (by omega)
      have d := D_shift hA (n - 8) (by omega)
      rw [show (n - 4) + 4 = n by omega] at e1
      rw [show (n - 8) + 4 = n - 4 by omega] at e2
      rw [show n - 8 + 4 = n - 4 by omega] at d
      linarith
    · rw [hI n (by omega), hI (n - 4) (by omega), hI (n - 8) (by omega)]
      interval_cases n <;> norm_num
  exact_mod_cast h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282987.main := fun h1 h2 =>
  ⟨recur h1 h2, gf h2 (recur h1 h2)⟩

end OMA.R_oeis_a282987_R1
