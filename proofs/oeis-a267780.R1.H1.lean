import OMAReductions.R_oeis_a267780_R1
import Mathlib

-- Step oeis-a267780.R1.H1: hypothesis H1 of reduction oeis-a267780.R1.
-- The body below is the merged root proof proofs/oeis-a267780.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a267780_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
open OMA.S_oeis_a267780 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ i ≠ t - 2 ∧ i ≠ t - 1) ∨
    (t % 2 = 1 ∧ i ≠ t - 1)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 211 l c r = (l && !(!c && r) || !l && !c) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma G (m : ℕ) : ∑ k ∈ range (m + 1), (2 : ℤ) ^ (m - k) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]
    ring

lemma K (n : ℕ) (hn : 0 < n) : (a n : ℤ) = 2 * 4 ^ n - 5 - 2 * (-1) ^ n := by
  unfold a
  push_cast
  simp_all [S]
  have hp : ((-1 : ℤ) ^ n = 1 ∧ n % 2 = 0) ∨ ((-1 : ℤ) ^ n = -1 ∧ n % 2 = 1) := by
    rcases Nat.even_or_odd n with h | h
    · exact .inl ⟨h.neg_one_pow, Nat.even_iff.mp h⟩
    · exact .inr ⟨h.neg_one_pow, Nat.odd_iff.mp h⟩
  rw [sum_congr rfl fun k hk => show (if _ then (2 : ℤ) ^ (2 * n - k) else 0) = 2 ^ (2 * n - k) -
      (if k = 2 * n - 1 then 2 else 0) - (if k = 2 * n - 2 then 2 + 2 * (-1) ^ n else 0) by
      rw [mem_range] at hk
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;>
        first | omega | (rw [show 2 * n - k = 1 by omega]; norm_num) | (rw [show 2 * n - k = 2 by omega]; norm_num) | ring,
    sum_sub_distrib, sum_sub_distrib, G, sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_range]; omega),
    if_pos (by rw [mem_range]; omega), pow_succ, pow_mul]
  ring_nf

lemma R (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 4 * a (n - 1) + a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := K (m + 4) (by omega); have := K (m + 3) (by omega); have := K (m + 2) (by omega)
  have := K (m + 1) (by omega)
  show (a (m + 4) : ℤ) = 4 * a (m + 3) + a (m + 2) - 4 * a (m + 1)
  simp only [pow_add] at *
  push_cast at *
  linarith

theorem OMA.root : type_of% @OMA.S_oeis_a267780.main := by
  refine ⟨R, ?_⟩
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 4 * X)) = F - (4 : ℤ) • (F * X ^ 1) - F * X ^ 2 +
      (4 : ℤ) • (F * X ^ 3) by simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + X + 4 * X ^ 2 + 24 * X ^ 3 : ℤ⟦X⟧) = X ^ 0 + X ^ 1 + (4 : ℤ) • X ^ 2 + (24 : ℤ) • X ^ 3 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith


/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a267780_R1.H1 := OMA.root.1
