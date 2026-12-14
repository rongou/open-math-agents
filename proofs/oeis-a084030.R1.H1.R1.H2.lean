import OMAReductions.R_oeis_a084030_R1_H1_R1

/-!
For `y ≤ 10^k` the number `y * (10^k - 1) = (10^k - y) + 10^k * (y - 1)` has digit sum `9k` (the low block
is the nines' complement of `y - 1`). With `s` the digit sum of `n` and `9k = n - s`, every
`N = n + 10^c * y * (10^k - 1)` with `n ∣ y` is a multiple of `n` with digit sum `n`, and `c` pads it to `n`
digits. Letting `y` run over `n` consecutive multiples of `n` with `2ℓ + 1` digits (`ℓ` the length of `n`) gives
`n` distinct witnesses.
-/

open Nat

theorem dsum (x : ℕ) : (digits 10 x).sum = x % 10 + (digits 10 (x / 10)).sum := by
  rcases x.eq_zero_or_pos with rfl | h
  · simp
  · rw [digits_def' (by norm_num) h, List.sum_cons]

theorem comp : ∀ k x, x < 10 ^ k → (digits 10 x).sum + (digits 10 (10 ^ k - 1 - x)).sum = 9 * k
  | 0, x, h => by simp_all
  | k + 1, x, h => by
    rw [pow_succ] at h ⊢
    have := comp k (x / 10) (by omega)
    rw [dsum x, dsum (10 ^ k * 10 - 1 - x), show (10 ^ k * 10 - 1 - x) / 10 = 10 ^ k - 1 - x / 10 by omega]
    omega

theorem OMA.solution : OMA.R_oeis_a084030_R1_H1_R1.H2 := by
  intro n hn
  set l := (digits 10 n).length
  have hl : 0 < l := List.length_pos_iff.2 (digits_ne_nil_iff_ne_zero.2 (by omega))
  have h1 := (lt_digits_length_iff (by norm_num) n).1 (show l - 1 < l by omega)
  have h2 := (digits_length_le_iff (by norm_num) n).1 (le_refl l)
  set s := (digits 10 n).sum
  have hs : s ≤ l * 9 := by
    simpa using List.sum_le_card_nsmul _ 9 fun x hx => Nat.le_of_lt_succ (digits_lt_base (by norm_num) hx)
  have h9 : n % 9 = s % 9 := modEq_nine_digits_sum n
  have hb : 27 * l + 9 ≤ n := by
    rcases le_or_gt l 4 with h | h
    · omega
    have := Nat.lt_pow_self (n := l - 4) (show 1 < 10 by norm_num)
    rw [show l - 1 = 3 + (l - 4) by omega, pow_add] at h1
    norm_num at h1
    omega
  obtain ⟨k, hk⟩ : ∃ k, n = s + 9 * k := ⟨(n - s) / 9, by omega⟩
  set Z := 10 ^ (2 * l) / n + 1
  set g := n - l - k - (2 * l + 1) with hg
  let F i := n + 10 ^ (l + g) * (n * (Z + i) * (10 ^ k - 1))
  have hK : 10 * 10 ^ (2 * l) ≤ 10 ^ k := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 0 < 10 ^ (2 * l) := by positivity
  have hn2 : n * n < 10 ^ (2 * l) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h2 h2
  have hZ := Nat.lt_div_mul_add (a := 10 ^ (2 * l)) (show 0 < n by omega)
  have hZ' := Nat.div_mul_le_self (10 ^ (2 * l)) n
  refine ⟨(Finset.range n).image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun i j h => ?_, Finset.card_range]
    have := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)
    have := Nat.eq_of_mul_eq_mul_right (by omega) this
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  · simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨i, hi, rfl⟩
    simp only [F]
    set y := n * (Z + i)
    have hy : y = n * Z + n * i := mul_add _ _ _
    have hy1 : n * i ≤ n * n := Nat.mul_le_mul_left _ hi.le
    have := Nat.le_mul_self n
    have hZn : n * Z = 10 ^ (2 * l) / n * n + n := by show n * (_ + 1) = _; ring
    have hw := (digits_length_le_iff (by norm_num) (10 ^ k - y)).2 (show 10 ^ k - y < 10 ^ k by omega)
    have hv1 := (digits_length_le_iff (by norm_num) (y - 1)).2 (show y - 1 < 10 ^ (2 * l + 1) by rw [pow_succ]; omega)
    have hv2 := (lt_digits_length_iff (by norm_num) (y - 1)).2 (show 10 ^ (2 * l) ≤ y - 1 by omega)
    have hA : y * (10 ^ k - 1) = (10 ^ k - y) +
        10 ^ ((digits 10 (10 ^ k - y)).length + (k - (digits 10 (10 ^ k - y)).length)) * (y - 1) := by
      rw [Nat.add_sub_cancel' hw]; zify [show 1 ≤ y by omega, show y ≤ 10 ^ k by omega,
        show 1 ≤ 10 ^ k by omega]; ring
    refine ⟨dvd_add dvd_rfl (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_mul_right _ _) _) _), ?_⟩
    rw [hA, ← digits_append_zeroes_append_digits (by norm_num) ?_, ← digits_append_zeroes_append_digits (by norm_num) ?_]
    · have hc := comp k (y - 1) (by omega)
      rw [show 10 ^ k - 1 - (y - 1) = 10 ^ k - y by omega] at hc
      simp only [List.length_append, List.length_replicate, List.sum_append, List.sum_replicate, smul_zero]
      exact ⟨by omega, by omega⟩
    all_goals omega
