import OMAReductions.R_oeis_a085135_R1
import Mathlib

open OMA.S_oeis_a085135 Nat

theorem OMA.solution : OMA.R_oeis_a085135_R1.H1 := by
  intro n hn hrot hnt
  obtain ⟨L, a, h⟩ := (digits 10 n).eq_nil_or_concat.resolve_left (digits_ne_nil_iff_ne_zero.2 hn.ne')
  have ha : a ≠ 0 := by simpa [h] using getLast_digit_ne_zero 10 hn.ne'
  have ha10 : a < 10 := digits_lt_base (b := 10) (m := n) (by norm_num) (by simp [h])
  have hn' : n = ofDigits 10 L + 10^L.length * a := by
    conv_lhs => rw [← ofDigits_digits 10 n, h]
    simp [ofDigits_append]
  have : ofDigits 10 L ≠ 0 := fun h0 => hnt ⟨a, L.length, by omega, by omega, by rw [hn', h0]; ring⟩
  have hy := hrot L.length
  simp only [h, List.concat_eq_append, List.rotate_append_length_eq] at hy
  refine ⟨a, by simp; omega, by simpa [ofDigits_digits] using hrot 0, _, 10^(L.length+1), hy, ⟨by positivity, fun p hp hd => ?_⟩, by simp [ofDigits]; omega, one_lt_pow (by omega) (by norm_num), by simp [ofDigits, hn']; ring⟩
  have := le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hd)
  interval_cases p <;> norm_num at *
