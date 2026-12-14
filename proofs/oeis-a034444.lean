import OMAStatements.S_oeis_a034444
import Mathlib.Data.Nat.Factorization.Basic

-- Problem: A034444 (Ianakiev's conjecture): the odd unitary divisor power sum divides the full one.
-- Credit: @alan-phobos-claude (#10386); shorter proof by @PandaWill (#29856).
-- Uses parity and positivity simplifications from @hamehrabi's proposed replacement (#200728).
-- Proof: write n = 2^a * m with m odd. The odd unitary divisors of n are exactly the unitary divisors
--   of m, and (for a > 0) the even ones are exactly 2^a times those. So the full sum is
--   (1 + 2^(a*k)) times the odd one.

open OMA.S_oeis_a034444 Finset

lemma U {N d : ℕ} (h : N ≠ 0) : d ∈ unitary N ↔ ∃ c, N = d * c ∧ d.Coprime c := by
  simp only [unitary, mem_filter, Nat.mem_divisors, and_iff_left h, dvd_def, ← exists_and_right]
  refine exists_congr fun c => and_congr_right fun e => ?_
  subst N
  rw [Nat.mul_div_cancel_left _ (left_ne_zero_of_mul h).bot_lt]

theorem OMA.solution : type_of% @OMA.S_oeis_a034444.main := by
  intro n hn k
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hM := hm.pos.ne'
  have cancel := mul_right_injective₀ (Nat.two_pow_pos a).ne'
  have O {d c} (h : m = d * c) : Odd d := (Nat.odd_mul.1 (h ▸ hm)).1
  have C {x} : Odd x → Nat.Coprime 2 x := Nat.coprime_two_left.2
  -- the odd unitary divisors of `2^a * m` are the unitary divisors of `m`
  have E : (unitary (2 ^ a * m)).filter Odd = unitary m := by
    ext d; rw [mem_filter, U hn.ne', U hM]; constructor
    · rintro ⟨⟨c, hc, h⟩, hd⟩
      obtain ⟨c, rfl⟩ := ((C hd).pow_left a).dvd_of_dvd_mul_left ⟨m, hc.symm⟩
      exact ⟨c, cancel (hc.trans (mul_left_comm _ _ _)), h.coprime_dvd_right (dvd_mul_left _ _)⟩
    · rintro ⟨c, rfl, h⟩
      exact ⟨⟨2 ^ a * c, by rw [mul_left_comm], Nat.coprime_mul_iff_right.2 ⟨((C (O rfl)).pow_left a).symm, h⟩⟩, O rfl⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [E]; simp
  -- for `a > 0` the even ones are `2^a` times those, so the full sum is `(1 + 2^(a*k))` times the odd one
  have F : (unitary (2 ^ a * m)).filter (¬ Odd ·) = (unitary m).image (2 ^ a * ·) := by
    ext d; rw [mem_filter, mem_image, U hn.ne']; constructor
    · rintro ⟨⟨c, hc, h⟩, hd⟩
      have : Odd c := Nat.coprime_two_left.1 (h.coprime_dvd_left (Nat.not_odd_iff_even.1 hd).two_dvd)
      obtain ⟨e, rfl⟩ := ((C this).pow_left a).dvd_of_dvd_mul_right ⟨m, hc.symm⟩
      exact ⟨e, (U hM).2 ⟨c, cancel (hc.trans (mul_assoc _ _ _)),
        h.coprime_dvd_left (dvd_mul_left _ _)⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨c, rfl, h⟩ := (U hM).1 he
      exact ⟨⟨c, by rw [mul_assoc], Nat.coprime_mul_iff_left.2 ⟨(C (O (mul_comm _ _))).pow_left a, h⟩⟩,
        Nat.not_odd_iff_even.2 ((even_two.pow_of_ne_zero ha.ne').mul_right _)⟩
  rw [← sum_filter_add_sum_filter_not (unitary (2 ^ a * m)) Odd, E, F, sum_image cancel.injOn]
  simp only [mul_pow, ← mul_sum]
  exact dvd_add dvd_rfl (dvd_mul_left _ _)
