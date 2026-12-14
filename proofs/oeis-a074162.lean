import OMAStatements.S_oeis_a074162

/-!
Original proof: @agchua (PR #23177), subsequently shortened by @colorcatalyst (PR #65028) and @marbin2050.
Shorter proof: write m = r + 10^6 q with r = m mod 10^6 = 15625 j (j < 64). Kernel `decide` checks that every
nonzero such r has a forbidden digit; if q > 0, Mathlib's `Nat.digits_append_zeroes_append_digits` shows the
digits of m are those of r, then zero padding, then those of q (so r = 0 forces a forbidden digit 0).
-/

open OMA.S_oeis_a074162 in
theorem OMA.solution : type_of% @OMA.S_oeis_a074162.main := by
  intro k u
  rw [(rfl : 5 ^ 6 = 15625), a, if_neg (by omega), Nat.sInf_eq_zero, D,
    if_neg fun h => Nat.not_prime_mul (a := k * 3125) (b := 5) (by omega) (by omega) (by rwa [mul_assoc])]
  refine .inr (Set.eq_empty_of_forall_notMem fun m ⟨f, g, h⟩ => ?_)
  obtain ⟨j, i⟩ := (Nat.dvd_mod_iff (by decide : 15625 ∣ 10 ^ 6)).2 ((Dvd.intro_left k rfl).trans g)
  have n : ∀ j < 64, (Nat.digits 10 (15625 * j)).length ≤ 6 ∧ (0 < j →
      ∃ d ∈ Nat.digits 10 (15625 * j), d ∉ ({1, 2, 3, 5, 7} : Finset ℕ)) := by decide +kernel
  have e := Nat.mod_add_div m (10 ^ 6)
  rw [i] at e
  obtain ⟨o, u⟩ := n j (by omega)
  rcases (m / 10 ^ 6).eq_zero_or_pos with p | q
  · obtain ⟨d, s, v⟩ := u (by omega)
    exact v (h d (by rwa [← e, p, mul_zero, add_zero]))
  · obtain ⟨t, r⟩ := Nat.exists_eq_add_of_le o
    have w := Nat.digits_append_zeroes_append_digits (b := 10) (n := 15625 * j) (k := t) (by decide) q
    rw [← r, e] at w
    rcases j.eq_zero_or_pos with rfl | l
    · simp at r; exact absurd (h 0 (w ▸ by simp [← r])) (by decide)
    · obtain ⟨d, s, v⟩ := u l
      exact v (h d (w ▸ by simp [s]))

