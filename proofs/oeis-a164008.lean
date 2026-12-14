import OMAStatements.S_oeis_a164008
import Mathlib

open OMA.S_oeis_a164008 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164008.main := by
  intro n hn
  have E (r) (hr : r ≤ 7) : lowerDiv (n * (n + r)) = n := by
    unfold lowerDiv
    refine le_antisymm (Finset.sup_le fun d hd => ?_) (Finset.le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩))
    simp at hd
    obtain ⟨⟨⟨c, hc⟩, -⟩, hsq⟩ := hd
    by_contra hlt
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ d by simp at hlt; omega)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left (hc ▸ hsq) (by omega))
    have : s ≤ 2 := by nlinarith
    have : u ≤ 5 := by nlinarith
    interval_cases r <;> interval_cases s <;> interval_cases u <;> linarith
  have C : (range (n * (n + 7))).filter (lowerDiv · = n) = (range 7).image (fun r => n * (n + r)) := by
    ext j
    simp
    constructor
    · rintro ⟨hj, hl⟩
      have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp [lowerDiv] at hl; omega)
      obtain ⟨d, hd, h⟩ := exists_mem_eq_sup ((Nat.divisors j).filter fun d => d * d ≤ j) ⟨1, by simp; omega⟩ id
      rw [lowerDiv, h, id] at hl
      subst d
      simp at hd
      obtain ⟨⟨⟨m, rfl⟩, -⟩, hkk⟩ := hd
      have : n ≤ m := Nat.le_of_mul_le_mul_left hkk (by omega)
      have : m < n + 7 := Nat.lt_of_mul_lt_mul_left hj
      exact ⟨m - n, by omega, by rw [show n + (m - n) = m by omega]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by omega), E r (by omega)⟩
  have := Nat.nth_count (p := (lowerDiv · = n)) (E 7 le_rfl)
  rw [Nat.count_eq_card_filter_range, C, card_image_of_injective _ fun x y h => by have := Nat.eq_of_mul_eq_mul_left (by omega) h; omega, card_range] at this
  simpa [a, T, show n ≠ 0 by omega] using this
