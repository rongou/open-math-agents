import OMAStatements.S_oeis_a052379
import Mathlib

open OMA.S_oeis_a052379 Finset

abbrev b (k : ℕ) : Prop := ∀ d ∈ Nat.digits 10 k, d ≠ 0 ∧ d ≠ 1

def H (m : ℕ) : Finset ℕ := (range (10 ^ m)).filter b

lemma c (m : ℕ) : H (m + 1) = insert 0 ((H m ×ˢ Icc 2 9).image (fun p => p.2 + 10 * p.1)) := by
  ext k
  simp only [H, mem_insert, mem_filter, mem_range, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨e, f⟩
    rcases Nat.eq_zero_or_pos k with rfl | g
    · exact Or.inl rfl
    rw [b, Nat.digits_def' (by norm_num) g] at f
    simp at f
    exact .inr ⟨k / 10, k % 10, ⟨⟨by rw [pow_succ] at e; omega, f.2⟩, by omega, by omega⟩, by omega⟩
  · rintro (rfl | ⟨q, r, ⟨⟨h, f⟩, i, j⟩, rfl⟩)
    · simp [b]
    · rw [b, Nat.digits_add 10 (by norm_num) r q (by omega) (.inl (by omega))]
      simp [pow_succ]
      exact ⟨by omega, ⟨by omega, by omega⟩, f⟩

lemma d (m : ℕ) : 7 * (H m).card + 1 = 8 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m k =>
    rw [c, card_insert_of_notMem (by simp), card_image_of_injOn, card_product]
    · simp; rw [pow_succ]; omega
    · rintro ⟨o, p⟩ l ⟨t, u⟩ i n
      simp at l i n
      ext <;> simp <;> omega


open OMA.S_oeis_a052379 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a052379.main := by
  intro n
  obtain h : 7 * _ + 1 = 8 ^ (n + 2) := d (n + 1)
  rw [a, A023001, show Icc 1 (10 ^ (n + 1) - 1) = (range (10 ^ (n + 1))).erase 0 by ext; simp; omega,
    filter_erase, card_erase_of_mem (by simp)]
  change (H (n + 1)).card - 1 = _
  omega

