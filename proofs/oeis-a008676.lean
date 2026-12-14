import OMAStatements.S_oeis_a008676
import Mathlib

open OMA.S_oeis_a008676 in
lemma b (n : ℕ) : a (n + 15) = a n + 1 := by
  unfold a
  have d : representations (n + 15) =
      insert ((2 * n) % 5, (n + 15 - 3 * ((2 * n) % 5)) / 5)
        ((representations n).image (fun p : ℕ × ℕ => (p.1 + 5, p.2))) := by
    ext ⟨x, y⟩
    simp only [representations, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨e, f⟩, h⟩
      by_cases g : 5 ≤ x
      · right
        exact ⟨x - 5, y, ⟨⟨by omega, by omega⟩, by omega⟩, by omega, rfl⟩
      · left
        constructor <;> omega
    · rintro (⟨e, f⟩ | ⟨u, v, ⟨⟨j, k⟩, h⟩, e, f⟩)
      · refine ⟨⟨by omega, by omega⟩, by omega⟩
      · refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [d, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_image_of_injective _ fun ⟨u, v⟩ ⟨u', v'⟩ h => by simp at h ⊢; omega]

set_option maxRecDepth 100000 in
open OMA.S_oeis_a008676 in
lemma c : ∀ n < 15, (a n : ℤ) = (2 * ((n : ℤ) + 3)) / 3 - (3 * ((n : ℤ) + 3)) / 5 := by
  decide


theorem OMA.solution : type_of% @OMA.S_oeis_a008676.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n l =>
    by_cases h : n < 15
    · exact c n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
      have n := l m (by omega)
      rw [b]
      push_cast
      have : 2 * ((m : ℤ) + 15 + 3) / 3 = 2 * ((m : ℤ) + 3) / 3 + 10 := by omega
      have : 3 * ((m : ℤ) + 15 + 3) / 5 = 3 * ((m : ℤ) + 3) / 5 + 9 := by omega
      omega

