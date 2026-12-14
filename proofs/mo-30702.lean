import OMAStatements.S_mo_30702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hQ : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have hkey : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      b * (a + b + c) * ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)))
        / ((b + c) ^ 2 * (a + b) ^ 2) := by
    field_simp
    ring
  have hiff : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, hkey, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
    constructor
    · rintro (((h | h) | h) | h)
      · linarith
      · linarith
      · exact h
      · have : 0 < (b + c) ^ 2 * (a + b) ^ 2 := by positivity
        linarith
    · intro h; exact Or.inl (Or.inr h)
  refine ⟨hiff, fun h => ?_⟩
  have h2 := hiff.mp h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · linarith
