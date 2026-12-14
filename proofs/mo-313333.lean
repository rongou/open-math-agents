import OMAStatements.S_mo_313333
import Mathlib
open OMA.S_mo_313333
theorem OMA.solution : type_of% @OMA.S_mo_313333.main := by
  intro f₁ f₂ D hD hrep P
  constructor
  · rintro ⟨x, y, hx, rfl, he⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact .inl ⟨x, hx, rfl, mul_eq_zero.1 (by simpa using he.symm)⟩
    obtain ⟨d, ⟨hd, u, hu, hfu⟩, -⟩ := hrep (f₁ x) (left_ne_zero_of_mul (he ▸ pow_ne_zero 2 hy))
    have hd0 : d ≠ 0 := by rintro rfl; exact hD hd
    have h0 := mul_ne_zero hd0 hu
    refine .inr ⟨d, x, u, y / (d * u), hx, hd, hu, div_ne_zero hy h0, hfu, ?_, by rw [mul_div_cancel₀ _ h0]⟩
    rw [div_pow, he, hfu]
    field_simp
  rintro (⟨x, hx, rfl, h | h⟩ | ⟨d, x, u, v, hx, -, -, -, h₁, h₂, rfl⟩)
  exacts [⟨x, 0, hx, rfl, by simp [h]⟩, ⟨x, 0, hx, rfl, by simp [h]⟩, ⟨x, _, hx, rfl, by rw [h₁, h₂]; ring⟩]
