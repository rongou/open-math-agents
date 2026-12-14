import OMAStatements.S_mo_445912
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have key : ∀ (a b : ℝ) (x y : V), T x = a • x - b • y → T y = a • y + b • x →
      (x, y) ≠ (0, 0) → b = 0 := by
    intro a b x y h1 h2 hne
    have e := hT x y
    rw [h1, h2, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm y x] at e
    have hs : b * (inner ℝ x x + inner ℝ y y) = 0 := by linarith
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exfalso
      have hx := real_inner_self_nonneg (x := x)
      have hy := real_inner_self_nonneg (x := y)
      have hx0 : inner ℝ x x = 0 := by linarith
      have hy0 : inner ℝ y y = 0 := by linarith
      rw [inner_self_eq_zero] at hx0 hy0
      exact hne (by rw [hx0, hy0])
  refine ⟨key, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hne, h1, h2⟩
    have hb := key a b x y h1 h2 hne
    subst hb
    refine ⟨rfl, ?_⟩
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := fun hy => hne (by rw [hy])
      exact ⟨y, hy, by simpa using h2⟩
    · exact ⟨x, hx, by simpa using h1⟩
  · rintro ⟨rfl, v, hv, h⟩
    refine ⟨v, 0, fun e => hv (Prod.mk.inj e).1, by simpa using h, by simp⟩
