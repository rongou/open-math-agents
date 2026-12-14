import OMAStatements.S_mo_370959
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370959.main := by
  have hinv : ∀ (g : ℂˣ × ℂˣ × ℂˣ) (x0 x1 x2 y0 y1 y2 : ℂ),
      x0 ≠ 0 → x1 ≠ 0 → x2 ≠ 0 →
      OMA.S_mo_370959.quotMap (OMA.S_mo_370959.torusAct g (x0, x1, x2, y0, y1, y2)) =
        OMA.S_mo_370959.quotMap (x0, x1, x2, y0, y1, y2) := by
    rintro ⟨l0, l1, l2⟩ x0 x1 x2 y0 y1 y2 hx0 hx1 hx2
    have hl0 : (l0 : ℂ) ≠ 0 := l0.ne_zero
    have hl1 : (l1 : ℂ) ≠ 0 := l1.ne_zero
    have hl2 : (l2 : ℂ) ≠ 0 := l2.ne_zero
    simp only [OMA.S_mo_370959.quotMap, OMA.S_mo_370959.torusAct, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  refine ⟨hinv, ?_, ?_, ?_⟩
  · intro u0 u1 u2
    refine ⟨1, 1, 1, u0, u1, u2, one_ne_zero, one_ne_zero, one_ne_zero, ?_⟩
    simp [OMA.S_mo_370959.quotMap]
  · intro x0 x1 x2 y0 y1 y2 x0' x1' x2' y0' y1' y2' hx0 hx1 hx2 hx0' hx1' hx2'
    constructor
    · intro hq
      simp only [OMA.S_mo_370959.quotMap, Prod.mk.injEq] at hq
      rcases hq with ⟨hq0, hq1, hq2⟩
      refine ⟨(Units.mk0 (x0' / x0) (div_ne_zero hx0' hx0),
               Units.mk0 (x1' / x1) (div_ne_zero hx1' hx1),
               Units.mk0 (x2' / x2) (div_ne_zero hx2' hx2)), ?_⟩
      simp only [OMA.S_mo_370959.torusAct, Units.val_mk0, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · field_simp
      · field_simp
      · field_simp
      · field_simp at hq0 ⊢
        linear_combination hq0
      · field_simp at hq1 ⊢
        linear_combination hq1
      · field_simp at hq2 ⊢
        linear_combination hq2
    · rintro ⟨g, hg⟩
      rw [← hg]
      exact (hinv g x0 x1 x2 y0 y1 y2 hx0 hx1 hx2).symm
  · rintro ⟨l0, l1, l2⟩ x0 x1 x2 y0 y1 y2 hx0 hx1 hx2 hfix
    simp only [OMA.S_mo_370959.torusAct, Prod.mk.injEq] at hfix
    rcases hfix with ⟨h0, h1, h2, _, _, _⟩
    have hl0 : (l0 : ℂ) = 1 := mul_right_cancel₀ hx0 (by simpa using h0)
    have hl1 : (l1 : ℂ) = 1 := mul_right_cancel₀ hx1 (by simpa using h1)
    have hl2 : (l2 : ℂ) = 1 := mul_right_cancel₀ hx2 (by simpa using h2)
    ext <;> simp [hl0, hl1, hl2]
