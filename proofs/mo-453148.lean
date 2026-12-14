import OMAStatements.S_mo_453148
import Mathlib

private theorem energy {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (u v : G) (a : ℝ) (ha : a ≠ 0) :
    ‖(1-a) • u + a • v‖ ^ 2 + ((1-a)/a) * ‖u - ((1-a) • u + a • v)‖ ^ 2 =
      (1-a) * ‖u‖ ^ 2 + a * ‖v‖ ^ 2 := by
  rw [show u - ((1-a) • u + a • v) = a • (u-v) by module]
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_453148.main := by
  intro H G _ _ _ _ D i f hi a ha hb
  have key (g : D → G) (h : ∀ x, f x = (1-a) • i x + a • g x) (x y : D) :
      ‖f x - f y‖ ^ 2 + ((1-a)/a) * ‖(i x - f x) - (i y - f y)‖ ^ 2 =
      (1-a) * ‖i x - i y‖ ^ 2 + a * ‖g x - g y‖ ^ 2 := by
    rw [show (i x - f x) - (i y - f y) = (i x - i y) - (f x - f y) by abel,
        show f x - f y = (1-a) • (i x - i y) + a • (g x - g y) by rw [h x, h y]; module]
    exact energy _ _ _ ha.ne'
  constructor
  · rintro ⟨g, hg, h⟩ x y
    rw [key g h, hi x y]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hg x y) 2]
  · intro h
    let g := fun x : D => a⁻¹ • (f x - (1-a) • i x)
    have hd (x : D) : f x = (1-a) • i x + a • g x := by
      simp [g, smul_smul, ha.ne']
    refine ⟨g, ?_, hd⟩
    intro x y
    have hh := h x y
    rw [key g hd, hi x y] at hh
    have hs : ‖g x - g y‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := (mul_le_mul_iff_of_pos_left ha).mp (by linarith)
    nlinarith [hs, norm_nonneg (g x - g y), norm_nonneg ((x : H) - y)]

