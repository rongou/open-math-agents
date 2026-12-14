import OMAStatements.S_mo_178972

open OMA.S_mo_178972


theorem OMA.solution : type_of% @OMA.S_mo_178972.main := by
  let b (x : ℝ) := x/4 - x^2/16
  let w (x : ℝ) := 16*(2*x-1)^2
  let y (k x : ℝ) := b x + k*(1+w x)/(1+k*w x)
  refine ⟨fun x t => t - b x, fun x t => w x * (t-b x) - (1+w x), y, ?_, ?_, ?_, ?_⟩
  · intro k hk x hx t
    have hw : 0 ≤ w x := by positivity
    have hd : 0 < 1 + k*w x := by nlinarith [mul_nonneg hk.1 hw]
    dsimp [y]
    field_simp [hd.ne']; constructor <;> intro h <;> linarith only [h]
  · intro k hk
    have he : y k = fun x => b x + k := by
      rcases hk with rfl | rfl
      · funext x; simp [y]
      · funext x
        have hw : 0 ≤ w x := by positivity
        simp [y, show 1+w x ≠ 0 by linarith]
    rw [he]
    constructor
    · intro x hx z hz h
      dsimp [b]
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 4-x-z by linarith [hx.2,hz.2])]
    · refine ⟨convex_Icc _ _, ?_⟩
      intro x hx z hz hne a c ha hc hac
      simp only [smul_eq_mul]
      have hc' : c = 1-a := by linarith
      subst c
      dsimp [b]
      nlinarith only [mul_pos (mul_pos ha hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  · intro h
    have hh := h (a:=0) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [y,b,w] at hh
  · intro h
    have hh := h.2 (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1:ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num [smul_eq_mul,y,b,w] at hh

