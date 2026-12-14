import OMAStatements.S_mo_206970

open OMA.S_mo_206970

theorem productMargin (f g : ℝ → ℝ → ℝ) (hf : NonnegIncr f) (hg : NonnegIncr g)
    {x x' y y' : ℝ} (hx : x < x') (hy : y < y')
    (h : f x' y + f x y' ≤ f x' y' + f x y) :
    f x' y * g x' y + f x y' * g x y' +
      f x' y' * (g x' y' + g x y - (g x' y + g x y')) ≤ f x' y' * g x' y' + f x y * g x y := by
  have delta := mul_nonneg (hg.1 x y) (sub_nonneg.mpr h)
  have crossX := mul_nonneg (sub_nonneg.mpr (hf.2.2 x' y y' hy.le))
    (sub_nonneg.mpr (hg.2.1 x x' y hx.le))
  have crossY := mul_nonneg (sub_nonneg.mpr (hf.2.1 x x' y' hx.le))
    (sub_nonneg.mpr (hg.2.2 x y y' hy.le))
  nlinarith only [delta, crossX, crossY]

theorem OMA.solution : type_of% @OMA.S_mo_206970.main := by
  constructor <;> intro f g hf hg hF hG x x' y y' hx hy
  · exact (le_add_of_nonneg_right (mul_nonneg (hf.1 x' y') (sub_nonneg.mpr (hG x x' y y' hx hy)))).trans (productMargin f g hf hg hx hy (hF x x' y y' hx hy))
  · have strict := hF x x' y y' hx hy
    have pos : 0 < f x' y' := by
      linarith only [strict, hf.2.1 x x' y hx.le, hf.1 x y']
    exact (lt_add_of_pos_right _ (mul_pos pos (sub_pos.mpr (hG x x' y y' hx hy)))).trans_le (productMargin f g hf hg hx hy strict.le)
