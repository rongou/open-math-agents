import OMAStatements.S_arxiv_2412_03929
import Mathlib

open Real

namespace OMA.P2412

lemma hT (s : ℝ) : HasDerivAt tanh (1 - tanh s ^ 2) s := by
  have e : tanh = fun z => sinh z / cosh z := by funext z; exact tanh_eq_sinh_div_cosh z
  have h := (hasDerivAt_sinh s).div (hasDerivAt_cosh s) (cosh_pos s).ne'
  rw [e]
  have hc := (cosh_pos s).ne'
  have := cosh_sq s
  refine h.congr_deriv ?_
  field_simp

lemma hx (t y : ℝ) (p p' : ℝ → ℝ) (hp : ∀ z, HasDerivAt p (p' z) z) :
    HasDerivAt (fun y => p (tanh (y - 4 * t)))
      (p' (tanh (y - 4 * t)) * (1 - tanh (y - 4 * t) ^ 2)) y := by
  have h := (hp _).comp y ((hT _).comp y ((hasDerivAt_id y).sub_const (4 * t)))
  exact h.congr_deriv (by simp)

lemma ht (x t : ℝ) (p p' : ℝ → ℝ) (hp : ∀ z, HasDerivAt p (p' z) z) :
    HasDerivAt (fun t => p (tanh (x - 4 * t)))
      (p' (tanh (x - 4 * t)) * (1 - tanh (x - 4 * t) ^ 2) * (-4)) t := by
  have h1 : HasDerivAt (fun t : ℝ => x - 4 * t) (-4) t := by
    simpa using ((hasDerivAt_id t).const_mul 4).const_sub x
  have h := (hp _).comp t ((hT _).comp t h1)
  exact h.congr_deriv (by simp only [Function.comp]; ring)

lemma h0 (z : ℝ) : HasDerivAt (fun T : ℝ => 4 / 3 - 2 * T ^ 2) (-4 * z) z := by
  exact (((hasDerivAt_pow 2 z).const_mul 2).const_sub (4 / 3 : ℝ)).congr_deriv (by simp; ring)

lemma h1 (z : ℝ) : HasDerivAt (fun T : ℝ => -4 * T + 4 * T ^ 3) (-4 + 12 * z ^ 2) z := by
  exact (((hasDerivAt_id z).const_mul (-4)).add ((hasDerivAt_pow 3 z).const_mul 4)).congr_deriv
    (by simp; ring)

lemma h2 (z : ℝ) : HasDerivAt (fun T : ℝ => (-4 + 12 * T ^ 2) * (1 - T ^ 2))
    (24 * z * (1 - z ^ 2) + (-4 + 12 * z ^ 2) * (-2 * z)) z := by
  have a := ((hasDerivAt_pow 2 z).const_mul 12).const_add (-4)
  have b := (hasDerivAt_pow 2 z).const_sub 1
  exact (a.mul b).congr_deriv (by push_cast; ring)

lemma u4 : OMA.S_arxiv_2412_03929.u 4 0 = fun x t => 4 / 3 - 2 * tanh (x - 4 * t) ^ 2 := by
  funext x t
  unfold OMA.S_arxiv_2412_03929.u
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, tanh_eq_sinh_div_cosh]
  have hc := (cosh_pos (x - 4 * t)).ne'
  have := cosh_sq (x - 4 * t)
  simp only [add_zero, show (2 : ℝ) / 2 * (x - 4 * t) = x - 4 * t by ring]
  field_simp
  linarith

end OMA.P2412

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_03929.main) := by
  intro h
  have H := h 4 0 (by norm_num) 1 0
  rw [OMA.P2412.u4] at H
  simp only at H
  have D1 : deriv (fun y : ℝ => 4 / 3 - 2 * tanh (y - 4 * 0) ^ 2) =
      fun y => -4 * tanh (y - 4 * 0) + 4 * tanh (y - 4 * 0) ^ 3 := by
    funext y
    rw [(OMA.P2412.hx 0 y _ _ OMA.P2412.h0).deriv]; ring
  have D2 : deriv (fun y : ℝ => -4 * tanh (y - 4 * 0) + 4 * tanh (y - 4 * 0) ^ 3) =
      fun y => (-4 + 12 * tanh (y - 4 * 0) ^ 2) * (1 - tanh (y - 4 * 0) ^ 2) := by
    funext y
    exact (OMA.P2412.hx 0 y _ _ OMA.P2412.h1).deriv
  have D3 := (OMA.P2412.hx 0 1 _ _ OMA.P2412.h2).deriv
  have Dt := (OMA.P2412.ht 1 0 _ _ OMA.P2412.h0).deriv
  have I3 : iteratedDeriv 3 (fun y : ℝ => 4 / 3 - 2 * tanh (y - 4 * 0) ^ 2) 1 =
      deriv (deriv (deriv (fun y : ℝ => 4 / 3 - 2 * tanh (y - 4 * 0) ^ 2))) 1 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [I3, D1, D2, D3, Dt] at H
  have hT1 : 0 < tanh 1 := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr one_pos) (cosh_pos 1)
  have hq := tanh_sq_lt_one 1
  simp only [mul_zero, sub_zero] at H
  have : 16 * tanh 1 * (1 - tanh 1 ^ 2) = 0 := by linear_combination H
  have : 0 < 16 * tanh 1 * (1 - tanh 1 ^ 2) := by
    apply mul_pos (by linarith) (by linarith)
  linarith
