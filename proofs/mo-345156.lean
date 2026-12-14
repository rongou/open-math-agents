import OMAStatements.S_mo_345156
import Mathlib
open OMA.S_mo_345156
theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hx : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x := by
    intro x y
    simp only [f]
    exact (((hasDerivAt_pow 2 x).add_const (y^2)).pow 2).congr_deriv (by ring)
  have hy : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y := by
    intro x y
    simp only [f]
    exact (((hasDerivAt_pow 2 y).const_add (x^2)).pow 2).congr_deriv (by ring)
  have hz : ∀ x y : ℝ, f (x,y) = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    simp only [f] at h
    have h1 : x^2+y^2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h
    have hx2 : x^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy2 : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx2, pow_eq_zero_iff two_ne_zero |>.mp hy2⟩
  refine ⟨?_, fun x y => ⟨hx x y, hy x y⟩, fun x y => ⟨?_, ⟨hz x y, ?_⟩, ?_, ?_⟩, fun x y => ?_, ?_, ?_⟩
  · unfold f
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2
  · simp only [f]; positivity
  · rintro ⟨rfl, rfl⟩; simp [f]
  · intro h; simp only [f]; nlinarith [sq_nonneg x, sq_nonneg y]
  · intro h; simp only [f]; rw [h]; norm_num
  · constructor
    · rintro ⟨h1, h2⟩
      by_cases hs : x^2+y^2 = 0
      · exact hz x y (by simp only [f]; rw [hs]; norm_num)
      · simp [hs] at h1 h2; exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩; simp
  · have h : (fun x => deriv (fun t => f (t,0)) x) = fun x => 4 * x^3 := by
      funext x; rw [(hx x 0).deriv]; ring
    rw [h, ((hasDerivAt_pow 3 (0:ℝ)).const_mul 4).deriv]; simp
  · have h : (fun y => deriv (fun t => f (0,t)) y) = fun y => 4 * y^3 := by
      funext y; rw [(hy 0 y).deriv]; ring
    rw [h, ((hasDerivAt_pow 3 (0:ℝ)).const_mul 4).deriv]; simp
