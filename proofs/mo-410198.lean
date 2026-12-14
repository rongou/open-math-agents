import OMAStatements.S_mo_410198
import Mathlib

/-!
MathOverflow 410198. The map f(x, y, z) = (x y, x z) from the three-dimensional space to the plane is
affine in each variable separately and onto, so its range has empty frontier. At the point (0, 1, 0)
it takes the value 0, but a point of the ball of radius 1/2 around (0, 1, 0) has y nonzero, so its
image has the form x (y, z) and can only lie on the second axis when it is 0. Hence no ball around 0 is
covered by the image of that ball.
-/

namespace OMA.MO410198

/-- The map (x, y, z) to (x y, x z). -/
noncomputable def f (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 * p 1, p 0 * p 2]

lemma f_zero (p : EuclideanSpace ℝ (Fin 3)) : f p 0 = p 0 * p 1 := rfl

lemma f_one (p : EuclideanSpace ℝ (Fin 3)) : f p 1 = p 0 * p 2 := rfl

lemma f_affine (j : Fin 3) (u v : EuclideanSpace ℝ (Fin 3)) (h : ∀ i : Fin 3, i ≠ j → u i = v i)
    (t : ℝ) : f ((1 - t) • u + t • v) = (1 - t) • f u + t • f v := by
  ext k
  fin_cases k
  · fin_cases j
    · have h1 := h 1 (by decide)
      simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f_zero, h1]
      ring
    · have h0 := h 0 (by decide)
      simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f_zero, h0]
      ring
    · have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f_zero, h0,
        h1]
      ring
  · fin_cases j
    · have h2 := h 2 (by decide)
      simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f_one, h2]
      ring
    · have h0 := h 0 (by decide)
      have h2 := h 2 (by decide)
      simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f_one, h0,
        h2]
      ring
    · have h0 := h 0 (by decide)
      simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, f_one, h0]
      ring

lemma f_surjective : Function.Surjective f := by
  intro y
  refine ⟨!₂[1, y 0, y 1], ?_⟩
  ext k
  fin_cases k
  · simp [f]
  · simp [f]

end OMA.MO410198

open OMA.S_mo_410198 OMA.MO410198 in
theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  refine ⟨2, 3, by norm_num, f, f_affine, !₂[0, 1, 0], ?_, 1 / 2, by norm_num, ?_⟩
  · rw [f_surjective.range_eq, frontier_univ]
    exact Set.notMem_empty _
  · rintro ⟨ε, hε, hsub⟩
    have hx : f !₂[0, 1, 0] = 0 := by
      ext k
      fin_cases k <;> simp [f]
    have hq : (!₂[0, ε / 2] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (f !₂[0, 1, 0]) ε := by
      rw [hx, mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have e : Real.sqrt (‖(!₂[0, ε / 2] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
          ‖(!₂[0, ε / 2] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2) = ε / 2 := by
        have : ‖(!₂[0, ε / 2] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
            ‖(!₂[0, ε / 2] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = (ε / 2) ^ 2 := by
          simp [abs_of_pos hε]
        rw [this, Real.sqrt_sq (by positivity)]
      rw [e]
      linarith
    obtain ⟨p, hp, hfp⟩ := hsub hq
    have h0 : p 0 * p 1 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hfp
      simpa [f] using this
    have h1 : p 0 * p 2 = ε / 2 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hfp
      simpa [f] using this
    have hy : |p 1 - 1| < 1 / 2 := by
      have hle : ‖(p - (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 1‖ ≤
          ‖p - (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ := PiLp.norm_apply_le _ 1
      have hd : ‖p - (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ < 1 / 2 := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.1 hp
      have e : (p - (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 1 = p 1 - 1 := by simp
      rw [e, Real.norm_eq_abs] at hle
      linarith
    have hp1 : p 1 ≠ 0 := by
      intro h
      rw [h] at hy
      norm_num at hy
    have hp0 : p 0 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hp1
    rw [hp0, zero_mul] at h1
    linarith
