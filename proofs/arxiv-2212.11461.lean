import OMAStatements.S_arxiv_2212_11461
import Mathlib

open scoped Interval

 theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11461.main := by
  intro d hd
  let n : ℕ := d - 3
  let f : ℝ → ℝ := fun x => Real.cos x * Real.sin x ^ n
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hs : (∫ x in (0 : ℝ)..Real.pi, f x) = 0 := by
    have h := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rw [sub_self, sub_zero] at h
    have hi : (fun x => f (Real.pi - x)) = (fun x => - f x) := by
      funext x
      dsimp [f]
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      simp
    rw [hi] at h
    have hn := intervalIntegral.integral_neg (μ := MeasureTheory.volume) (f := f) (a := (0 : ℝ)) (b := Real.pi)
    linarith
  have hpos : 0 < (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ 2 * Real.sin x ^ n) := by
    apply intervalIntegral.integral_pos (by positivity)
    · fun_prop
    · intro x hx
      have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩
      positivity
    · refine ⟨Real.pi / 3, ?_, ?_⟩
      · constructor <;> linarith [Real.pi_pos]
      · rw [Real.cos_pi_div_three]
        have : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
        positivity
  constructor
  · simpa [f, n] using hs
  · have hsub : (∫ x in (0 : ℝ)..Real.pi,
        f x - Real.cos x ^ 2 * Real.sin x ^ n) =
      (∫ x in (0 : ℝ)..Real.pi, f x) -
        (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ 2 * Real.sin x ^ n) := by
      apply intervalIntegral.integral_sub
      · exact hcont.intervalIntegrable _ _
      · apply Continuous.intervalIntegrable
        fun_prop
    have heq : (∫ x in (0 : ℝ)..Real.pi,
        Real.cos x * Real.sin x ^ n * (1 - Real.cos x)) =
      (∫ x in (0 : ℝ)..Real.pi, f x - Real.cos x ^ 2 * Real.sin x ^ n) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [f]
      ring
    rw [heq, hsub, hs]
    linarith
