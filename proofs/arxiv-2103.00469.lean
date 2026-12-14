import OMAStatements.S_arxiv_2103_00469
import Mathlib
open MeasureTheory OMA.S_arxiv_2103_00469 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _ μ _ m κ hκ0 hκ1 hint hmin
  have key : ∀ p, frechet (mixAt μ m κ) p = κ * dist p m ^ 2 + (1 - κ) * frechet μ p := by
    intro p
    unfold frechet mixAt
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac]
    · rw [ENNReal.toReal_ofReal hκ0.le, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - κ),
        dist_comm]
      simp [smul_eq_mul]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (hint p).smul_measure ENNReal.ofReal_ne_top
  refine ⟨key, fun p hp => ?_, ?_⟩
  · rw [key, key, dist_self]
    have h1 := hmin p hp
    have h2 : 0 ≤ κ * dist p m ^ 2 := by positivity
    nlinarith
  · rw [key, dist_self]; ring
