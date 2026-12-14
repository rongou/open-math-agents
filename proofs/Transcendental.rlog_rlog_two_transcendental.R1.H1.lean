import OMAReductions.R_Transcendental_rlog_rlog_two_transcendental_R1
import Mathlib

/-!
Step `Transcendental.rlog_rlog_two_transcendental.R1.H1`: `exp (exp (log (log 2))) = 2` since `log 2 > 0`. If `x` is algebraic over `ℚ` it is
algebraic over `ℤ` (`IsFractionRing.isAlgebraic_iff`); an integer polynomial of degree at most one
vanishing at `x` makes `x` rational (or is zero), so a nonzero one has degree at least two.
-/

namespace OMA.TranscOfNoLowDegree

theorem transc (x : ℝ) (hq : ∀ q : ℚ, (q : ℝ) ≠ x)
    (hP : ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) :
    Transcendental ℚ x := by
  intro halg
  have hZ : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg
  obtain ⟨p, hp0, hpx⟩ := hZ
  by_cases hd : 2 ≤ p.natDegree
  · exact hP p hp0 hd hpx
  · have hle : p.natDegree ≤ 1 := by omega
    have hpe := Polynomial.eq_X_add_C_of_natDegree_le_one hle
    rw [hpe] at hpx hp0
    have h' : (p.coeff 1 : ℝ) * x + (p.coeff 0 : ℝ) = 0 := by simpa using hpx
    by_cases ha : p.coeff 1 = 0
    · rw [ha] at h' hp0
      have hb : p.coeff 0 = 0 := by simpa using h'
      apply hp0
      simp [hb]
    · apply hq (-(p.coeff 0 : ℚ) / (p.coeff 1 : ℚ))
      have hane : (p.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast ha
      push_cast
      field_simp
      linarith

end OMA.TranscOfNoLowDegree

theorem OMA.solution : OMA.R_Transcendental_rlog_rlog_two_transcendental_R1.H1 :=
  ⟨by
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.exp_log h2, Real.exp_log (by norm_num)], OMA.TranscOfNoLowDegree.transc⟩
