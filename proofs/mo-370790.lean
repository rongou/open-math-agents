import OMAStatements.S_mo_370790
import Mathlib
open MeasureTheory Set OMA.S_mo_370790
open scoped NNReal ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_370790.main := by
  intro C hC
  obtain ⟨n, hn⟩ := exists_nat_gt (C+2)
  have h : (2:ℝ) < n := by linarith
  have hpos : (0:ℝ) < n := by linarith
  let a : ℝ≥0 := ⟨((n:ℝ)^2)⁻¹, by positivity⟩
  have ha : 0 < (a:ℝ) := by change 0 < ((n:ℝ)^2)⁻¹; positivity
  have he : (a:ℝ)*(n:ℝ)^2 = 1 := by change ((n:ℝ)^2)⁻¹ * _ = _; exact inv_mul_cancel₀ (by positivity)
  have hs : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  let m := fun k : ℕ => a • Measure.dirac k
  have hm (k p : ℕ) : moment (m k) p = (a:ℝ)*(k:ℝ)^p := by simp [moment,m,integral_smul_nnreal_measure]; rfl
  have hmass (k : ℕ) : m k univ = (a:ℝ≥0∞) := by simp [m,Measure.smul_apply]
  have ha1 : (a:ℝ) ≤ 1 := by nlinarith
  refine ⟨m n,m 1,a,inferInstance,inferInstance,(hmass n).trans (hmass 1).symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmass]; exact ENNReal.coe_le_one_iff.mpr ha1
  · intro ρ hρ
    rcases hρ with rfl | hρ
    · simp only [hm,pow_one]; refine ⟨by positivity,by nlinarith,he.le,?_⟩
      exact (integrable_dirac (by finiteness)).smul_measure_nnreal
    · have := Set.mem_singleton_iff.mp hρ
      subst ρ
      simp only [hm,Nat.cast_one,one_pow,mul_one]; refine ⟨ha,ha1,ha1,?_⟩
      exact (integrable_dirac (by finiteness)).smul_measure_nnreal
  · intro s
    have hb (k : ℕ) : (m k).real s ≤ a := by
      calc
        _ ≤ (m k).real univ := measureReal_mono (subset_univ _)
        _ = _ := by simp [measureReal_def,hmass]
    exact abs_le.mpr ⟨by linarith [hb 1,measureReal_nonneg (μ := m n) (s := s)],by linarith [hb n,measureReal_nonneg (μ := m 1) (s := s)]⟩
  · rw [hm,hm]; simp; apply lt_of_lt_of_le _ (le_abs_self _); nlinarith
  · rw [hm,hm]; simp; apply lt_of_lt_of_le _ (le_abs_self _); nlinarith
