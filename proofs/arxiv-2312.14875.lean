import OMAStatements.S_arxiv_2312_14875
import Mathlib

namespace OMA.P2312

open Filter Topology
open scoped Matrix.Norms.Operator NNReal ENNReal

theorem fwd (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : Tendsto (fun k : ℕ => G ^ k) atTop (𝓝 0)) : spectralRadius ℂ G < 1 := by
  have : CompleteSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := FiniteDimensional.complete ℂ _
  have h1 : Tendsto (fun k : ℕ => ‖G ^ k‖₊) atTop (𝓝 0) := by
    simpa using h.nnnorm
  have h2 : ∀ᶠ k in atTop, ‖G ^ k‖₊ < 1 / 2 :=
    h1.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨m, hm⟩ := (h2.and (eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ G k
  rw [nnnorm_one, ENNReal.coe_one, ENNReal.one_rpow, mul_one] at hle
  refine lt_of_le_of_lt hle (ENNReal.rpow_lt_one ?_ (by positivity))
  have : (‖G ^ (k + 1)‖₊ : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hm.1
  refine this.trans ?_
  rw [ENNReal.coe_lt_one_iff]
  norm_num

theorem bwd (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : spectralRadius ℂ G < 1) : Tendsto (fun k : ℕ => G ^ k) atTop (𝓝 0) := by
  have : CompleteSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := FiniteDimensional.complete ℂ _
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius G
  have hev : ∀ᶠ k : ℕ in atTop, (‖G ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ) < r :=
    hg.eventually (gt_mem_nhds hr1)
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.1 hr2)
  apply squeeze_zero_norm' (a := fun k : ℕ => (r : ℝ) ^ k)
  · filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hkpos : (k : ℝ) ≠ 0 := by positivity
    have hpow : ((‖G ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)) ^ k = (‖G ^ k‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hkpos,
        ENNReal.rpow_one]
    have h3 : (‖G ^ k‖₊ : ℝ≥0∞) < (r : ℝ≥0∞) ^ k := by
      rw [← hpow]
      exact ENNReal.pow_lt_pow_left (by omega) hk
    have h4 : ‖G ^ k‖₊ < r ^ k := by
      rw [← ENNReal.coe_pow] at h3
      exact ENNReal.coe_lt_coe.1 h3
    have h5 : ‖G ^ k‖ < (r : ℝ) ^ k := by
      have := NNReal.coe_lt_coe.2 h4
      simpa using this
    exact h5.le
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r) hr1'

end OMA.P2312

open Filter Topology in
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main :=
  fun n G => ⟨OMA.P2312.fwd n G, OMA.P2312.bwd n G⟩
