import OMAStatements.S_mo_338042
import Mathlib

open Filter Topology MeasureTheory Set

namespace OMA

lemma base (h : ℝ → ℂ) (hc : Continuous h) {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ => ‖fourierCoeffOn hab h n‖) atTop (𝓝 0) := by
  have hL2 : MemLp h 2 (volume.restrict (Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc a b))
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun x hx => hC x (Ioc_subset_Icc_self hx))
  have hs := (hasSum_sq_fourierCoeffOn hab hL2).summable
  have ht := hs.tendsto_cofinite_zero
  have ht2 : Tendsto (fun n : ℕ => ‖fourierCoeffOn hab h n‖ ^ 2) atTop (𝓝 0) := by
    have h1 := ht.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h1
    exact h1
  have ht3 := ht2.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using ht3

lemma step (h : ℝ → ℂ) (hd : ContDiff ℝ 1 h) (hp : Function.Periodic h (2 * Real.pi))
    (n : ℕ) (hn : n ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos h n‖ * n
      = ‖fourierCoeffOn Real.two_pi_pos (deriv h) n‖ := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hderiv : ∀ x, x ∈ Set.uIcc 0 (2 * Real.pi) → HasDerivAt h (deriv h x) x :=
    fun x _ => (hd.differentiable_one x).hasDerivAt
  have hint : IntervalIntegrable (deriv h) volume 0 (2 * Real.pi) :=
    hd.continuous_deriv_one.intervalIntegrable _ _
  rw [fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn' hderiv hint]
  have h0 : h (2 * Real.pi) - h 0 = 0 := by
    have h1 := hp 0
    rw [zero_add] at h1
    rw [h1, sub_self]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [h0]
  simp [abs_of_pos Real.pi_pos]
  field_simp

lemma decay (k : ℕ) : ∀ h : ℝ → ℂ, ContDiff ℝ k h → Function.Periodic h (2 * Real.pi) →
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖fourierCoeffOn Real.two_pi_pos h n‖) atTop (𝓝 0) := by
  induction k with
  | zero =>
    intro h hd hp
    simpa using base h hd.continuous Real.two_pi_pos
  | succ k ih =>
    intro h hd hp
    have hd1 : ContDiff ℝ 1 h := hd.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hd' : ContDiff ℝ k (deriv h) := by
      apply ContDiff.deriv'
      exact_mod_cast hd
    have hp' : Function.Periodic (deriv h) (2 * Real.pi) := by
      intro x
      have h1 : (fun y => h (y + 2 * Real.pi)) = h := funext hp
      rw [← deriv_comp_add_const, h1]
    refine (ih (deriv h) hd' hp').congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [← step h hd1 hp n hn]
    ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g hf hg hfc hgc
  have hd : ContDiff ℝ k (fun x => ((f (g x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hfc.comp hgc)
  have hp : Function.Periodic (fun x => ((f (g x) : ℝ) : ℂ)) (2 * Real.pi) := by
    intro x
    show ((f (g (x + 2 * Real.pi)) : ℝ) : ℂ) = ((f (g x) : ℝ) : ℂ)
    rw [hg x]
  exact OMA.decay k _ hd hp
