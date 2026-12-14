import OMAStatements.S_arxiv_2105_06985
import Mathlib

open Set

namespace OMA.P2105_06985

theorem exp_sub_one_le (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 := Real.add_one_le_exp (-u)
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos u
  nlinarith

theorem bound_le (L δ T t : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    gronwallBound 0 L δ t ≤ δ * (T + 1) * Real.exp (L * T) := by
  have hE : Real.exp (L * t) ≤ Real.exp (L * T) := Real.exp_le_exp.mpr (by nlinarith)
  have hE1 : 1 ≤ Real.exp (L * T) := Real.one_le_exp (by nlinarith)
  rcases eq_or_lt_of_le hL with h | h
  · subst h
    rw [gronwallBound_K0]
    simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
    nlinarith
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have h1 := exp_sub_one_le (L * t)
    have h2 : δ / L * (Real.exp (L * t) - 1) ≤ δ * t * Real.exp (L * t) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      nlinarith
    have h3 : δ * t * Real.exp (L * t) ≤ δ * (T + 1) * Real.exp (L * T) := by
      have : t * Real.exp (L * t) ≤ (T + 1) * Real.exp (L * T) := by
        have := Real.exp_pos (L * t)
        nlinarith
      nlinarith
    linarith

end OMA.P2105_06985

open Set OMA.P2105_06985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hLip hδ hT hx0 hy0 hx hy
  set f : ℝ → ℝ := fun t => y t - x t with hf
  set f' : ℝ → ℝ := fun t => Real.sqrt (2 * r t (y t)) + δ - Real.sqrt (2 * r t (x t))
  have hder : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t := by
    intro t ht
    exact (hy t ht).sub (hx t ht)
  have hcont : ContinuousOn f (Icc 0 T) := by
    intro t ht
    exact ((hder t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0)
    (K := (L : ℝ)) (ε := δ) (a := 0) (b := T) hcont
    (fun t ht => (hder t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (by simp [f, hx0, hy0])
    (fun t ht => by
      have h := hLip t ht.1 t ht.1 (y t) (x t)
      simp only [sub_self, abs_zero, zero_add] at h
      simp only [f', f, Real.norm_eq_abs]
      have h2 : |Real.sqrt (2 * r t (y t)) + δ - Real.sqrt (2 * r t (x t))| ≤
          |Real.sqrt (2 * r t (y t)) - Real.sqrt (2 * r t (x t))| + δ := by
        rw [show Real.sqrt (2 * r t (y t)) + δ - Real.sqrt (2 * r t (x t)) =
          (Real.sqrt (2 * r t (y t)) - Real.sqrt (2 * r t (x t))) + δ by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_pos hδ])
      linarith)
  apply csSup_le
  · exact ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr hT.le)⟩
  · rintro _ ⟨t, ht, rfl⟩
    have := hgr t ht
    simp only [sub_zero, f, Real.norm_eq_abs] at this
    show |x t - y t| ≤ _
    rw [abs_sub_comm]
    exact this.trans (bound_le L δ T t L.2 hδ ht.1 ht.2)
