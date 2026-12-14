import OMAStatements.S_mo_263670
import Mathlib

-- Credit: @yhay81 (statement and common-limit approach #180808), @faddat (merged #180696).
-- Bound the norm of the shifted expression directly and use one filter lemma for both sides.
open Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  have split (c h : ℝ) (hh : h ≠ 0) :
      h * Real.log (∑ j, Real.exp (u j / h)) =
        c + h * Real.log (∑ j, Real.exp ((u j - c) / h)) := by
    have hs : ∑ j, Real.exp (u j / h) = Real.exp (c / h) * ∑ j, Real.exp ((u j - c) / h) := by
      rw [mul_sum]
      congr 1; ext j
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hp : 0 < ∑ j, Real.exp ((u j - c) / h) :=
      sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    rw [hs, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    field_simp
  have lim (c : ℝ) (j₀ : Fin (n + 1)) (hj : u j₀ = c) (l : Filter ℝ) (hl : l ≤ 𝓝 0)
      (hev : ∀ᶠ h in l, h ≠ 0 ∧ ∀ j, (u j - c) / h ≤ 0) :
      Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) l (𝓝 c) := by
    have h0 : Tendsto (fun h : ℝ => |h| * Real.log (n + 1)) l (𝓝 0) := by
      have : Tendsto (fun h : ℝ => |h| * Real.log (n + 1)) (𝓝 0) (𝓝 (|0| * Real.log (n + 1))) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simpa using this.mono_left hl
    have hg : Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp ((u j - c) / h))) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hev] with h hh
      have h1 : 1 ≤ ∑ j, Real.exp ((u j - c) / h) := by
        simpa [hj] using
          (single_le_sum (f := fun j => Real.exp ((u j - c) / h))
            (fun j _ => (Real.exp_pos _).le) (mem_univ j₀))
      have h2 : ∑ j, Real.exp ((u j - c) / h) ≤ n + 1 := by
        calc _ ≤ ∑ _j : Fin (n + 1), (1 : ℝ) :=
                sum_le_sum fun j _ => Real.exp_le_one_iff.mpr (hh.2 j)
          _ = _ := by simp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg h1)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h2) (abs_nonneg h)
    have ht := hg.const_add c
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hev] with h hh
    exact (split c h hh.1).symm
  obtain ⟨jM, -, hjM⟩ := exists_mem_eq_sup' univ_nonempty u
  obtain ⟨jm, -, hjm⟩ := exists_mem_eq_inf' univ_nonempty u
  refine ⟨fun h hh => split _ h hh.ne', fun h hh => split _ h hh.ne, ?_, ?_⟩
  · refine lim _ jM hjM.symm _ nhdsWithin_le_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ⟨hh.ne', fun j => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_sup' u (mem_univ j))) hh.le⟩
  · refine lim _ jm hjm.symm _ nhdsWithin_le_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    exact ⟨hh.ne, fun j => div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inf'_le u (mem_univ j))) hh.le⟩
