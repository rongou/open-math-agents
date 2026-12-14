import OMAStatements.S_mo_316932

open OMA.S_mo_316932

namespace OMA.P_mo_316932

lemma not_open_real : ¬ IsOpen realAxis := by
  intro h
  rw [Metric.isOpen_iff] at h
  obtain ⟨ε, hε, hball⟩ := h 0 ⟨0, by simp⟩
  have hm : ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨r, hr⟩ := hball hm
  have := congrArg Complex.im hr
  simp at this
  linarith

end OMA.P_mo_316932

theorem OMA.solution : type_of% @OMA.S_mo_316932.main := by
  refine ⟨?_, ?_⟩
  · intro f hf
    refine ⟨fun _ => 0, differentiable_const _, fun p => ((1 - (p.2 : ℝ) : ℝ) : ℂ) * f p.1, ?_, ?_, ?_⟩
    · have h2 : Continuous (fun p : ℂ × Set.Icc (0 : ℝ) 1 => (p.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact (Complex.continuous_ofReal.comp (continuous_const.sub h2)).mul (hf.comp continuous_fst)
    · intro x; simp
    · intro x; simp
  · refine ⟨fun z => (z.re : ℂ), by fun_prop, ?_, ?_⟩
    · ext w
      constructor
      · rintro ⟨z, _, rfl⟩
        exact ⟨z.re, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(r : ℂ), by simp [strip], by simp⟩
    · rintro ⟨g, hg, H, ⟨_, _, h1⟩, hs⟩
      have himg : g '' strip = realAxis := by
        have hfun : (fun x => H (x, ⟨1, by simp⟩)) = g := funext h1
        have := hs ⟨1, by simp⟩
        rwa [hfun] at this
      have han : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
      rcases han.is_constant_or_isOpenMap with ⟨w, hw⟩ | hopen
      · have h0 : (0 : ℂ) ∈ g '' strip := by rw [himg]; exact ⟨0, by simp⟩
        have h1' : (1 : ℂ) ∈ g '' strip := by rw [himg]; exact ⟨1, by simp⟩
        obtain ⟨a, _, ha⟩ := h0
        obtain ⟨b, _, hb⟩ := h1'
        rw [hw] at ha hb
        rw [ha] at hb
        exact zero_ne_one hb
      · have hso : IsOpen strip := by
          have : strip = (fun z : ℂ => |z.im|) ⁻¹' Set.Iio 1 := rfl
          rw [this]
          exact isOpen_Iio.preimage (by fun_prop)
        exact OMA.P_mo_316932.not_open_real (himg ▸ hopen _ hso)
