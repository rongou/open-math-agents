import OMAStatements.S_mo_396536

open OMA.S_mo_396536

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_396536

lemma lpNorm_id_pos (p : NNReal) (hp : 1 < p) :
    0 < lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := by
  have hm : MemLp (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal p
  have hp0 : (p : ENNReal) ≠ 0 := by
    have : (0 : NNReal) < p := lt_trans zero_lt_one hp
    exact_mod_cast this.ne'
  rcases (lpNorm_nonneg (f := (id : ℝ → ℝ)) (p := (p : ENNReal))
      (μ := gaussianReal 0 1)).lt_or_eq with h | h
  · exact h
  exfalso
  have h1 : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := (lpNorm_eq_zero hm hp0).mp h.symm
  have hac := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
  have hv : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  have h2 : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := hac.ae_le hv
  haveI : (ae (gaussianReal 0 1)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  exact hx2 hx1

end OMA.P_mo_396536

theorem OMA.solution : type_of% @OMA.S_mo_396536.main := by
  intro p hp ⟨C, hC⟩
  set A := lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) with hA
  have hApos : 0 < A := OMA.P_mo_396536.lpNorm_id_pos p hp
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hmid : MemLp (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal p
  -- inequality for each positive constant t
  have key : ∀ t : ℝ, 0 < t → t * A ≤ C * t ^ (p : ℝ) := by
    intro t ht
    have hfun : (fun x : ℝ => x * (fun _ : ℝ => t) x - deriv (fun _ : ℝ => t) x)
        = t • (id : ℝ → ℝ) := by
      funext x
      simp [mul_comm]
    have hd : deriv (fun _ : ℝ => t) = fun _ => (0 : ℝ) := by
      funext x
      simp
    have h := hC (fun _ => t) contDiff_const (memLp_const t)
      (by rw [hd]; exact memLp_const 0)
      (by rw [hfun]; exact hmid.const_smul t)
    rw [hfun, hd, lpNorm_const_smul] at h
    have e1 : (∫ x, ‖(fun _ : ℝ => t) x‖ ^ (p : ℝ) ∂gaussianReal 0 1) = t ^ (p : ℝ) := by
      simp [Real.norm_eq_abs, abs_of_pos ht]
    have e2 : (∫ x, ‖(fun _ : ℝ => (0 : ℝ)) x‖ ^ (p : ℝ) ∂gaussianReal 0 1) = 0 := by
      simp [Real.zero_rpow hp0]
    rw [e1, e2] at h
    have hn : ((‖t‖₊ : NNReal) : ℝ) = t := by
      rw [coe_nnnorm, Real.norm_eq_abs, abs_of_pos ht]
    rw [hn] at h
    simpa using h
  -- C t^(p-1) → 0 as t → 0
  have hcont : Filter.Tendsto (fun t : ℝ => C * t ^ ((p : ℝ) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => t ^ ((p : ℝ) - 1)) :=
      Real.continuous_rpow_const (by linarith)
    have h0 : (0 : ℝ) ^ ((p : ℝ) - 1) = 0 := Real.zero_rpow (by linarith)
    have := ((hc.tendsto 0).const_mul C)
    rw [h0, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), C * t ^ ((p : ℝ) - 1) < A :=
    hcont (Iio_mem_nhds hApos)
  have ev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2⟩ := (ev1.and ev2).exists
  have hk := key t h2
  have hsplit : t ^ (p : ℝ) = t ^ ((p : ℝ) - 1) * t := by
    rw [← Real.rpow_add_one h2.ne']
    ring_nf
  rw [hsplit] at hk
  have : A ≤ C * t ^ ((p : ℝ) - 1) := by
    have : t * A ≤ t * (C * t ^ ((p : ℝ) - 1)) := by linarith
    exact le_of_mul_le_mul_left this h2
  linarith
