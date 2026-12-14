import OMAStatements.S_mo_41421
import Mathlib
open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
private def G (z : ℝ) := Real.exp (-1 * z^2)
private def F (z : ℝ) := ∫ r in (0:ℝ)..z, G r
private theorem hd (z : ℝ) : HasDerivAt F (G z) z := by
  exact ((show Continuous G by unfold G; fun_prop).integral_hasStrictDerivAt 0 z).hasDerivAt
private theorem hF : ContDiff ℝ ∞ F := by
  apply contDiff_infty_iff_deriv.mpr
  constructor
  · exact fun z => (hd z).differentiableAt
  · have h : deriv F = G := funext fun z => (hd z).deriv
    rw [h]; unfold G; fun_prop
theorem OMA.solution : type_of% @OMA.S_mo_41421.main := by
  let c := Real.sqrt Real.pi / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let u : ℝ × ℝ → ℝ := fun p => F (p.2 / (2 * Real.sqrt p.1)) / c
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    apply ContDiffAt.div _ contDiffAt_const hc.ne'
    apply hF.contDiffAt.comp (t,x)
    apply contDiffAt_snd.div (contDiffAt_const.mul (contDiffAt_fst.sqrt ht.ne'))
    dsimp; positivity
  · intro t ht x hx
    let a := 2 * Real.sqrt t
    have ha : 0 < a := by dsimp [a]; positivity
    have hs := Real.hasDerivAt_sqrt ht.ne'
    have htime := ((hd (x/a)).comp t ((hasDerivAt_const t x).div (hs.const_mul 2) ha.ne')).div_const c
    have hspace (y : ℝ) := ((hd (y/a)).comp y ((hasDerivAt_id y).div_const a)).div_const c
    have he : deriv (fun y => u (t,y)) = fun y => G (y/a) * (1/a) / c := funext fun y => (hspace y).deriv
    have hz := ((hasDerivAt_id x).div_const a).pow 2
    have hg := (((hz.const_mul (-1)).exp.mul_const (1/a)).div_const c).deriv
    rw [he]
    refine htime.deriv.trans (Eq.trans ?_ hg.symm)
    dsimp [a,G,id]
    field_simp <;> ring
  · intro t ht; simp [u,F]
  · intro x hx
    have hs : Tendsto (fun t : ℝ => 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hh : Continuous (fun t : ℝ => 2 * Real.sqrt t) := by fun_prop
        simpa using (hh.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t ht using (by change 0 < 2 * Real.sqrt t; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr ht))
    have htend : Tendsto (fun t : ℝ => x / (2 * Real.sqrt t)) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop hx (r := x) 
    have h := intervalIntegral_tendsto_integral_Ioi 0 (integrable_exp_neg_mul_sq (b := 1) (by norm_num)).integrableOn htend
    rw [integral_gaussian_Ioi 1, div_one] at h
    change Tendsto _ _ (𝓝 c) at h
    simpa only [u,F,G,div_self hc.ne'] using h.div_const c
  · intro h
    have path (k : ℝ) (hk : 0 ≤ k) : Tendsto (fun t : ℝ => (t,k * (2 * Real.sqrt t))) (𝓝[>] 0) (𝓝[Ioi 0 ×ˢ Ici 0] (0,0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hh : Continuous (fun t : ℝ => (t,k * (2 * Real.sqrt t))) := by fun_prop
        simpa using (hh.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨ht,mul_nonneg hk (by positivity)⟩
    have val (k : ℝ) (hk : 0 ≤ k) : F k / c = u (0,0) := by
      apply tendsto_nhds_unique _ (h.tendsto.comp (path k hk))
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change F k / c = F (k * (2 * Real.sqrt t) / (2 * Real.sqrt t)) / c
      rw [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr ht).ne')]
    have hpos : 0 < F 1 := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
      · exact (show Continuous G by unfold G; fun_prop).intervalIntegrable ..
      · intro x hx; exact Real.exp_pos _
      · norm_num
    have h0 := val 0 (by norm_num)
    have h1 := val 1 (by norm_num)
    simp [F] at h0
    linarith [div_pos hpos hc]
