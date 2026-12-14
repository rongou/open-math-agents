import OMAReductions.R_oeis_a279609_R1

namespace A279609
open Real

/-- Uniform slack in the logarithmic part of the H4 derivative estimate. -/
theorem log_margin {s c : ℝ} (hs : 100 ≤ s) (hc : 54 / 100 ≤ c) (hc' : c ≤ 1) :
    log s + (38 / 25) / s ≤ log (s + c) + 1 / (s + c) := by
  have h : 0 < s := by linarith
  have ht : 0 < s + c := by linarith
  have hl := one_sub_inv_le_log_of_pos (div_pos ht h)
  rw [log_div ht.ne' h.ne', inv_div] at hl
  have hr : (38 / 25) / s ≤ (1 + c) / (s + c) := by
    apply (div_le_div_iff₀ h ht).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) h.le]
  have he : (1 + c) / (s + c) = 1 - s / (s + c) + 1 / (s + c) := by
    field_simp
    ring
  linarith [he]

end A279609
namespace A279609
open Real Set
noncomputable def harmonicTerm (n : ℕ) (x : ℝ) : ℝ :=
  1 / (n + 1 : ℝ) - 1 / (n + 1 + x : ℝ)

noncomputable def harmonicExtension (x : ℝ) := ∑' n, harmonicTerm n x

private lemma majorant : Summable (fun n : ℕ => 1 / (n + 1 : ℝ)^2) := by
  simpa [Function.comp_def] using ((summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (Nat.succ_injective))

theorem extension_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt harmonicExtension (∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2) x := by
  apply hasDerivAt_tsum_of_isPreconnected (g := harmonicTerm)
    (g' := fun n y => 1 / (n + 1 + y : ℝ)^2) majorant
    isOpen_Ioi (convex_Ioi (0 : ℝ)).isPreconnected (y₀ := 1)
  · intro n y hy
    have ha : 0 < (n + 1 + y : ℝ) := by have : 0 < y := hy; positivity
    have hd := ((hasDerivAt_id y).const_add (n + 1 : ℝ)).inv ha.ne'
    unfold harmonicTerm
    simpa [one_div, div_eq_mul_inv] using hd.const_sub (1 / (n + 1 : ℝ))
  · intro n y hy
    have : 0 < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) this.le])
  · norm_num
  · apply Summable.of_nonneg_of_le _ _ majorant
    · intro n
      unfold harmonicTerm
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    · intro n
      unfold harmonicTerm
      have ha : 0 < (n + 1 : ℝ) := by positivity
      have hb : 0 < (n + 1 + 1 : ℝ) := by positivity
      field_simp
      nlinarith
  · exact hx
end A279609

namespace A279609
open Real Filter Finset
open scoped Topology
private theorem reciprocal_diff {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / (n + a : ℝ) - 1 / ((n+1 : ℕ) + a : ℝ)) (1/a) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).2 ?_
  · intro n
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  · simp only [Finset.sum_range_sub', Nat.cast_zero, zero_add]
    have h : Tendsto (fun n : ℕ => (n : ℝ) + a) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := 1/a)).sub (tendsto_inv_atTop_zero.comp h)

theorem extension_harmonic (k : ℕ) :
    HasSum (fun n => harmonicTerm n k) ((harmonic k : ℚ) : ℝ) := by
  induction k with
  | zero => simp [harmonicTerm]
  | succ k ih =>
    have hd := reciprocal_diff (a := 1 + (k : ℝ)) (by positivity)
    convert ih.add hd using 1
    · ext n
      unfold harmonicTerm
      push_cast
      try simp only [Pi.add_apply]
      ring_nf
    · rw [harmonic_succ]
      push_cast
      ring

theorem extension_slope_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ (∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2) ∧
    (∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2) ≤ 1/x := by
  have hsum : Summable (fun n : ℕ => 1 / (n + 1 + x : ℝ)^2) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ majorant
    intro n
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.le]
  constructor
  · rw [← (reciprocal_diff (a := x+1) (by positivity)).tsum_eq]
    apply Summable.tsum_le_tsum _ (reciprocal_diff (a := x+1) (by positivity)).summable hsum
    intro n
    push_cast
    have ht : 0 < (n + 1 + x : ℝ) := by positivity
    have hu : 0 < (n + (x+1) : ℝ) := by positivity
    have hv : 0 < (n + 1 + (x+1) : ℝ) := by positivity
    field_simp
    nlinarith [sq_nonneg (n + 1 + x : ℝ)]
  · rw [← (reciprocal_diff hx).tsum_eq]
    apply Summable.tsum_le_tsum _ hsum (reciprocal_diff hx).summable
    intro n
    push_cast
    have ht : 0 < (n + x : ℝ) := by positivity
    have hu : 0 < (n + 1 + x : ℝ) := by positivity
    field_simp
    nlinarith
end A279609


namespace A279609
open Real Set

private theorem gamma_lower : 54 / 100 ≤ eulerMascheroniConstant := by
  apply le_trans _ (eulerMascheroniSeq_lt_eulerMascheroniConstant 16).le
  have hl : log 17 ≤ 284 / 100 := by
    apply (log_le_iff_le_exp (by norm_num)).2
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  unfold eulerMascheroniSeq
  norm_num at *
  linarith

private theorem harmonic_lower {x : ℝ} (hx : 0 < x) :
    log x + eulerMascheroniConstant ≤ harmonicExtension x := by
  let f (t : ℝ) := harmonicExtension t - log t
  have hd {t : ℝ} (ht : 0 < t) := (extension_hasDerivAt ht).sub (hasDerivAt_log ht.ne')
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro t ht
      exact (hd ht).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht
      exact (hd ht).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht
      change deriv (harmonicExtension - log) t ≤ 0
      rw [(hd ht).deriv]
      simpa [one_div] using sub_nonpos.mpr (extension_slope_bounds ht).2
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hn' : 0 < (n : ℝ) := hx.trans hn
  have hh := hm hx hn' hn.le
  have hg := (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  simp [eulerMascheroniSeq', show n ≠ 0 by exact_mod_cast hn'.ne'] at hg
  change harmonicExtension n - log n ≤ harmonicExtension x - log x at hh
  rw [show harmonicExtension n = _ from (extension_harmonic n).tsum_eq] at hh
  linarith

private theorem log_inv_mono {v u : ℝ} (hv : 1 ≤ v) (hu : v ≤ u) :
    log v + 1/v ≤ log u + 1/u := by
  have vp : 0 < v := by linarith
  have up : 0 < u := vp.trans_le hu
  have h := one_sub_inv_le_log_of_pos (div_pos up vp)
  rw [log_div up.ne' vp.ne', inv_div] at h
  have hr : 1/v - 1/u ≤ 1 - v/u := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
  linarith

private theorem exp_slack {s : ℝ} (hs : 100 ≤ s) :
    log s + (3/2)/s ≤ exp s * ((1/50)/s) := by
  have hp : 0 < s := by linarith
  have he := sum_le_exp_of_nonneg hp.le 5
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at he
  have h2 : 10000 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ s+100)]
  have he' : 50*s^2 ≤ exp s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg s), pow_nonneg hp.le 3]
  have hl := log_le_sub_one_of_pos hp
  have hr : (3/2)/s ≤ 1 := (div_le_one hp).2 (by linarith)
  calc
    _ ≤ s := by linarith
    _ ≤ _ := by field_simp; nlinarith
end A279609

namespace A279609
open Real Set Filter
open scoped Topology

noncomputable def profile (s : ℝ) := harmonicExtension (exp s)
noncomputable def envelope (s : ℝ) := profile s + exp (profile s) * log (profile s)
noncomputable def witness (s : ℝ) := envelope (max s 0)

private theorem profile_lower (s : ℝ) : s + eulerMascheroniConstant ≤ profile s := by
  simpa [profile] using harmonic_lower (exp_pos s)

theorem witness_continuous : Continuous witness := by
  apply continuous_iff_continuousAt.2
  intro s
  have hp : ContinuousAt profile (max s 0) :=
    (extension_hasDerivAt (exp_pos _)).continuousAt.comp continuous_exp.continuousAt
  have hpos : 0 < profile (max s 0) := by
    linarith [profile_lower (max s 0), le_max_right s 0, gamma_lower]
  change ContinuousAt (envelope ∘ (fun t : ℝ => max t 0)) s
  apply ContinuousAt.comp (f := fun t : ℝ => max t 0) (g := envelope)
  · exact (hp.add ((Real.continuous_exp.continuousAt.comp hp).mul (hp.log hpos.ne')))
  · exact (continuous_id.continuousAt.max continuous_const.continuousAt)

theorem witness_interp (k : ℕ) (hk : 0 < k) :
    witness (log k) = (harmonic k : ℝ) + exp (harmonic k : ℝ) * log (harmonic k : ℝ) := by
  have h : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  simp [witness,envelope,profile,max_eq_left (log_nonneg h),exp_log (by positivity : 0 < (k : ℝ)),
    harmonicExtension,(extension_harmonic k).tsum_eq]

theorem witness_slope {s : ℝ} (hs : 100 ≤ s) :
    ∃ d, HasDerivAt witness d s ∧ exp s * (exp eulerMascheroniConstant * (log s + (3/2)/s)) ≤ d := by
  let x := exp s
  let u := profile s
  let v := s + eulerMascheroniConstant
  let D := ∑' n : ℕ, 1 / (n + 1 + x : ℝ)^2
  have hx : 0 < x := exp_pos _
  have hv : 1 ≤ v := by dsimp [v]; linarith [gamma_lower]
  have hu : v ≤ u := profile_lower _
  have up : 0 < u := by linarith
  have hd : HasDerivAt profile (D*x) s :=
    (extension_hasDerivAt hx).comp s (hasDerivAt_exp s)
  have he : HasDerivAt envelope (D*x*(1 + exp u * (log u + 1/u))) s := by
    convert hd.add (hd.exp.mul (hd.log up.ne')) using 1 <;> try rfl
    ring
  refine ⟨_, he.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [lt_mem_nhds (by linarith : 0 < s)] with y hy
    simp [witness, max_eq_left hy.le]
  have hh : 1/(x+1) ≤ D := (extension_slope_bounds hx).1
  have hc := log_margin hs gamma_lower (eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num))
  have hl := log_inv_mono hv hu
  have hlog : 0 ≤ log u + 1/u := add_nonneg (log_nonneg (hv.trans hu)) (by positivity)
  have hm : log s + (38/25)/s ≤ log u + 1/u := hc.trans hl
  have hg : x * exp eulerMascheroniConstant ≤ exp u := by
    rw [← exp_add]; exact exp_le_exp.mpr hu
  let A := log s + (3/2)/s
  have hA : 0 ≤ A := add_nonneg (log_nonneg (by linarith)) (by positivity)
  have hmul : exp u * (log u + 1/u) ≥ (x * exp eulerMascheroniConstant) * (log s + (38/25)/s) :=
    mul_le_mul hg hm (by positivity [log_nonneg (by linarith : 1 ≤ s)]) (exp_pos _).le
  have hmain : (x+1)*A ≤ x*(log s + (38/25)/s) := by
    have ht : log s + (38/25)/s = A + (1/50)/s := by dsimp [A]; ring
    rw [ht]; nlinarith [exp_slack hs, show exp s = x from rfl]
  have hx' : 0 < x+1 := by positivity
  calc
    _ = x * (exp eulerMascheroniConstant * A) := rfl
    _ ≤ (1/(x+1)*x) * ((x*exp eulerMascheroniConstant)*(log s + (38/25)/s)) := by
      let B := log s + (38/25)/s
      change x * (_ * A) ≤ (1/(x+1)*x) * ((x*_) * B)
      calc
        _ = (x * exp eulerMascheroniConstant / (x+1)) * ((x+1)*A) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)
        _ = _ := by dsimp only [B]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hh hx.le) (by linarith)
      (by positivity [log_nonneg (by linarith : 1 ≤ s)]) (mul_nonneg ((by positivity : 0 ≤ 1/(x+1)).trans hh) hx.le)
end A279609


theorem OMA.solution : OMA.R_oeis_a279609_R1.H4 :=
  ⟨A279609.witness, A279609.witness_continuous, A279609.witness_interp,
    fun _ hs => A279609.witness_slope hs⟩
