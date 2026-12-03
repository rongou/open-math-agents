import OMAStatements.S_oeis_a030797
import Mathlib

-- Credit: @Air-crypto

open Filter Topology
namespace A030797Rate
open OMA.S_oeis_a030797

private lemma fixedPoint : ∃ L : ℝ, 1 < L ∧ L * Real.log L = 1 := by
  have hc : Continuous (fun t : ℝ => Real.exp t * t) := Real.continuous_exp.mul continuous_id
  obtain ⟨t, ht, he⟩ := (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn)
    (show (1 : ℝ) ∈ Set.Icc (Real.exp 0 * 0) (Real.exp 1 * 1) by
      simp only [mul_zero, mul_one, Set.mem_Icc]
      exact ⟨zero_le_one, Real.one_le_exp_iff.mpr zero_le_one⟩)
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with hz | hpos
    · rw [← hz] at he
      simp at he
    · exact hpos
  exact ⟨Real.exp t, Real.one_lt_exp_iff.mpr ht0, by simpa using he⟩

private lemma stepPos {x : ℝ} (hx : 0 < x) : 0 < step x := by
  unfold step
  positivity

private lemma smallGrowth {x₀ x : ℝ} (hx₀ : 0 < x₀) (hxx : x₀ ≤ x) (hx : x ≤ 1) :
    x₀ / (1 - Real.log x₀) ≤ step x - x := by
  have hxpos := hx₀.trans_le hxx
  have hlog := Real.log_nonpos hxpos.le hx
  have hlog₀ := Real.log_nonpos hx₀.le (hxx.trans hx)
  have hlog_order := Real.log_le_log hx₀ hxx
  have hD : 0 < 1 - Real.log x := by linarith
  have hD₀ : 0 < 1 - Real.log x₀ := by linarith
  have hmul := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hxpos) hxpos.le
  have hnum : x ≤ 1 + x * Real.log x := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hxpos.ne'] at hmul
    linarith
  have he : step x - x = ((1 + x) - x * (1 - Real.log x)) / (1 - Real.log x) := by
    rw [step, abs_of_nonpos hlog, ← sub_eq_add_neg]
    field_simp
  rw [he]
  apply (div_le_div_iff₀ hD₀ hD).2
  have hleft := mul_le_mul_of_nonneg_left (show 1 - Real.log x ≤ 1 - Real.log x₀ by linarith) hx₀.le
  have hright := mul_le_mul_of_nonneg_right (hxx.trans hnum) hD₀.le
  nlinarith only [hleft, hright]

/-- Every positive starting value crosses one in a finite number of steps.
Before the crossing, each step grows by at least x/(1-log x). -/
private lemma reaches_one {x : ℝ} (hx : 0 < x) : ∃ n, 1 ≤ OMA.S_oeis_a030797.sequence x n := by
  by_contra! h
  let d := x / (1 - Real.log x)
  have hd : 0 < d := by
    dsimp [d]
    exact div_pos hx (by linarith [Real.log_nonpos hx.le (h 0).le])
  have hlower : ∀ n : ℕ, x + n * d ≤ OMA.S_oeis_a030797.sequence x n := by
    intro n
    induction n with
    | zero => simp [OMA.S_oeis_a030797.sequence]
    | succ n ih =>
      have hxn : x ≤ OMA.S_oeis_a030797.sequence x n := by
        have hn : 0 ≤ (n : ℝ) * d := by positivity
        linarith
      have hs := smallGrowth hx hxn (h n).le
      change d ≤ step (OMA.S_oeis_a030797.sequence x n) - OMA.S_oeis_a030797.sequence x n at hs
      rw [OMA.S_oeis_a030797.sequence, Nat.cast_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - x) / d)
  have hg := (div_lt_iff₀ hd).mp hN
  linarith [hlower N, h N]

private lemma centeredStep {L y : ℝ} (hL : 1 < L) (hf : L * Real.log L = 1) (hy : 1 ≤ y) :
    step y - L = (y - L - L * Real.log (y / L)) / (1 + Real.log y) := by
  have hLp : 0 < L := by linarith
  have hyp : 0 < y := by linarith
  have hlog := Real.log_nonneg hy
  rw [step, abs_of_nonneg hlog, Real.log_div hyp.ne' hLp.ne']
  field_simp
  linarith

private lemma stepAbove {L y : ℝ} (hL : 1 < L) (hf : L * Real.log L = 1) (hy : 1 ≤ y) :
    L ≤ step y := by
  have hLp : 0 < L := by linarith
  have hyp : 0 < y := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hyp hLp)) hLp.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hLp.ne'] at h
  have hnum : 0 ≤ y - L - L * Real.log (y / L) := by linarith
  have hden : 0 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy]
  have hdelta : 0 ≤ step y - L := by
    rw [centeredStep hL hf hy]
    exact div_nonneg hnum hden
  linarith

private lemma denominator {L y : ℝ} (hL : 1 < L) (hf : L * Real.log L = 1) (hy : L ≤ y) :
    L + 1 ≤ L * (1 + Real.log y) := by
  have hLp : 0 < L := by linarith
  have hmono := mul_le_mul_of_nonneg_left (Real.log_le_log hLp hy) hLp.le
  linarith

private lemma geometricStep {L y : ℝ} (hL : 1 < L) (hf : L * Real.log L = 1) (hy : L ≤ y) :
    step y - L ≤ L / (L + 1) * (y - L) := by
  have hLp : 0 < L := by linarith
  have hy' : 1 ≤ y := hL.le.trans hy
  have hlog := Real.log_nonneg ((le_div_iff₀ hLp).2 (by simpa using hy))
  rw [centeredStep hL hf hy']
  apply (div_le_iff₀ (by linarith [Real.log_nonneg hy'])).2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < L + 1)]
  have h := mul_le_mul_of_nonneg_right (denominator hL hf hy) (sub_nonneg.mpr hy)
  have hn := mul_nonneg (show 0 ≤ (L + 1) * L by positivity) hlog
  nlinarith only [h, hn]

/-- A uniform quadratic error bound for every iterate at or above the fixed point. -/
theorem quadraticStep {L y : ℝ} (hL : 1 < L) (hf : L * Real.log L = 1) (hy : L ≤ y) :
    0 ≤ step y - L ∧ step y - L ≤ (y - L) ^ 2 / (2 * (L + 1)) := by
  have hLp : 0 < L := by linarith
  have hy' : 1 ≤ y := hL.le.trans hy
  refine ⟨sub_nonneg.mpr (stepAbove hL hf hy'), ?_⟩
  let t := y / L - 1
  have ht : 0 ≤ t := by dsimp [t]; exact sub_nonneg.mpr ((le_div_iff₀ hLp).2 (by simpa using hy))
  have ht_eq : 1 + t = y / L := by dsimp [t]; ring
  have hlow := Real.le_log_one_add_of_nonneg ht
  rw [ht_eq] at hlow
  have hbound : t - Real.log (y / L) ≤ t ^ 2 / 2 := by
    have htD : 0 < t + 2 := by linarith
    have hineq : t - Real.log (y / L) ≤ t ^ 2 / (t + 2) := by
      apply (le_div_iff₀ htD).2
      have h := (div_le_iff₀ htD).mp hlow
      nlinarith [h]
    refine hineq.trans ?_
    apply (div_le_div_iff₀ htD (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [mul_nonneg ht (sq_nonneg t)]
  have hty : L * t = y - L := by
    dsimp [t]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hLp.ne']
  have hnum : (y - L - L * Real.log (y / L)) * (2 * L) ≤ (y - L) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * L ^ 2 by positivity)
    rw [← hty]
    nlinarith only [hh]
  rw [centeredStep hL hf hy']
  have hD : 0 < 1 + Real.log y := by linarith [Real.log_nonneg hy']
  apply (div_le_div_iff₀ hD (by positivity)).2
  let N := y - L - L * Real.log (y / L)
  have hN : 0 ≤ N := by
    have hu := Real.log_le_sub_one_of_pos (div_pos (show 0 < y by linarith) hLp)
    have hh := mul_le_mul_of_nonneg_left hu hLp.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hLp.ne'] at hh
    dsimp [N]; linarith
  have hm := mul_le_mul_of_nonneg_left (denominator hL hf hy) (show 0 ≤ 2 * N by positivity)
  have hn := mul_le_mul_of_nonneg_right hnum hD.le
  change N * (2 * (L + 1)) ≤ _
  change N * (2 * L) ≤ (y - L) ^ 2 at hnum
  nlinarith only [hm, hn]

/-- For all positive initial values, the tail converges and obeys the same
quadratic error bound regardless of the starting point. -/
theorem convergesWithRate {x : ℝ} (hx : 0 < x) :
    ∃ L : ℝ, 1 < L ∧ L * Real.log L = 1 ∧ Tendsto (OMA.S_oeis_a030797.sequence x) atTop (𝓝 L) ∧
      ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
        0 ≤ OMA.S_oeis_a030797.sequence x (n + 1) - L ∧
        OMA.S_oeis_a030797.sequence x (n + 1) - L ≤ (OMA.S_oeis_a030797.sequence x n - L) ^ 2 / (2 * (L + 1)) := by
  obtain ⟨L, hL, hf⟩ := fixedPoint
  obtain ⟨m, hm⟩ := reaches_one hx
  let w := fun n : ℕ => OMA.S_oeis_a030797.sequence x (n + (m + 1))
  have h0 : L ≤ w 0 := by
    change L ≤ OMA.S_oeis_a030797.sequence x (0 + (m + 1))
    rw [Nat.zero_add, OMA.S_oeis_a030797.sequence]
    exact stepAbove hL hf hm
  have hw : ∀ n : ℕ, w (n + 1) = step (w n) := by
    intro n
    change OMA.S_oeis_a030797.sequence x (n + 1 + (m + 1)) = _
    rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega, OMA.S_oeis_a030797.sequence]
  have hAbove : ∀ n, L ≤ w n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hw]; exact stepAbove hL hf (hL.le.trans ih)
  let r : ℝ := L / (L + 1)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < 1 := by dsimp [r]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hgeom : ∀ n, w n - L ≤ r ^ n * (w 0 - L) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hw, pow_succ]
      exact (geometricStep hL hf (hAbove n)).trans (by
        have hh := mul_le_mul_of_nonneg_left ih hr₀
        change r * (w n - L) ≤ _
        simpa only [mul_left_comm r, mul_assoc] using hh)
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).mul_const (w 0 - L)
  have hwlim : Tendsto w atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hpow)
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hAbove n))]
    exact hgeom n
  refine ⟨L, hL, hf, (tendsto_add_atTop_iff_nat (m + 1)).mp hwlim, m + 1, ?_⟩
  intro n hn
  have hn' : n - (m + 1) + (m + 1) = n := Nat.sub_add_cancel hn
  have hh := hAbove (n - (m + 1))
  simp only [w, hn'] at hh
  simpa only [OMA.S_oeis_a030797.sequence] using quadraticStep hL hf hh

/-- A start strictly between 1/e and 1 reaches the limit in one step. -/
theorem oneStepExact {L : ℝ} (hL : 1 < L) (hf : L * Real.log L = 1) :
    ∃ x ∈ Set.Ioo (1 / Real.exp 1) 1, step x = L := by
  have hL2 : L < 2 := by
    by_contra! h
    have hlog : (2 : ℝ) / 3 ≤ Real.log 2 := by
      have hb := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
      norm_num at hb ⊢
      exact hb
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h
    have hm := mul_le_mul_of_nonneg_left (hlog.trans hh) (show 0 ≤ L by linarith)
    linarith
  let a : ℝ := 1 / Real.exp 1
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    exact (div_lt_one (Real.exp_pos _)).2 (Real.one_lt_exp_iff.mpr (by norm_num))
  have hstepa : step a < L := by
    have halog : Real.log a = -1 := by simp [a, one_div]
    rw [step, halog, abs_neg, abs_one]
    linarith
  have hstep1 : step 1 = 2 := by norm_num [step]
  have hc : ContinuousOn step (Set.Icc a 1) := by
    unfold step
    refine (continuousOn_const.add continuousOn_id).div
      (continuousOn_const.add (Real.continuousOn_log.mono ?_).abs) ?_
    · intro y hy
      exact (ha.trans_le hy.1).ne'
    · intro y hy
      positivity
  obtain ⟨x, hx, hxe⟩ := (intermediate_value_Icc ha1.le hc)
    (show L ∈ Set.Icc (step a) (step 1) from ⟨hstepa.le, hstep1 ▸ hL2.le⟩)
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, hxe⟩
  · intro h
    rw [← h] at hxe
    exact hstepa.ne hxe
  · intro h
    rw [h, hstep1] at hxe
    exact hL2.ne hxe.symm

end A030797Rate

theorem OMA.solution : type_of% @OMA.S_oeis_a030797.main := by
  intro x hx _
  obtain ⟨L, hL, hf, hconv, _⟩ := A030797Rate.convergesWithRate hx
  exact ⟨L, hL, hf, hconv⟩
