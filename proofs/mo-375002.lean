import OMAStatements.S_mo_375002
import Mathlib

-- Problem: mo-375002
-- Upstream: https://mathoverflow.net/questions/375002
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_375002

open OMA.S_mo_375002
open Set Filter

theorem series_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x ^ (k + 1) / ((k + 1 : ℕ) * (k + 1).factorial : ℝ)) := by
  have h : Summable (fun k : ℕ => x ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial x)
  refine h.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
  apply div_le_div_of_nonneg_left (by positivity)
  · positivity
  · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ((k + 1).factorial : ℝ))

theorem li_strict {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    logIntegral x < logIntegral y := by
  have hlx := Real.log_pos hx
  have hly := Real.log_lt_log (by linarith : 0 < x) hxy
  have hlog := Real.log_lt_log hlx hly
  have ht := (series_summable hlx.le).tsum_le_tsum
      (fun k => div_le_div_of_nonneg_right (pow_le_pow_left₀ hlx.le hly.le _) (by positivity))
      (series_summable (hlx.trans hly).le)
  unfold logIntegral
  linarith

theorem error_bound {c b x : ℝ} (hc : 1 < c) (hcx : c ≤ x) (hxb : x ≤ b) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| ≤
      (Nat.primeCounting ⌊b⌋₊ : ℝ) + |logIntegral c| + |logIntegral b| := by
  have hpc : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hxb)
  have h0 : 0 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by positivity
  have hl : logIntegral c ≤ logIntegral x := by
    rcases hcx.eq_or_lt with h | h
    · rw [h]
    · exact (li_strict hc h).le
  have hu : logIntegral x ≤ logIntegral b := by
    rcases hxb.eq_or_lt with h | h
    · rw [h]
    · exact (li_strict (hc.trans_le hcx) h).le
  apply abs_le.mpr; constructor <;> linarith [le_abs_self (logIntegral b), neg_le_abs (logIntegral c),
    abs_nonneg (logIntegral c), abs_nonneg (logIntegral b)]

theorem upper {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → IsGLB (cutoffs n) (a n))
    {c : ℝ} (hc : Real.exp 1 < c) :
    ∀ᶠ n : ℕ in atTop, a n ≤ c := by
  have hne : (cutoffs 1).Nonempty := by
    by_contra hn
    have hl : a 1 + 1 ∈ lowerBounds (cutoffs 1) := by
      intro y hy
      exact (hn ⟨y, hy⟩).elim
    have hh := (ha 1 (by decide)).2 hl
    linarith
  obtain ⟨b, hb⟩ := hne
  change 1 < b ∧ ∀ x : ℝ, b ≤ x → 0 < margin 1 x at hb
  let B := max b c
  have hc1 : 1 < c := by linarith [Real.exp_one_gt_two]
  have hlog : 1 < Real.log c := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) hc
  have hd : 0 < 8 * Real.pi := by positivity
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 (by linarith)
  let C : ℝ := (Nat.primeCounting ⌊B⌋₊ : ℝ) + |logIntegral c| + |logIntegral B|
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hlog).eventually_gt_atTop (C * (8 * Real.pi) / Real.sqrt c)
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  apply (ha n (by omega)).1
  change 1 < c ∧ ∀ x : ℝ, c ≤ x → 0 < margin n x
  refine ⟨hc1, fun x hx => ?_⟩
  have hxl : Real.log c ≤ Real.log x := Real.log_le_log (by linarith) hx
  have hxl1 : 1 ≤ Real.log x := hlog.le.trans hxl
  by_cases hxb : x ≤ B
  · have hbound := error_bound hc1 hx hxb
    have hg : C < Real.sqrt c * Real.log c ^ n / (8 * Real.pi) := by
      apply (lt_div_iff₀ hd).2
      have hh := (div_lt_iff₀ hs).1 hn
      simpa only [mul_comm (Real.sqrt c)] using hh
    have hm : Real.sqrt c * Real.log c ^ n ≤ Real.sqrt x * Real.log x ^ n :=
      mul_le_mul (Real.sqrt_le_sqrt hx) (pow_le_pow_left₀ (by linarith) hxl n)
        (by positivity) (Real.sqrt_nonneg _)
    have hm' := div_le_div_of_nonneg_right hm hd.le
    change 0 < Real.sqrt x * Real.log x ^ n / (8 * Real.pi) - _
    change _ ≤ C at hbound
    linarith
  · have hpos := hb.2 x (le_trans (le_max_left _ _) (le_of_not_ge hxb))
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxl1 hn1) (Real.sqrt_nonneg x)
    have hm' := div_le_div_of_nonneg_right hm hd.le
    unfold margin at hpos ⊢
    linarith

theorem bad_point {r : ℝ} (hr : r < Real.exp 1) :
    ∃ x : ℝ, r < x ∧ 1 < x ∧ x < Real.exp 1 ∧
      0 < |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| := by
  have hm : max r 2 < Real.exp 1 := max_lt hr Real.exp_one_gt_two
  obtain ⟨x, hx, hx'⟩ := exists_between hm
  obtain ⟨y, hy, hy'⟩ := exists_between hx'
  have hx2 : 2 < x := (le_max_right _ _).trans_lt hx
  have hy2 : 2 < y := hx2.trans hy
  have hx3 := hx'.trans Real.exp_one_lt_three
  have hy3 := hy'.trans Real.exp_one_lt_three
  have hfx : ⌊x⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).2 (by norm_num; constructor <;> linarith)
  have hfy : ⌊y⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).2 (by norm_num; constructor <;> linarith)
  have hlu := li_strict (by linarith : 1 < x) hy
  by_cases h : (Nat.primeCounting 2 : ℝ) = logIntegral x
  · refine ⟨y, (le_max_left _ _).trans_lt (hx.trans hy), by linarith, hy', ?_⟩
    rw [hfy, h]
    exact abs_pos.mpr (by linarith)
  · refine ⟨x, (le_max_left _ _).trans_lt hx, by linarith, hx', ?_⟩
    rw [hfx]
    exact abs_pos.mpr (sub_ne_zero.mpr h)

theorem lower {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → IsGLB (cutoffs n) (a n))
    {r : ℝ} (hr : r < Real.exp 1) :
    ∀ᶠ n : ℕ in atTop, r ≤ a n := by
  obtain ⟨x, hrx, hx, hxe, he⟩ := bad_point hr
  have hl := Real.log_pos hx
  have hl1 : Real.log x < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by linarith) hxe
  have hd : 0 < 8 * Real.pi := by positivity
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  let E := |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x|
  have hE : 0 < E := he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hl1).eventually_lt_const
    (show 0 < E * (8 * Real.pi) / Real.sqrt x by positivity)
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hbad : margin n x ≤ 0 := by
    have hh := (lt_div_iff₀ hs).1 hn
    have hh' : Real.sqrt x * Real.log x ^ n / (8 * Real.pi) < E := by
      apply (div_lt_iff₀ hd).2
      simpa only [mul_comm (Real.sqrt x)] using hh
    unfold margin
    change _ - E ≤ 0
    linarith
  apply le_trans hrx.le
  apply (ha n (by omega)).2
  intro y hy
  change 1 < y ∧ ∀ z : ℝ, y ≤ z → 0 < margin n z at hy
  by_contra h
  exact (not_lt_of_ge hbad) (hy.2 x (le_of_lt (lt_of_not_ge h)))

end OMA.Aux_mo_375002

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_375002.main := by
  intro a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu := OMA.Aux_mo_375002.upper ha (show Real.exp 1 < Real.exp 1 + ε / 2 by linarith)
  have hl := OMA.Aux_mo_375002.lower ha (show Real.exp 1 - ε / 2 < Real.exp 1 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.and hl)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hup, hlo⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
