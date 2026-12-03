import OMAStatements.S_oeis_a248520
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter Topology OMA.S_oeis_a248520

namespace OMA.P_oeis_a248520

private noncomputable def ang (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))

private lemma sin_ang_pos {n : ℕ} (hn : 0 < n) : 0 < Real.sin (ang n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.sin_pos_of_pos_of_lt_pi (by unfold ang; positivity)
    ((div_lt_iff₀ (by positivity)).2 (by nlinarith [Real.pi_pos]))

private lemma ang_lim : Tendsto ang atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)).congr fun n => by unfold ang; ring

private lemma sinc_lim {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => Real.sinc (f n)) atTop (𝓝 1) := by
  simpa only [Real.sinc_zero, Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp h

private lemma cot_ratio : Tendsto (fun n : ℕ => Real.cot (ang n) / n) atTop (𝓝 (2 / Real.pi)) := by
  have hc : Tendsto (fun n => Real.cos (ang n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp ang_lim
  have h := (hc.div (sinc_lim ang_lim) one_ne_zero).const_mul (2 / Real.pi)
  rw [div_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : ang n ≠ 0 := by unfold ang; positivity
  have hs := (sin_ang_pos hn).ne'
  change 2 / Real.pi * (Real.cos (ang n) / Real.sinc (ang n)) = Real.cot (ang n) / n
  rw [Real.sinc_of_ne_zero ha, Real.cot_eq_cos_div_sin]
  have hcan : ang n * (2 * (n : ℝ)) = Real.pi := by unfold ang; field_simp
  field_simp [Real.pi_ne_zero, ha, hs, hn']; linear_combination Real.cos (ang n) * hcan

private lemma cot_gap :
    Tendsto (fun n : ℕ => Real.cot (ang (n + 1)) - Real.cot (ang n)) atTop (𝓝 (2 / Real.pi)) := by
  have hnext : Tendsto (fun n : ℕ => ang (n + 1)) atTop (𝓝 0) := ang_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n => ang n - ang (n + 1)) atTop (𝓝 0) := by simpa using ang_lim.sub hnext
  have h := ((sinc_lim hdiff).const_mul (2 / Real.pi)).div ((sinc_lim hnext).mul (sinc_lim ang_lim)) (by norm_num)
  simp only [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ang (n + 1) ≠ 0 := by unfold ang; positivity
  have hb : ang n ≠ 0 := by unfold ang; positivity
  have hsa := (sin_ang_pos (Nat.succ_pos n)).ne'
  have hsb := (sin_ang_pos hn).ne'
  have hsc : Real.pi * (ang n - ang (n + 1)) = 2 * ang (n + 1) * ang n := by
    unfold ang; push_cast; field_simp [Real.pi_ne_zero, hn'.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  have hd : ang n - ang (n + 1) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hsc; exact absurd hsc.symm (by positivity)
  change (2 / Real.pi) * Real.sinc (ang n - ang (n + 1)) / (Real.sinc (ang (n + 1)) * Real.sinc (ang n)) = _
  rw [Real.sinc_of_ne_zero hd, Real.sinc_of_ne_zero ha, Real.sinc_of_ne_zero hb,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hsin : Real.cot (ang (n + 1)) - Real.cot (ang n) =
      Real.sin (ang n - ang (n + 1)) / (Real.sin (ang (n + 1)) * Real.sin (ang n)) := by
    rw [Real.sin_sub, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]; field_simp [hsa, hsb]
  rw [← Real.cot_eq_cos_div_sin, ← Real.cot_eq_cos_div_sin, hsin]
  field_simp [Real.pi_ne_zero, hsa, hsb, ha, hb, hd]
  linear_combination -Real.sin (ang n - ang (n + 1)) * hsc

theorem main_proof : type_of% @OMA.S_oeis_a248520.main := by
  classical
  have hlt1 : 2 / Real.pi < 1 := (div_lt_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hden : 0 < 1 - 2 / Real.pi := by linarith
  have hHlim : Tendsto (fun n : ℕ => (((n : ℤ) - height n : ℤ) : ℝ) / n) atTop (𝓝 (1 - 2 / Real.pi)) := by
    have hlow := cot_ratio.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [sub_zero] at hlow
    have hfl : Tendsto (fun n : ℕ => (height n : ℝ) / n) atTop (𝓝 (2 / Real.pi)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow cot_ratio ?_
        (Eventually.of_forall fun n => div_le_div_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg n))
      filter_upwards [eventually_gt_atTop 0] with n _
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by have := Int.lt_floor_add_one (Real.cot (ang n)); change Real.cot (ang n) - 1 ≤ (⌊Real.cot (ang n)⌋ : ℤ); linarith) (Nat.cast_nonneg n)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hfl).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change 1 - (height n : ℝ) / n = _; push_cast; field_simp
  have hsteps : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℤ) - height (n + 1) = ((n : ℤ) - height n) + if selected n then 1 else 0 := by
    filter_upwards [cot_gap.eventually_const_lt (by positivity : 0 < 2 / Real.pi),
      cot_gap.eventually_lt_const hlt1, eventually_gt_atTop 0] with n lo hi hn
    change 0 < Real.cot (ang (n + 1)) - Real.cot (ang n) at lo
    change Real.cot (ang (n + 1)) - Real.cot (ang n) < 1 at hi
    unfold ang at lo hi
    have lb : height n ≤ height (n + 1) := Int.floor_mono (by linarith)
    have ub : height (n + 1) < height n + 2 := Int.floor_lt.mpr (by
      have := Int.lt_floor_add_one (Real.cot (Real.pi / (2 * (n : ℝ))))
      change Real.cot (Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) < ((⌊Real.cot (Real.pi / (2 * (n : ℝ)))⌋ + 2 : ℤ) : ℝ); push_cast at hi ⊢; linarith)
    rcases (by omega : height (n + 1) = height n ∨ height (n + 1) = height n + 1) with s | s
    · simp [selected, hn, s]; omega
    · simp [selected, hn, s]
  obtain ⟨b, hb⟩ := eventually_atTop.1 hsteps
  have hc_eq : ∀ n ≥ b, (Nat.count selected n : ℤ) = ((n : ℤ) - height n) + ((Nat.count selected b : ℤ) - ((b : ℤ) - height b)) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      rw [Nat.count_succ, Nat.cast_add, hb n hn]
      split_ifs <;> simp_all <;> omega
  have hcnt : Tendsto (fun n : ℕ => (Nat.count selected n : ℝ) / n) atTop (𝓝 (1 - 2 / Real.pi)) := by
    set c : ℤ := (Nat.count selected b : ℤ) - ((b : ℤ) - height b)
    have h := hHlim.add (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    change (((n : ℤ) - height n : ℤ) : ℝ) / n + (c : ℝ) / n = _
    rw [← add_div]; congr 1; exact_mod_cast (hc_eq n hn).symm
  have hinf : (Set.ofPred selected).Infinite := fun hfin => hden.ne' (tendsto_nhds_unique hcnt
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (hfin.toFinset.card : ℝ))
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin n) (Nat.cast_nonneg n))))
  have hrat : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.nth selected n : ℝ)) atTop (𝓝 (1 - 2 / Real.pi)) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hinf] using hcnt.comp (Nat.nth_strictMono hinf).tendsto_atTop
  rw [show Real.pi / (Real.pi - 2) = (1 - 2 / Real.pi)⁻¹ by
    field_simp [Real.pi_ne_zero, hden.ne', (by linarith [Real.pi_gt_three] : Real.pi - 2 ≠ 0)]]
  have hfin := (hrat.inv₀ hden.ne').mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change ((n : ℝ) / (Nat.nth selected n : ℝ))⁻¹ * ((n : ℝ) / ((n : ℝ) + 1)) = _
  rw [inv_div, div_mul_div_cancel₀ hn']

end OMA.P_oeis_a248520

theorem OMA.solution : type_of% @OMA.S_oeis_a248520.main := OMA.P_oeis_a248520.main_proof
