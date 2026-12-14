-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_504613

open scoped Real BigOperators Topology
open MeasureTheory Filter

namespace MO504613

/-!
## Section 1: Disjoint-support elements in l1(Z)

We construct f, g in l1(Z) whose Fourier transforms on AddCircle (2 * pi) are
phi(x) = max(cos x, 0)^3 and phi(x + pi) = max(-cos x, 0)^3. Since phi is C^2
and 2*pi-periodic, integration by parts gives O(1 / n^2) decay for its Fourier
coefficients. Their pointwise product vanishes everywhere, so f * g = 0, while
f_hat(1) = phi(0) = 1 and g_hat(-1) = phi(0) = 1.
-/

private noncomputable def posPow3 (t : ℝ) : ℝ := (max t 0) ^ 3
private noncomputable def posPow2 (t : ℝ) : ℝ := (max t 0) ^ 2
private noncomputable def posPow1 (t : ℝ) : ℝ := max t 0

private lemma hasDerivAt_posPow2 (t : ℝ) : HasDerivAt posPow2 (2 * posPow1 t) t := by
  by_cases ht : 0 < t
  · have h_ev : posPow2 =ᶠ[nhds t] (fun x => x ^ 2) := by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [posPow2, max_eq_left hx.le]
    have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hval : 2 * posPow1 t = 2 * t := by simp [posPow1, max_eq_left ht.le]
    rw [hval]
    exact hd.congr_of_eventuallyEq h_ev
  · have ht' : t ≤ 0 := not_lt.mp ht
    by_cases ht0 : t < 0
    · have h_ev : posPow2 =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds ht0] with x hx
        simp [posPow2, max_eq_right hx.le]
      have hval : 2 * posPow1 t = 0 := by simp [posPow1, max_eq_right ht0.le]
      rw [hval]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
    · have hteq : t = 0 := le_antisymm ht' (not_lt.mp ht0)
      subst hteq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [posPow2, posPow1, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, zero_add, mul_zero]
      refine squeeze_zero_norm (a := fun x : ℝ => |x|) ?_ ?_
      · intro x
        by_cases hx : 0 ≤ x
        · rw [max_eq_left hx, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
            abs_of_nonneg hx]
          by_cases hx0 : x = 0
          · simp [hx0]
          · field_simp; exact le_rfl
        · have hx' : x ≤ 0 := le_of_not_ge hx
          simp [max_eq_right hx']
      · have ht0 : Tendsto (fun x : ℝ => |x|) (nhds 0) (nhds 0) := by
          simpa using continuous_abs.tendsto (0 : ℝ)
        exact ht0.mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_posPow3 (t : ℝ) : HasDerivAt posPow3 (3 * posPow2 t) t := by
  by_cases ht : 0 < t
  · have h_ev : posPow3 =ᶠ[nhds t] (fun x => x ^ 3) := by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [posPow3, max_eq_left hx.le]
    have hd : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hval : 3 * posPow2 t = 3 * t ^ 2 := by simp [posPow2, max_eq_left ht.le]
    rw [hval]
    exact hd.congr_of_eventuallyEq h_ev
  · have ht' : t ≤ 0 := not_lt.mp ht
    by_cases ht0 : t < 0
    · have h_ev : posPow3 =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds ht0] with x hx
        simp [posPow3, max_eq_right hx.le]
      have hval : 3 * posPow2 t = 0 := by simp [posPow2, max_eq_right ht0.le]
      rw [hval]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
    · have hteq : t = 0 := le_antisymm ht' (not_lt.mp ht0)
      subst hteq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [posPow3, posPow2, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, zero_add, mul_zero]
      refine squeeze_zero_norm (a := fun x : ℝ => x ^ 2) ?_ ?_
      · intro x
        by_cases hx : 0 ≤ x
        · rw [max_eq_left hx, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
            abs_of_nonneg hx]
          by_cases hx0 : x = 0
          · simp [hx0]
          · field_simp; exact le_rfl
        · have hx' : x ≤ 0 := le_of_not_ge hx
          simp [max_eq_right hx']
          positivity
      · have ht0 : Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by
          simpa using (continuous_pow 2).tendsto (0 : ℝ)
        exact ht0.mono_left nhdsWithin_le_nhds

private noncomputable def phi (x : ℝ) : ℝ := posPow3 (Real.cos x)
private noncomputable def phi' (x : ℝ) : ℝ := -3 * posPow2 (Real.cos x) * Real.sin x
private noncomputable def phi'' (x : ℝ) : ℝ :=
  6 * posPow1 (Real.cos x) * (Real.sin x) ^ 2 - 3 * posPow2 (Real.cos x) * Real.cos x

private lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (phi' x) x := by
  have h := (hasDerivAt_posPow3 (Real.cos x)).comp x (Real.hasDerivAt_cos x)
  have heq : 3 * posPow2 (Real.cos x) * -Real.sin x = phi' x := by unfold phi'; ring
  rwa [heq] at h

private lemma hasDerivAt_phi' (x : ℝ) : HasDerivAt phi' (phi'' x) x := by
  have h1 : HasDerivAt (fun t => posPow2 (Real.cos t))
      (2 * posPow1 (Real.cos x) * -Real.sin x) x :=
    (hasDerivAt_posPow2 (Real.cos x)).comp x (Real.hasDerivAt_cos x)
  have h2 : HasDerivAt (fun t => -3 * posPow2 (Real.cos t))
      (-3 * (2 * posPow1 (Real.cos x) * -Real.sin x)) x :=
    h1.const_mul (-3)
  have h3 := h2.mul (Real.hasDerivAt_sin x)
  have heq : -3 * (2 * posPow1 (Real.cos x) * -Real.sin x) * Real.sin x +
      -3 * posPow2 (Real.cos x) * Real.cos x = phi'' x := by unfold phi''; ring
  rwa [heq] at h3

private lemma continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi x).continuousAt

private lemma continuous_phi' : Continuous phi' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi' x).continuousAt

private lemma continuous_phi'' : Continuous phi'' := by
  unfold phi'' posPow1 posPow2
  fun_prop

private lemma phi_periodic : Function.Periodic phi (2 * Real.pi) := by
  intro x; simp [phi, Real.cos_add_two_pi]

private lemma phi'_periodic : Function.Periodic phi' (2 * Real.pi) := by
  intro x; simp [phi', Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma phi_mul_shift_pi (x : ℝ) : phi x * phi (x + Real.pi) = 0 := by
  simp only [phi, posPow3, Real.cos_add_pi]
  rcases le_total (Real.cos x) 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_right (neg_nonpos.mpr h)]

private lemma norm_phi''_le (x : ℝ) : ‖(phi'' x : ℂ)‖ ≤ 9 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have hs : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have hp1 : 0 ≤ max (Real.cos x) 0 ∧ max (Real.cos x) 0 ≤ 1 :=
    ⟨le_max_right _ _, max_le (le_trans (le_abs_self _) hc) zero_le_one⟩
  have hp2 : 0 ≤ (max (Real.cos x) 0) ^ 2 ∧ (max (Real.cos x) 0) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, by nlinarith [hp1.1, hp1.2]⟩
  have hs2 : 0 ≤ (Real.sin x) ^ 2 ∧ (Real.sin x) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, by nlinarith [abs_le.mp hs]⟩
  have hc_bounds := abs_le.mp hc
  rw [abs_le]
  unfold phi'' posPow1 posPow2
  constructor <;> nlinarith [hp1.1, hp1.2, hp2.1, hp2.2, hs2.1, hs2.2, hc_bounds.1, hc_bounds.2]

private lemma exists_fg_disjoint :
    ∃ f g : lp (fun _ : ℤ => ℂ) 1,
      (∀ n : ℤ, (0 : ℂ) = ∑' k : ℤ, f k * g (n - k)) ∧
      (∑' k : ℤ, f k) = 1 ∧
      (∑' k : ℤ, g k * (-1 : ℂ) ^ k) = 1 := by
  have h02pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT : Fact (0 < 2 * Real.pi) := ⟨h02pi⟩
  have hphi_bd0 : (phi 0 : ℂ) = (phi (2 * Real.pi) : ℂ) := by
    have := phi_periodic 0; simp at this; simp [this]
  let phiC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) 0 (fun x => (phi x : ℂ)),
      AddCircle.liftIoc_zero_continuous hphi_bd0
        (Complex.continuous_ofReal.comp continuous_phi).continuousOn⟩
  have hphiC_coe : ∀ x : ℝ, phiC (x : AddCircle (2 * Real.pi)) = (phi x : ℂ) := by
    intro x
    have hmem := AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0) (y := (x : AddCircle (2 * Real.pi)))
    set y := AddCircle.equivIoc (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi))
    have hval : phiC (x : AddCircle (2 * Real.pi)) = (phi y.1 : ℂ) := rfl
    rw [hval]
    rw [QuotientAddGroup.eq] at hmem
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    have hy : x = y.1 + (k : ℝ) * (2 * Real.pi) := by
      simp only [zsmul_eq_mul] at hk
      linarith
    have hper := phi_periodic.int_mul k y.1
    rw [← hy] at hper
    rw [hper]
  let f_seq : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi) phiC
  have hnorm_fourier : ∀ (n : ℤ) (z : AddCircle (2 * Real.pi)), ‖(fourier n z : ℂ)‖ = 1 := by
    intro n z; rw [fourier_apply, Circle.norm_coe]
  have hf_eq_on : ∀ n : ℤ, f_seq n = fourierCoeffOn h02pi (fun x => (phi x : ℂ)) n := by
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero]
    have h1 := fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) phiC n 0
    rw [zero_add] at h1
    change fourierCoeff (T := 2 * Real.pi) phiC n = _
    rw [h1]
    congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [hphiC_coe x]
  have hf_bound : ∀ n : ℤ, n ≠ 0 → ‖f_seq n‖ ≤ 9 / ((n : ℝ) ^ 2) := by
    intro n hn
    rw [hf_eq_on n]
    have h1 := fourierCoeffOn_of_hasDerivAt h02pi hn
      (f := fun x => (phi x : ℂ)) (f' := fun x => (phi' x : ℂ))
      (fun x _ => (hasDerivAt_phi x).ofReal_comp)
      ((Complex.continuous_ofReal.comp continuous_phi').intervalIntegrable _ _)
    have h2 := fourierCoeffOn_of_hasDerivAt h02pi hn
      (f := fun x => (phi' x : ℂ)) (f' := fun x => (phi'' x : ℂ))
      (fun x _ => (hasDerivAt_phi' x).ofReal_comp)
      ((Complex.continuous_ofReal.comp continuous_phi'').intervalIntegrable _ _)
    have hphi_bd : (phi (2 * Real.pi) : ℂ) - (phi 0 : ℂ) = 0 := by rw [← hphi_bd0, sub_self]
    have hphi'_bd : (phi' (2 * Real.pi) : ℂ) - (phi' 0 : ℂ) = 0 := by
      have := phi'_periodic 0; simp at this; simp [this]
    rw [hphi_bd, mul_zero, zero_sub, h2, hphi'_bd, mul_zero, zero_sub] at h1
    have hfac : f_seq n = -(1 / (n : ℂ) ^ 2) * fourierCoeffOn h02pi (fun x => (phi'' x : ℂ)) n := by
      rw [hf_eq_on n, h1]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      field_simp
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [← hf_eq_on n, hfac, norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_intCast]
    have hc'' : ‖fourierCoeffOn h02pi (fun x => (phi'' x : ℂ)) n‖ ≤ 9 := by
      rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr h02pi)]
      have hint : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (x : AddCircle (2 * Real.pi)) • (phi'' x : ℂ)‖ ≤
          9 * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (C := 9) ?_
        intro x _
        rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
        exact norm_phi''_le x
      rw [sub_zero, abs_of_pos h02pi] at hint
      calc (1 / (2 * Real.pi)) * ‖∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-n) (x : AddCircle (2 * Real.pi)) • (phi'' x : ℂ)‖
          ≤ (1 / (2 * Real.pi)) * (9 * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr h02pi.le)
        _ = 9 := by field_simp
    calc 1 / |(n : ℝ)| ^ 2 * ‖fourierCoeffOn h02pi (fun x => (phi'' x : ℂ)) n‖
        ≤ 1 / |(n : ℝ)| ^ 2 * 9 := mul_le_mul_of_nonneg_left hc'' (by positivity)
      _ = 9 / (n : ℝ) ^ 2 := by rw [sq_abs]; ring
  have hf_summable_norm : Summable (fun n : ℤ => ‖f_seq n‖) := by
    have hnat : Summable (fun n : ℕ => (9 : ℝ) / ((n : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 9).congr fun n => by ring
    have hint : Summable (fun n : ℤ => (9 : ℝ) / ((n : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨by simpa using hnat, ?_⟩
      simpa [neg_sq] using hnat
    refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => (9 : ℝ) / ((n : ℝ) ^ 2)) hint ?_
    have hne0 : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := by
      rw [Filter.eventually_cofinite]
      simp
    filter_upwards [hne0] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hf_bound n hn
  have hf_summable : Summable f_seq := hf_summable_norm.of_norm
  have hf_mem : Memℓp f_seq 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [hf_summable_norm]
  let f : lp (fun _ : ℤ => ℂ) 1 := ⟨f_seq, hf_mem⟩
  let g_seq : ℤ → ℂ := fun n => f_seq n * (-1 : ℂ) ^ n
  have hg_summable_norm : Summable (fun n : ℤ => ‖g_seq n‖) :=
    hf_summable_norm.congr fun n => by simp [g_seq, norm_zpow]
  have hg_mem : Memℓp g_seq 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [hg_summable_norm]
  let g : lp (fun _ : ℤ => ℂ) 1 := ⟨g_seq, hg_mem⟩
  have hf_hasSum : ∀ x : ℝ,
      HasSum (fun n : ℤ => f_seq n * fourier n (x : AddCircle (2 * Real.pi))) (phi x : ℂ) := by
    intro x
    have h := has_pointwise_sum_fourier_series_of_summable hf_summable (x : AddCircle (2 * Real.pi))
    simpa [smul_eq_mul, hphiC_coe x] using h
  have hf_fourier_shift : ∀ (n : ℤ) (x : ℝ),
      fourier n ((x + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (-1 : ℂ) ^ n * fourier n (x : AddCircle (2 * Real.pi)) := by
    intro n x
    simp only [fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h1 : 2 * ↑Real.pi * Complex.I * ↑n * ↑(x + Real.pi) / ↑(2 * Real.pi) =
        (n : ℂ) * (Real.pi * Complex.I) +
          2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑(2 * Real.pi) := by
      push_cast; field_simp; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hg_hasSum : ∀ x : ℝ,
      HasSum (fun n : ℤ => g_seq n * fourier n (x : AddCircle (2 * Real.pi)))
        (phi (x + Real.pi) : ℂ) := by
    intro x
    have h := hf_hasSum (x + Real.pi)
    refine h.congr_fun fun n => ?_
    rw [hf_fourier_shift]
    simp only [g_seq]; ring
  have hf_sum1 : (∑' k : ℤ, f k) = 1 := by
    have h := hf_hasSum 0
    have hphi0 : (phi 0 : ℂ) = 1 := by simp [phi, posPow3]
    have h0 : (fun n : ℤ => f_seq n * fourier n ((0 : ℝ) : AddCircle (2 * Real.pi))) = f_seq := by
      ext n; simp
    rw [h0, hphi0] at h
    exact h.tsum_eq
  have hg_sum1 : (∑' k : ℤ, g k * (-1 : ℂ) ^ k) = 1 := by
    have heq : (fun k : ℤ => g k * (-1 : ℂ) ^ k) = fun k => f k := by
      ext k
      change f_seq k * (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = f_seq k
      rw [mul_assoc, ← mul_zpow]
      norm_num
    rw [heq]
    exact hf_sum1
  let c_seq : ℤ → ℂ := fun n => ∑' k : ℤ, f_seq k * g_seq (n - k)
  let eqv : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨n, k⟩ => by ext <;> simp }
  have hprod_norm_summable : Summable (fun p : ℤ × ℤ => ‖f_seq p.1‖ * ‖g_seq p.2‖) :=
    hf_summable_norm.mul_of_nonneg hg_summable_norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hreidx_norm : Summable (fun q : ℤ × ℤ => ‖f_seq q.2‖ * ‖g_seq (q.1 - q.2)‖) :=
    (eqv.symm.summable_iff).mpr hprod_norm_summable
  have hinner_norm : ∀ n : ℤ, Summable (fun k : ℤ => ‖f_seq k‖ * ‖g_seq (n - k)‖) := fun n =>
    hreidx_norm.prod_factor n
  have hc_summable_norm : Summable (fun n : ℤ => ‖c_seq n‖) := by
    have hsum_n : Summable (fun n : ℤ => ∑' k : ℤ, ‖f_seq k‖ * ‖g_seq (n - k)‖) :=
      hreidx_norm.prod
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_n
    have hkn : Summable (fun k : ℤ => ‖f_seq k * g_seq (n - k)‖) :=
      (hinner_norm n).congr fun k => (norm_mul _ _).symm
    calc ‖c_seq n‖ ≤ ∑' k : ℤ, ‖f_seq k * g_seq (n - k)‖ := norm_tsum_le_tsum_norm hkn
      _ = ∑' k : ℤ, ‖f_seq k‖ * ‖g_seq (n - k)‖ := tsum_congr fun k => norm_mul _ _
  have hc_fourier_zero : ∀ z : AddCircle (2 * Real.pi),
      (∑' n : ℤ, c_seq n * fourier n z) = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    let z₀ : AddCircle (2 * Real.pi) := (x : AddCircle (2 * Real.pi))
    have hfn : Summable (fun k : ℤ => ‖f_seq k * fourier k z₀‖) :=
      hf_summable_norm.congr fun k => by rw [norm_mul, hnorm_fourier, mul_one]
    have hgn : Summable (fun m : ℤ => ‖g_seq m * fourier m z₀‖) :=
      hg_summable_norm.congr fun m => by rw [norm_mul (g_seq m), hnorm_fourier, mul_one]
    have hprod_sum : Summable (fun p : ℤ × ℤ =>
        (f_seq p.1 * fourier p.1 z₀) * (g_seq p.2 * fourier p.2 z₀)) := by
      refine Summable.of_norm ?_
      refine hprod_norm_summable.congr fun p => ?_
      rw [norm_mul (f_seq p.1 * _), norm_mul (f_seq p.1), norm_mul (g_seq p.2),
        hnorm_fourier, hnorm_fourier, mul_one, mul_one]
    have hmul : (∑' k : ℤ, f_seq k * fourier k z₀) *
        (∑' m : ℤ, g_seq m * fourier m z₀) = 0 := by
      rw [(hf_hasSum x).tsum_eq, (hg_hasSum x).tsum_eq]
      exact_mod_cast phi_mul_shift_pi x
    have htsum_eq : (∑' n : ℤ, c_seq n * fourier n z₀) =
        (∑' k : ℤ, f_seq k * fourier k z₀) * (∑' m : ℤ, g_seq m * fourier m z₀) := by
      let A : ℤ → ℂ := fun k => f_seq k * fourier k z₀
      let B : ℤ → ℂ := fun m => g_seq m * fourier m z₀
      change (∑' n : ℤ, c_seq n * fourier n z₀) = (∑' k : ℤ, A k) * (∑' m : ℤ, B m)
      rw [tsum_mul_tsum_of_summable_norm hfn hgn]
      have hreidx_eq : (∑' p : ℤ × ℤ, A p.1 * B p.2) =
          ∑' q : ℤ × ℤ, A q.2 * B (q.1 - q.2) :=
        (eqv.symm.tsum_eq (fun p : ℤ × ℤ => A p.1 * B p.2)).symm
      rw [hreidx_eq]
      have hreidx : Summable (fun q : ℤ × ℤ => A q.2 * B (q.1 - q.2)) :=
        eqv.symm.summable_iff (f := fun p : ℤ × ℤ => A p.1 * B p.2) |>.mpr hprod_sum
      rw [hreidx.tsum_prod' hreidx.prod_factor]
      refine tsum_congr fun n => ?_
      simp only [c_seq, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      have hfadd : fourier k z₀ * fourier (n - k) z₀ = fourier n z₀ := by
        rw [← fourier_add]
        simp [add_sub_cancel]
      calc f_seq k * g_seq (n - k) * fourier n z₀
          = f_seq k * g_seq (n - k) * (fourier k z₀ * fourier (n - k) z₀) := by rw [hfadd]
        _ = A k * B (n - k) := by simp only [A, B]; ring
    exact htsum_eq.trans hmul
  have hc_zero : ∀ n₀ : ℤ, (0 : ℂ) = c_seq n₀ := by
    intro n₀
    have hint0 : (∫ z : AddCircle (2 * Real.pi),
        fourier (-n₀) z * (∑' n : ℤ, c_seq n * fourier n z) ∂AddCircle.haarAddCircle) = 0 := by
      simp_rw [hc_fourier_zero, mul_zero]
      simp
    have hrewrite : (fun z : AddCircle (2 * Real.pi) =>
        fourier (-n₀) z * (∑' n : ℤ, c_seq n * fourier n z)) =
        fun z => ∑' n : ℤ, fourier (-n₀) z * (c_seq n * fourier n z) := by
      ext z; rw [tsum_mul_left]
    rw [hrewrite] at hint0
    have hswap : (∫ z : AddCircle (2 * Real.pi),
        ∑' n : ℤ, fourier (-n₀) z * (c_seq n * fourier n z) ∂AddCircle.haarAddCircle) =
        ∑' n : ℤ, ∫ z : AddCircle (2 * Real.pi),
          fourier (-n₀) z * (c_seq n * fourier n z) ∂AddCircle.haarAddCircle := by
      refine integral_tsum ?_ ?_
      · intro n
        exact ((map_continuous (fourier (-n₀))).mul
          (continuous_const.mul (map_continuous (fourier n)))).aestronglyMeasurable
      · have hterm : ∀ n : ℤ,
            (∫⁻ z : AddCircle (2 * Real.pi),
              ‖fourier (-n₀) z * (c_seq n * fourier n z)‖ₑ ∂AddCircle.haarAddCircle) =
              ENNReal.ofReal ‖c_seq n‖ := by
          intro n
          have hnorm : ∀ z : AddCircle (2 * Real.pi),
              ‖fourier (-n₀) z * (c_seq n * fourier n z)‖ₑ = ENNReal.ofReal ‖c_seq n‖ := by
            intro z
            rw [← ofReal_norm, norm_mul (fourier (-n₀) z), norm_mul (c_seq n),
              hnorm_fourier, hnorm_fourier, one_mul, mul_one]
          simp_rw [hnorm]
          rw [lintegral_const, measure_univ, mul_one]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc_summable_norm]
        exact ENNReal.ofReal_ne_top
    rw [hswap] at hint0
    have heval : ∀ n : ℤ,
        (∫ z : AddCircle (2 * Real.pi),
          fourier (-n₀) z * (c_seq n * fourier n z) ∂AddCircle.haarAddCircle) =
          if n = n₀ then c_seq n₀ else 0 := by
      intro n
      have h1 : (fun z : AddCircle (2 * Real.pi) => fourier (-n₀) z * (c_seq n * fourier n z)) =
          fun z => c_seq n * (fourier (-n₀) z • fourier n z) := by
        ext z; simp [smul_eq_mul]; ring
      rw [h1, integral_const_mul]
      have hcoeff : (∫ z : AddCircle (2 * Real.pi),
          fourier (-n₀) z • fourier n z ∂AddCircle.haarAddCircle) =
          Pi.single (M := fun _ : ℤ => ℂ) n (1 : ℂ) n₀ := by
        simpa [fourierCoeff] using congr_fun (fourierCoeff_fourier (T := 2 * Real.pi) n) n₀
      rw [hcoeff]
      by_cases hnn : n = n₀
      · subst hnn; simp
      · simp [hnn]
    simp_rw [heval] at hint0
    rw [tsum_ite_eq] at hint0
    exact hint0.symm
  exact ⟨f, g, hc_zero, hf_sum1, hg_sum1⟩

/-!
## Section 2: Ultrafilter atomic projection and convolution homomorphism

Using a non-principal ultrafilter U on N, we map any norm-bounded sequence in l1(Z)
to its atomic part in l1(Gamma), where Gamma = Germ U Z. This map is contractive,
linear, sends constant sequences to their pushforward along Z -> Gamma, sends the
diagonal shift delta_N to delta_gamma, and preserves convolution.
-/

private lemma lp_norm_eq_tsum (x : lp (fun _ : ℤ => ℂ) 1) : ‖x‖ = ∑' k : ℤ, ‖x k‖ := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x
  simpa using h

private lemma lp_summable_norm (x : lp (fun _ : ℤ => ℂ) 1) : Summable (fun k : ℤ => ‖x k‖) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp (lp.memℓp x)
  simpa using h

private lemma lp_norm_apply_le (x : lp (fun _ : ℤ => ℂ) 1) (k : ℤ) : ‖x k‖ ≤ ‖x‖ := by
  rw [lp_norm_eq_tsum]
  exact (lp_summable_norm x).le_tsum k (fun _ _ => norm_nonneg _)

private noncomputable def U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop

private lemma U_le_atTop : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop

private abbrev Γ := Filter.Germ (U : Filter ℕ) ℤ
private abbrev Vℚ := Filter.Germ (U : Filter ℕ) ℚ

private noncomputable def atomLim (u : ℕ → lp (fun _ : ℤ => ℂ) 1) (α : Γ) : ℂ :=
  Filter.Germ.liftOn α (fun a => limUnder (U : Filter ℕ) (fun N => u N (a N)))
    (fun a b h => by
      have hm : Filter.map (fun N => u N (a N)) (U : Filter ℕ) =
          Filter.map (fun N => u N (b N)) (U : Filter ℕ) :=
        Filter.map_congr (h.mono fun N hN => congrArg (fun k => u N k) hN)
      exact congrArg Filter.lim hm)

private lemma atomLim_coe (u : ℕ → lp (fun _ : ℤ => ℂ) 1) (a : ℕ → ℤ) :
    atomLim u (a : Γ) = limUnder (U : Filter ℕ) (fun N => u N (a N)) := rfl

private lemma tendsto_atomLim {u : ℕ → lp (fun _ : ℤ => ℂ) 1} {C : ℝ} (hC : ∀ N, ‖u N‖ ≤ C)
    (a : ℕ → ℤ) :
    Tendsto (fun N => u N (a N)) (U : Filter ℕ) (nhds (atomLim u (a : Γ))) := by
  have hmem : ∀ N, u N (a N) ∈ Metric.closedBall (0 : ℂ) C := by
    intro N
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (lp_norm_apply_le (u N) (a N)) (hC N)
  have hle : ((Ultrafilter.map (fun N => u N (a N)) U : Ultrafilter ℂ) : Filter ℂ) ≤
      Filter.principal (Metric.closedBall (0 : ℂ) C) := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall hmem)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds _ hle
  have ht : Tendsto (fun N => u N (a N)) (U : Filter ℕ) (nhds z) := hz
  rw [atomLim_coe]
  exact tendsto_nhds_limUnder ⟨z, ht⟩

private lemma eventually_ne_of_germ_ne {a b : ℕ → ℤ} (h : (a : Γ) ≠ (b : Γ)) :
    ∀ᶠ (N : ℕ) in (U : Filter ℕ), a N ≠ b N := by
  rw [Filter.Eventually]
  have hnot : {N : ℕ | a N = b N} ∉ (U : Filter ℕ) := by
    intro hmem
    exact h (Filter.Germ.coe_eq.mpr hmem)
  exact (Ultrafilter.compl_mem_iff_notMem).mpr hnot

private lemma summable_and_tsum_norm_atomLim {u : ℕ → lp (fun _ : ℤ => ℂ) 1} {C : ℝ}
    (hC : ∀ N, ‖u N‖ ≤ C) :
    Summable (fun α : Γ => ‖atomLim u α‖) ∧ (∑' α : Γ, ‖atomLim u α‖) ≤ C := by
  have hfin : ∀ s : Finset Γ, (∑ α ∈ s, ‖atomLim u α‖) ≤ C := by
    intro s
    let rep : Γ → ℕ → ℤ := fun α => Quotient.out α
    have hrep : ∀ α : Γ, ((rep α : ℕ → ℤ) : Γ) = α := fun α => Quotient.out_eq α
    have hinj_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ), Set.InjOn (fun α => rep α N) (s : Set Γ) := by
      have hfin_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ),
          ∀ p ∈ s ×ˢ s, p.1 ≠ p.2 → rep p.1 N ≠ rep p.2 N := by
        rw [Filter.eventually_all_finset]
        intro p _
        by_cases hne : p.1 ≠ p.2
        · filter_upwards [eventually_ne_of_germ_ne (by rwa [hrep, hrep] : (rep p.1 : Γ) ≠ (rep p.2 : Γ))] with N hN _
          exact hN
        · exact Filter.Eventually.of_forall fun _ h => (hne h).elim
      filter_upwards [hfin_ev] with N hN α hα β hβ heq
      by_contra hne
      exact hN (α, β) (Finset.mem_product.mpr ⟨hα, hβ⟩) hne heq
    have hsum_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ), (∑ α ∈ s, ‖u N (rep α N)‖) ≤ C := by
      filter_upwards [hinj_ev] with N hN
      calc (∑ α ∈ s, ‖u N (rep α N)‖)
          = ∑ k ∈ s.image (fun α => rep α N), ‖u N k‖ :=
            (Finset.sum_image (f := fun k => ‖u N k‖) (fun α hα β hβ h => hN hα hβ h)).symm
        _ ≤ ∑' k : ℤ, ‖u N k‖ :=
            (lp_summable_norm (u N)).sum_le_tsum _ (fun _ _ => norm_nonneg _)
        _ = ‖u N‖ := (lp_norm_eq_tsum (u N)).symm
        _ ≤ C := hC N
    have htend : Tendsto (fun N => ∑ α ∈ s, ‖u N (rep α N)‖) (U : Filter ℕ)
        (nhds (∑ α ∈ s, ‖atomLim u α‖)) := by
      refine tendsto_finsetSum s fun α _ => ?_
      have ht := (tendsto_atomLim hC (rep α)).norm
      rwa [hrep α] at ht
    exact le_of_tendsto htend hsum_ev
  have hsum : Summable (fun α : Γ => ‖atomLim u α‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma atomLim_sub {u w : ℕ → lp (fun _ : ℤ => ℂ) 1} {Cu Cw : ℝ}
    (hCu : ∀ N, ‖u N‖ ≤ Cu) (hCw : ∀ N, ‖w N‖ ≤ Cw) (α : Γ) :
    atomLim (fun N => u N - w N) α = atomLim u α - atomLim w α := by
  induction α using Filter.Germ.inductionOn with
  | h a =>
    have hdiff : ∀ N, ‖u N - w N‖ ≤ Cu + Cw := fun N =>
      le_trans (norm_sub_le _ _) (add_le_add (hCu N) (hCw N))
    have ht1 := tendsto_atomLim hdiff a
    have ht2 := (tendsto_atomLim hCu a).sub (tendsto_atomLim hCw a)
    exact tendsto_nhds_unique ht1 (by simpa [lp.coeFn_sub] using ht2)

private noncomputable def ιΓ : ℤ →+ Γ where
  toFun k := ((fun _ : ℕ => k) : Γ)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma ιΓ_injective : Function.Injective ιΓ := by
  intro k₁ k₂ h
  have hev : ∀ᶠ (_ : ℕ) in (U : Filter ℕ), k₁ = k₂ := Filter.Germ.coe_eq.mp h
  obtain ⟨_, hN⟩ := Filter.nonempty_of_mem hev
  exact hN

private lemma atomLim_const_apply (f : lp (fun _ : ℤ => ℂ) 1) (k : ℤ) :
    atomLim (fun _ => f) (ιΓ k) = f k := by
  have ht1 := tendsto_atomLim (u := fun _ => f) (C := ‖f‖) (fun _ => le_rfl) (fun _ => k)
  exact tendsto_nhds_unique ht1 tendsto_const_nhds

private lemma atomLim_const_eq_zero_of_ne (f : lp (fun _ : ℤ => ℂ) 1) {α : Γ}
    (hα : ∀ k : ℤ, α ≠ ιΓ k) : atomLim (fun _ => f) α = 0 := by
  induction α using Filter.Germ.inductionOn with
  | h a =>
    have ht1 := tendsto_atomLim (u := fun _ => f) (C := ‖f‖) (fun _ => le_rfl) a
    have ht0 : Tendsto (fun N => f (a N)) (U : Filter ℕ) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hfin : {k : ℤ | ε ≤ ‖f k‖}.Finite := by
        have ht := (lp_summable_norm f).tendsto_cofinite_zero
        have hev : ∀ᶠ k in Filter.cofinite, ‖f k‖ < ε := by
          have hmem := ht (Metric.ball_mem_nhds 0 hε)
          filter_upwards [hmem] with k hk
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
        exact (Filter.eventually_cofinite.mp hev).subset fun k hk => not_lt.mpr hk
      let s : Finset ℤ := hfin.toFinset
      have hev_not_mem : ∀ᶠ (N : ℕ) in (U : Filter ℕ), a N ∉ s := by
        have hall : ∀ᶠ (N : ℕ) in (U : Filter ℕ), ∀ k ∈ s, a N ≠ k := by
          rw [Filter.eventually_all_finset]
          intro k _
          exact eventually_ne_of_germ_ne (hα k)
        filter_upwards [hall] with N hN hmem
        exact hN (a N) hmem rfl
      filter_upwards [hev_not_mem] with N hN
      rw [dist_zero_right]
      have hnot : ¬ (ε ≤ ‖f (a N)‖) := by
        intro hge
        exact hN (hfin.mem_toFinset.mpr hge)
      exact lt_of_not_ge hnot
    exact tendsto_nhds_unique ht1 ht0

private noncomputable def γΓ : Γ := ((fun N : ℕ => (N : ℤ)) : Γ)

private lemma atomLim_single (δ : ℂ) :
    atomLim (fun N : ℕ => lp.single 1 (N : ℤ) δ) γΓ = δ ∧
    ∀ α : Γ, α ≠ γΓ → atomLim (fun N : ℕ => lp.single 1 (N : ℤ) δ) α = 0 := by
  have hC : ∀ N : ℕ, ‖lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) δ‖ ≤ ‖δ‖ := by
    intro N; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  constructor
  · have ht1 := tendsto_atomLim hC (fun N : ℕ => (N : ℤ))
    have ht2 : Tendsto (fun N : ℕ => (lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) δ) (N : ℤ))
        (U : Filter ℕ) (nhds δ) := by
      have heq : (fun N : ℕ => (lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) δ) (N : ℤ)) =
          fun _ => δ := funext fun N => by simp [lp.single_apply]
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  · intro α hne
    induction α using Filter.Germ.inductionOn with
    | h a =>
      have ht1 := tendsto_atomLim hC a
      have hev : ∀ᶠ (N : ℕ) in (U : Filter ℕ),
          (lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) δ) (a N) = 0 := by
        filter_upwards [eventually_ne_of_germ_ne hne] with N hN
        have hN' : a N ≠ (N : ℤ) := hN
        rw [lp.coeFn_single, Pi.single_eq_of_ne hN']
      have ht2 : Tendsto (fun N : ℕ => (lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) δ) (a N))
          (U : Filter ℕ) (nhds 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      exact tendsto_nhds_unique ht1 ht2

private lemma eventually_small_outside_atoms {u : ℕ → lp (fun _ : ℤ => ℂ) 1} {Cu η : ℝ}
    (hCu : ∀ N, ‖u N‖ ≤ Cu) (hη : 0 < η)
    (hfin : {α : Γ | η ≤ ‖atomLim u α‖}.Finite) :
    ∀ᶠ (N : ℕ) in (U : Filter ℕ),
      ∀ k : ℤ, k ∉ hfin.toFinset.image (fun α => (Quotient.out α : ℕ → ℤ) N) → ‖u N k‖ < 2 * η := by
  let s : Finset Γ := hfin.toFinset
  let rep : Γ → ℕ → ℤ := fun α => Quotient.out α
  have hrep : ∀ α : Γ, ((rep α : ℕ → ℤ) : Γ) = α := fun α => Quotient.out_eq α
  by_contra hnot
  have hcompl : {N : ℕ | ¬ ∀ k : ℤ, k ∉ s.image (fun α => rep α N) → ‖u N k‖ < 2 * η} ∈
      (U : Filter ℕ) := (Ultrafilter.compl_mem_iff_notMem).mpr hnot
  have hex_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ),
      ∃ k : ℤ, k ∉ s.image (fun α => rep α N) ∧ 2 * η ≤ ‖u N k‖ := by
    filter_upwards [hcompl] with N hN
    by_contra hnone
    apply hN
    intro k hk
    by_contra hge
    exact hnone ⟨k, hk, le_of_not_gt hge⟩
  classical
  let b : ℕ → ℤ := fun N =>
    if h : ∃ k : ℤ, k ∉ s.image (fun α => rep α N) ∧ 2 * η ≤ ‖u N k‖ then
      Classical.choose h
    else 0
  have hb_spec : ∀ᶠ (N : ℕ) in (U : Filter ℕ),
      b N ∉ s.image (fun α => rep α N) ∧ 2 * η ≤ ‖u N (b N)‖ := by
    filter_upwards [hex_ev] with N hN
    simp only [b, dif_pos hN]
    exact Classical.choose_spec hN
  let β : Γ := (b : Γ)
  have hβ_not_s : β ∉ s := by
    intro hmem
    have hne_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ), b N ≠ rep β N := by
      filter_upwards [hb_spec] with N hN heq
      exact hN.1 (Finset.mem_image.mpr ⟨β, hmem, heq.symm⟩)
    have heq_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ), b N = rep β N :=
      Filter.Germ.coe_eq.mp (hrep β).symm
    have hfalse : ∀ᶠ (N : ℕ) in (U : Filter ℕ), False := by
      filter_upwards [hne_ev, heq_ev] with N h1 h2; exact h1 h2
    exact (Filter.NeBot.ne (inferInstance : (U : Filter ℕ).NeBot))
      (Filter.eventually_false_iff_eq_bot.mp hfalse)
  have hβ_lt : ‖atomLim u β‖ < η := by
    by_contra hge
    exact hβ_not_s (hfin.mem_toFinset.mpr (le_of_not_gt hge))
  have hβ_ge : 2 * η ≤ ‖atomLim u β‖ :=
    ge_of_tendsto (tendsto_atomLim hCu b).norm (hb_spec.mono fun _ h => h.2)
  linarith

private lemma atomLim_conv {u v h : ℕ → lp (fun _ : ℤ => ℂ) 1} {Cu Cv Ch : ℝ}
    (hCu : ∀ N, ‖u N‖ ≤ Cu) (hCv : ∀ N, ‖v N‖ ≤ Cv) (hCh : ∀ N, ‖h N‖ ≤ Ch)
    (hCv_nn : 0 ≤ Cv)
    (hconv : ∀ N (n : ℤ), h N n = ∑' k : ℤ, u N k * v N (n - k))
    (γ₀ : Γ) :
    atomLim h γ₀ = ∑' α : Γ, atomLim u α * atomLim v (γ₀ - α) := by
  have hu_sum := (summable_and_tsum_norm_atomLim hCu).1
  have hv_sum := (summable_and_tsum_norm_atomLim hCv).1
  have hv_le := (summable_and_tsum_norm_atomLim hCv).2
  have hprod_sum : Summable (fun α : Γ => ‖atomLim u α * atomLim v (γ₀ - α)‖) := by
    have hshift : Summable (fun α : Γ => ‖atomLim v (γ₀ - α)‖) :=
      (Equiv.subLeft γ₀).summable_iff (f := fun β : Γ => ‖atomLim v β‖) |>.mpr hv_sum
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_)
      (hshift.mul_left (∑' β : Γ, ‖atomLim u β‖))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hu_sum.le_tsum α (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  suffices hzero : ∀ η : ℝ, 0 < η →
      ‖atomLim h γ₀ - ∑' α : Γ, atomLim u α * atomLim v (γ₀ - α)‖ ≤ 3 * η * (Cv + 1) by
    by_contra hne
    have hpos : 0 < ‖atomLim h γ₀ - ∑' α : Γ, atomLim u α * atomLim v (γ₀ - α)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hbound := hzero (‖atomLim h γ₀ - ∑' α : Γ, atomLim u α * atomLim v (γ₀ - α)‖ / (6 * (Cv + 1)))
      (by positivity)
    have hcalc : 3 * (‖atomLim h γ₀ - ∑' α : Γ, atomLim u α * atomLim v (γ₀ - α)‖ / (6 * (Cv + 1))) *
        (Cv + 1) = ‖atomLim h γ₀ - ∑' α : Γ, atomLim u α * atomLim v (γ₀ - α)‖ / 2 := by
      have hCv1 : Cv + 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  intro η hη
  have hfin : {α : Γ | η ≤ ‖atomLim u α‖}.Finite := by
    have ht := hu_sum.tendsto_cofinite_zero
    have hev : ∀ᶠ α in Filter.cofinite, ‖atomLim u α‖ < η := by
      have hmem := ht (Metric.ball_mem_nhds 0 hη)
      filter_upwards [hmem] with α hα
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hα
    exact (Filter.eventually_cofinite.mp hev).subset fun α hα => not_lt.mpr hα
  let s : Finset Γ := hfin.toFinset
  let rep : Γ → ℕ → ℤ := fun α => Quotient.out α
  have hrep : ∀ α : Γ, ((rep α : ℕ → ℤ) : Γ) = α := fun α => Quotient.out_eq α
  have hinj_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ), Set.InjOn (fun α => rep α N) (s : Set Γ) := by
    have hfin_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ),
        ∀ p ∈ s ×ˢ s, p.1 ≠ p.2 → rep p.1 N ≠ rep p.2 N := by
      rw [Filter.eventually_all_finset]
      intro p _
      by_cases hne : p.1 ≠ p.2
      · filter_upwards [eventually_ne_of_germ_ne (by rwa [hrep, hrep] : (rep p.1 : Γ) ≠ (rep p.2 : Γ))] with N hN _
        exact hN
      · exact Filter.Eventually.of_forall fun _ h => (hne h).elim
    filter_upwards [hfin_ev] with N hN α hα β hβ heq
    by_contra hne
    exact hN (α, β) (Finset.mem_product.mpr ⟨hα, hβ⟩) hne heq
  have hsmall_ev := eventually_small_outside_atoms hCu hη hfin
  induction γ₀ using Filter.Germ.inductionOn with
  | h c =>
    have hdiff_ev : ∀ᶠ (N : ℕ) in (U : Filter ℕ),
        ‖h N (c N) - ∑ α ∈ s, u N (rep α N) * v N (c N - rep α N)‖ ≤ 2 * η * Cv := by
      filter_upwards [hinj_ev, hsmall_ev] with N hinj hsmall
      rw [hconv N (c N)]
      have hv_shift : Summable (fun k : ℤ => ‖v N (c N - k)‖) :=
        (Equiv.subLeft (c N)).summable_iff (f := fun k : ℤ => ‖v N k‖) |>.mpr (lp_summable_norm (v N))
      have hterm_sum : Summable (fun k : ℤ => ‖u N k * v N (c N - k)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (hv_shift.mul_left ‖u N‖)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (lp_norm_apply_le (u N) k) (norm_nonneg _)
      let S_N : Finset ℤ := s.image (fun α => rep α N)
      have hsplit := hterm_sum.of_norm.sum_add_tsum_compl (s := S_N)
      have hsum_eq : (∑ α ∈ s, u N (rep α N) * v N (c N - rep α N)) =
          ∑ k ∈ S_N, u N k * v N (c N - k) :=
        (Finset.sum_image (f := fun k => u N k * v N (c N - k))
          (fun α hα β hβ h => hinj hα hβ h)).symm
      rw [hsum_eq, ← hsplit, add_sub_cancel_left]
      have hcompl_sum : Summable (fun k : (S_Nᶜ : Set ℤ) => ‖u N k.1 * v N (c N - k.1)‖) :=
        hterm_sum.subtype _
      have hsub_le : (∑' k : (S_Nᶜ : Set ℤ), ‖v N (c N - k.1)‖) ≤ ∑' k : ℤ, ‖v N (c N - k)‖ := by
        have hsp := hv_shift.sum_add_tsum_compl (s := S_N)
        have hnn : 0 ≤ ∑ k ∈ S_N, ‖v N (c N - k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      have hshift_eq : (∑' k : ℤ, ‖v N (c N - k)‖) = ‖v N‖ := by
        have heq := (Equiv.subLeft (c N)).tsum_eq (fun k : ℤ => ‖v N k‖)
        exact heq.trans (lp_norm_eq_tsum (v N)).symm
      calc ‖∑' k : (S_Nᶜ : Set ℤ), u N k.1 * v N (c N - k.1)‖
          ≤ ∑' k : (S_Nᶜ : Set ℤ), ‖u N k.1 * v N (c N - k.1)‖ :=
            norm_tsum_le_tsum_norm hcompl_sum
        _ ≤ ∑' k : (S_Nᶜ : Set ℤ), (2 * η) * ‖v N (c N - k.1)‖ := by
            refine Summable.tsum_le_tsum (fun k => ?_) hcompl_sum
              ((hv_shift.subtype _).mul_left (2 * η))
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hsmall k.1 k.2).le (norm_nonneg _)
        _ = (2 * η) * ∑' k : (S_Nᶜ : Set ℤ), ‖v N (c N - k.1)‖ := tsum_mul_left
        _ ≤ (2 * η) * ∑' k : ℤ, ‖v N (c N - k)‖ :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = (2 * η) * ‖v N‖ := by rw [hshift_eq]
        _ ≤ 2 * η * Cv := mul_le_mul_of_nonneg_left (hCv N) (by positivity)
    have htend_fin : Tendsto (fun N => ∑ α ∈ s, u N (rep α N) * v N (c N - rep α N))
        (U : Filter ℕ) (nhds (∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α))) := by
      refine tendsto_finsetSum s fun α _ => ?_
      have htu := tendsto_atomLim hCu (rep α)
      rw [hrep α] at htu
      have htv := tendsto_atomLim hCv (fun N => c N - rep α N)
      have hsub : ((fun N => c N - rep α N) : Γ) = (c : Γ) - α := by
        conv_rhs => rw [← hrep α]
        rfl
      rw [hsub] at htv
      exact htu.mul htv
    have h1 : ‖atomLim h (c : Γ) - ∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α)‖ ≤
        2 * η * Cv :=
      le_of_tendsto ((tendsto_atomLim hCh c).sub htend_fin).norm hdiff_ev
    have h2 : ‖(∑' α : Γ, atomLim u α * atomLim v ((c : Γ) - α)) -
        ∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α)‖ ≤ η * Cv := by
      have hsplit := hprod_sum.of_norm.sum_add_tsum_compl (s := s)
      rw [← hsplit, add_sub_cancel_left]
      have hv_shift : Summable (fun α : Γ => ‖atomLim v ((c : Γ) - α)‖) :=
        (Equiv.subLeft (c : Γ)).summable_iff (f := fun β : Γ => ‖atomLim v β‖) |>.mpr hv_sum
      have hsub_le : (∑' α : (sᶜ : Set Γ), ‖atomLim v ((c : Γ) - α.1)‖) ≤
          ∑' α : Γ, ‖atomLim v ((c : Γ) - α)‖ := by
        have hsp := hv_shift.sum_add_tsum_compl (s := s)
        have hnn : 0 ≤ ∑ α ∈ s, ‖atomLim v ((c : Γ) - α)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      have hshift_eq : (∑' α : Γ, ‖atomLim v ((c : Γ) - α)‖) = ∑' α : Γ, ‖atomLim v α‖ :=
        (Equiv.subLeft (c : Γ)).tsum_eq (fun α : Γ => ‖atomLim v α‖)
      calc ‖∑' α : (sᶜ : Set Γ), atomLim u α.1 * atomLim v ((c : Γ) - α.1)‖
          ≤ ∑' α : (sᶜ : Set Γ), ‖atomLim u α.1 * atomLim v ((c : Γ) - α.1)‖ :=
            norm_tsum_le_tsum_norm (hprod_sum.subtype _)
        _ ≤ ∑' α : (sᶜ : Set Γ), η * ‖atomLim v ((c : Γ) - α.1)‖ := by
            refine Summable.tsum_le_tsum (fun α => ?_) (hprod_sum.subtype _)
              ((hv_shift.subtype _).mul_left η)
            rw [norm_mul]
            have hlt : ‖atomLim u α.1‖ < η := by
              by_contra hge
              exact α.2 (hfin.mem_toFinset.mpr (le_of_not_gt hge))
            exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
        _ = η * ∑' α : (sᶜ : Set Γ), ‖atomLim v ((c : Γ) - α.1)‖ := tsum_mul_left
        _ ≤ η * ∑' α : Γ, ‖atomLim v ((c : Γ) - α)‖ :=
            mul_le_mul_of_nonneg_left hsub_le hη.le
        _ = η * ∑' α : Γ, ‖atomLim v α‖ := by rw [hshift_eq]
        _ ≤ η * Cv := mul_le_mul_of_nonneg_left hv_le hη.le
    have htri : ‖atomLim h (c : Γ) - ∑' α : Γ, atomLim u α * atomLim v ((c : Γ) - α)‖ ≤
        ‖atomLim h (c : Γ) - ∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α)‖ +
        ‖(∑' α : Γ, atomLim u α * atomLim v ((c : Γ) - α)) -
          ∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α)‖ := by
      have heq : atomLim h (c : Γ) - ∑' α : Γ, atomLim u α * atomLim v ((c : Γ) - α) =
          (atomLim h (c : Γ) - ∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α)) -
          ((∑' α : Γ, atomLim u α * atomLim v ((c : Γ) - α)) -
            ∑ α ∈ s, atomLim u α * atomLim v ((c : Γ) - α)) := by ring
      rw [heq]
      exact norm_sub_le _ _
    nlinarith

/-!
## Section 3: Integer homomorphisms on finitely generated subgroups of Gamma

Embedding Gamma = Germ U Z into the Q-vector space V_Q = Germ U Q, the images of
e1 = [1] and gamma = [N] are Q-linearly independent. Clearing denominators on a
finite generating set yields additive homomorphisms psi1, psi2 : G -> Z sending
(e1, gamma) to ((D, 0), (0, D)) for a positive integer D.
-/

private noncomputable def toVℚ : Γ →+ Vℚ where
  toFun := Filter.Germ.map (Int.cast : ℤ → ℚ)
  map_zero' := rfl
  map_add' x y := by
    induction x using Filter.Germ.inductionOn with
    | h a =>
      induction y using Filter.Germ.inductionOn with
      | h b =>
        change ((fun N => ((a N + b N : ℤ) : ℚ)) : Vℚ) =
          ((fun N => (a N : ℚ)) : Vℚ) + ((fun N => (b N : ℚ)) : Vℚ)
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun N => Int.cast_add _ _)

private lemma lin_indep_e1_gamma :
    ∀ q₁ q₂ : ℚ, q₁ • toVℚ (ιΓ 1) + q₂ • toVℚ γΓ = 0 → q₁ = 0 ∧ q₂ = 0 := by
  intro q₁ q₂ h
  have hev : ∀ᶠ (N : ℕ) in (U : Filter ℕ), q₁ * 1 + q₂ * (N : ℚ) = 0 := by
    have h0 : ((fun N : ℕ => q₁ * (1 : ℚ) + q₂ * (N : ℚ)) : Vℚ) = ((fun _ : ℕ => (0 : ℚ)) : Vℚ) := h
    exact Filter.Germ.coe_eq.mp h0
  have hq₂ : q₂ = 0 := by
    by_contra hne
    have hmem1 : {N : ℕ | q₁ * 1 + q₂ * (N : ℚ) = 0} ∈ (U : Filter ℕ) := hev
    obtain ⟨N₁, hN₁⟩ := Filter.nonempty_of_mem hmem1
    have hge : {N : ℕ | N₁ + 1 ≤ N} ∈ (U : Filter ℕ) :=
      U_le_atTop (Filter.eventually_ge_atTop (N₁ + 1))
    obtain ⟨N₂, hN₂_eq, hN₂_ge⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem1 hge)
    simp only [Set.mem_ofPred_eq] at hN₁ hN₂_eq hN₂_ge
    have hsub : q₂ * ((N₂ : ℚ) - (N₁ : ℚ)) = 0 := by linarith
    have hdiff : (N₂ : ℚ) - (N₁ : ℚ) ≠ 0 := by
      have : (N₁ : ℚ) < (N₂ : ℚ) := by exact_mod_cast (Nat.lt_of_succ_le hN₂_ge)
      linarith
    exact (mul_ne_zero hne hdiff) hsub
  subst hq₂
  obtain ⟨N₁, hN₁⟩ := Filter.nonempty_of_mem hev
  simp only [Set.mem_ofPred_eq] at hN₁
  exact ⟨by linarith, rfl⟩

private lemma exists_rat_functional {a b : Vℚ}
    (hind : ∀ q₁ q₂ : ℚ, q₁ • a + q₂ • b = 0 → q₁ = 0 ∧ q₂ = 0) :
    ∃ φ : Vℚ →ₗ[ℚ] ℚ, φ a = 1 ∧ φ b = 0 := by
  let Sb : Submodule ℚ Vℚ := Submodule.span ℚ ({b} : Set Vℚ)
  let ā : Vℚ ⧸ Sb := Submodule.Quotient.mk a
  have hā_ne : ā ≠ 0 := by
    intro h0
    have hmem : a ∈ Sb := (Submodule.Quotient.mk_eq_zero Sb).mp h0
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hlin : (1 : ℚ) • a + (-q) • b = 0 := by
      rw [one_smul, neg_smul, hq, add_neg_cancel]
    have h1 := (hind 1 (-q) hlin).1
    exact one_ne_zero h1
  let P : Submodule ℚ (Vℚ ⧸ Sb) := Submodule.span ℚ ({ā} : Set (Vℚ ⧸ Sb))
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  let proj : (Vℚ ⧸ Sb) →ₗ[ℚ] P := P.projectionOnto Q hPQ
  let eP : ℚ ≃ₗ[ℚ] P := LinearEquiv.toSpanNonzeroSingleton ℚ (Vℚ ⧸ Sb) ā hā_ne
  let φ : Vℚ →ₗ[ℚ] ℚ := (eP.symm.toLinearMap.comp proj).comp Sb.mkQ
  refine ⟨φ, ?_, ?_⟩
  · change eP.symm (proj ā) = 1
    have hmem : ā ∈ P := Submodule.subset_span (Set.mem_singleton ā)
    have hproj : proj ā = ⟨ā, hmem⟩ := Submodule.projectionOnto_apply_left hPQ ⟨ā, hmem⟩
    rw [hproj]
    apply eP.injective
    rw [eP.apply_symm_apply]
    ext
    change ā = (1 : ℚ) • ā
    rw [one_smul]
  · change eP.symm (proj (Sb.mkQ b)) = 0
    have hb0 : Sb.mkQ b = 0 :=
      (Submodule.Quotient.mk_eq_zero Sb).mpr (Submodule.subset_span (Set.mem_singleton b))
    rw [hb0, map_zero, map_zero]

private lemma exists_int_homs (S₀ : Finset Γ) :
    ∃ (D : ℕ) (_ : 0 < D) (G : AddSubgroup Γ)
      (ψ₁ ψ₂ : G →+ ℤ),
      ιΓ 1 ∈ G ∧ γΓ ∈ G ∧ (∀ x ∈ S₀, x ∈ G) ∧
      (∀ (h1 : ιΓ 1 ∈ G), ψ₁ ⟨ιΓ 1, h1⟩ = (D : ℤ) ∧ ψ₂ ⟨ιΓ 1, h1⟩ = 0) ∧
      (∀ (hγ : γΓ ∈ G), ψ₁ ⟨γΓ, hγ⟩ = 0 ∧ ψ₂ ⟨γΓ, hγ⟩ = (D : ℤ)) := by
  classical
  obtain ⟨φ₁, hφ₁_1, hφ₁_γ⟩ := exists_rat_functional lin_indep_e1_gamma
  obtain ⟨φ₂, hφ₂_γ, hφ₂_1⟩ := exists_rat_functional
    (fun q₁ q₂ h => (lin_indep_e1_gamma q₂ q₁ (by rw [add_comm]; exact h)).symm)
  let S : Finset Γ := insert (ιΓ 1) (insert γΓ S₀)
  let G : AddSubgroup Γ := AddSubgroup.closure (S : Set Γ)
  let D : ℕ := ∏ x ∈ S, (φ₁ (toVℚ x)).den * (φ₂ (toVℚ x)).den
  have hD : 0 < D := Finset.prod_pos fun x _ => mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have hint_mul : ∀ (q : ℚ) (n : ℕ), q.den ∣ n → ∃ m : ℤ, (n : ℚ) * q = (m : ℚ) := by
    intro q n hdvd
    rcases hdvd with ⟨k, hk⟩
    refine ⟨q.num * (k : ℤ), ?_⟩
    have hq_mul : (q.den : ℚ) * q = (q.num : ℚ) := by
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
      conv_lhs => rhs; rw [← Rat.num_div_den q]
      exact mul_div_cancel₀ _ hden_ne
    rw [hk, Nat.cast_mul, mul_assoc, mul_comm (k : ℚ), ← mul_assoc, hq_mul]
    push_cast
    ring
  have hG_int₁ : ∀ x ∈ G, ∃ m : ℤ, (D : ℚ) * φ₁ (toVℚ x) = (m : ℚ) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      have hdvd : (φ₁ (toVℚ y)).den ∣ D :=
        dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hy)
      exact hint_mul _ D hdvd
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨m₁, hm₁⟩; rcases hz with ⟨m₂, hm₂⟩
      refine ⟨m₁ + m₂, ?_⟩
      rw [map_add, map_add, mul_add, hm₁, hm₂, Int.cast_add]
    | neg y _ hy =>
      rcases hy with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, map_neg, mul_neg, hm, Int.cast_neg]
  have hG_int₂ : ∀ x ∈ G, ∃ m : ℤ, (D : ℚ) * φ₂ (toVℚ x) = (m : ℚ) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      have hdvd : (φ₂ (toVℚ y)).den ∣ D :=
        dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hy)
      exact hint_mul _ D hdvd
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨m₁, hm₁⟩; rcases hz with ⟨m₂, hm₂⟩
      refine ⟨m₁ + m₂, ?_⟩
      rw [map_add, map_add, mul_add, hm₁, hm₂, Int.cast_add]
    | neg y _ hy =>
      rcases hy with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, map_neg, mul_neg, hm, Int.cast_neg]
  let ψ₁ : G →+ ℤ :=
    { toFun := fun x => Classical.choose (hG_int₁ x.1 x.2)
      map_zero' := Int.cast_injective (α := ℚ) (by
        rw [← Classical.choose_spec (hG_int₁ 0 G.zero_mem)]; simp)
      map_add' := fun x y => Int.cast_injective (α := ℚ) (by
        rw [Int.cast_add, ← Classical.choose_spec (hG_int₁ _ (G.add_mem x.2 y.2)),
          ← Classical.choose_spec (hG_int₁ x.1 x.2),
          ← Classical.choose_spec (hG_int₁ y.1 y.2)]
        change (D : ℚ) * φ₁ (toVℚ (x.1 + y.1)) = _
        rw [map_add, map_add, mul_add]) }
  let ψ₂ : G →+ ℤ :=
    { toFun := fun x => Classical.choose (hG_int₂ x.1 x.2)
      map_zero' := Int.cast_injective (α := ℚ) (by
        rw [← Classical.choose_spec (hG_int₂ 0 G.zero_mem)]; simp)
      map_add' := fun x y => Int.cast_injective (α := ℚ) (by
        rw [Int.cast_add, ← Classical.choose_spec (hG_int₂ _ (G.add_mem x.2 y.2)),
          ← Classical.choose_spec (hG_int₂ x.1 x.2),
          ← Classical.choose_spec (hG_int₂ y.1 y.2)]
        change (D : ℚ) * φ₂ (toVℚ (x.1 + y.1)) = _
        rw [map_add, map_add, mul_add]) }
  have he1 : ιΓ 1 ∈ G := AddSubgroup.subset_closure (Finset.mem_insert_self _ _)
  have hγ : γΓ ∈ G :=
    AddSubgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hS₀ : ∀ x ∈ S₀, x ∈ G := fun x hx =>
    AddSubgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  refine ⟨D, hD, G, ψ₁, ψ₂, he1, hγ, hS₀, ?_, ?_⟩
  · intro h1
    constructor
    · apply Int.cast_injective (α := ℚ)
      change ((Classical.choose (hG_int₁ (ιΓ 1) h1) : ℤ) : ℚ) = ((D : ℤ) : ℚ)
      rw [← Classical.choose_spec (hG_int₁ (ιΓ 1) h1), hφ₁_1, mul_one, Int.cast_natCast]
    · apply Int.cast_injective (α := ℚ)
      change ((Classical.choose (hG_int₂ (ιΓ 1) h1) : ℤ) : ℚ) = ((0 : ℤ) : ℚ)
      rw [← Classical.choose_spec (hG_int₂ (ιΓ 1) h1), hφ₂_1, mul_zero, Int.cast_zero]
  · intro h2
    constructor
    · apply Int.cast_injective (α := ℚ)
      change ((Classical.choose (hG_int₁ γΓ h2) : ℤ) : ℚ) = ((0 : ℤ) : ℚ)
      rw [← Classical.choose_spec (hG_int₁ γΓ h2), hφ₁_γ, mul_zero, Int.cast_zero]
    · apply Int.cast_injective (α := ℚ)
      change ((Classical.choose (hG_int₂ γΓ h2) : ℤ) : ℚ) = ((D : ℤ) : ℚ)
      rw [← Classical.choose_spec (hG_int₂ γΓ h2), hφ₂_γ, mul_one, Int.cast_natCast]

/-!
## Section 4: Winding-integral contradiction on R^2

For smooth 2*pi-periodic trigonometric polynomials F, G1 on R^2 with
|F * G1 - delta * exp(i * D * t)| < delta / 4, the logarithmic derivative
integral W(theta) = integral_0^{2*pi} (d_t F / F) dt is constant in theta,
vanishes at theta = 0 (since |F(0, t) - 1| < 1/2), and equals 2*pi*i*D
at theta = pi / D (since |G1(pi/D, t) - 1| < 1/2), contradicting D > 0.
-/

private lemma exp_add_two_pi_int (z : ℂ) (k : ℤ) :
    Complex.exp (z + Complex.I * ((k : ℂ) * (2 * Real.pi : ℝ))) = Complex.exp z := by
  rw [Complex.exp_add]
  have h : Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma norm_exp_I_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  have : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma integral_logDeriv_eq_zero_of_norm_sub_one {h h' : ℝ → ℂ}
    (hderiv : ∀ t, HasDerivAt h (h' t) t)
    (hcont' : Continuous h')
    (hper : h (2 * Real.pi) = h 0)
    (hclose : ∀ t, ‖h t - 1‖ < 1 / 2) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h' t / h t = 0 := by
  have hne : ∀ t, h t ≠ 0 := by
    intro t ht
    have h1 := hclose t
    rw [ht, zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  have hslit : ∀ t, h t ∈ Complex.slitPlane := by
    intro t
    left
    have h1 := hclose t
    have hre : (1 : ℝ) - (h t).re ≤ ‖h t - 1‖ := by
      have : (1 : ℝ) - (h t).re = -(h t - 1).re := by simp
      rw [this]
      exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
    linarith
  have hlog : ∀ t, HasDerivAt (fun x => Complex.log (h x)) (h' t / h t) t := by
    intro t
    have h1 := (Complex.hasDerivAt_log (hslit t)).scomp t (hderiv t)
    have heq : h' t • (h t)⁻¹ = h' t / h t := by simp [smul_eq_mul, div_eq_mul_inv]
    rwa [heq] at h1
  have hcont_h : Continuous h := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hcont_q : Continuous (fun t => h' t / h t) := hcont'.div hcont_h hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog t)
    (hcont_q.intervalIntegrable _ _)]
  rw [hper, sub_self]

private lemma trig_poly_winding_contradiction
    {ι : Type*} (S : Finset ι) (a b : ι → ℤ) (p q : ι → ℂ)
    {D : ℕ} (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ)
    (F G₁ : ℝ → ℝ → ℂ)
    (hF : ∀ θ t, F θ t = ∑ x ∈ S, p x * Complex.exp (Complex.I * ((a x : ℂ) * θ + (b x : ℂ) * t)))
    (hG : ∀ θ t, G₁ θ t = ∑ x ∈ S, q x * Complex.exp (Complex.I * ((a x : ℂ) * θ + (b x : ℂ) * t)))
    (hprod : ∀ θ t, ‖F θ t * G₁ θ t - (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)‖ < δ / 4)
    (hF0 : ∀ t, ‖F 0 t - 1‖ < 1 / 2)
    (hG1 : ∀ t, ‖G₁ (Real.pi / D) t - 1‖ < 1 / 2) :
    False := by
  let E : ι → ℝ → ℝ → ℂ := fun x θ t =>
    Complex.exp (Complex.I * ((a x : ℂ) * θ + (b x : ℂ) * t))
  let Fθ : ℝ → ℝ → ℂ := fun θ t => ∑ x ∈ S, p x * (Complex.I * (a x : ℂ)) * E x θ t
  let Ft : ℝ → ℝ → ℂ := fun θ t => ∑ x ∈ S, p x * (Complex.I * (b x : ℂ)) * E x θ t
  let Fθt : ℝ → ℝ → ℂ := fun θ t =>
    ∑ x ∈ S, p x * (Complex.I * (a x : ℂ)) * (Complex.I * (b x : ℂ)) * E x θ t
  let Gt : ℝ → ℝ → ℂ := fun θ t => ∑ x ∈ S, q x * (Complex.I * (b x : ℂ)) * E x θ t
  have hE_norm : ∀ x θ t, ‖E x θ t‖ = 1 := by
    intro x θ t
    have harg : Complex.I * ((a x : ℂ) * (θ : ℂ) + (b x : ℂ) * (t : ℂ)) =
        Complex.I * (((a x : ℝ) * θ + (b x : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
    change ‖Complex.exp _‖ = 1
    rw [harg, norm_exp_I_real]
  have hE_per : ∀ x θ, E x θ (2 * Real.pi) = E x θ 0 := by
    intro x θ
    change Complex.exp _ = Complex.exp _
    have h1 : Complex.I * ((a x : ℂ) * (θ : ℂ) + (b x : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * ((a x : ℂ) * (θ : ℂ) + (b x : ℂ) * (0 : ℂ)) +
          Complex.I * ((b x : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) := by ring
    rw [h1, exp_add_two_pi_int]
    simp
  have hE_deriv_θ : ∀ x θ t, HasDerivAt (fun u : ℝ => E x u t) (Complex.I * (a x : ℂ) * E x θ t) θ := by
    intro x θ t
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((a x : ℂ) * (u : ℂ) + (b x : ℂ) * (t : ℂ)))
        (Complex.I * (a x : ℂ)) θ := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul (a x : ℂ)).add_const ((b x : ℂ) * (t : ℂ))
      have h3 := h2.const_mul Complex.I
      simpa using h3
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  have hE_deriv_t : ∀ x θ t, HasDerivAt (fun u : ℝ => E x θ u) (Complex.I * (b x : ℂ) * E x θ t) t := by
    intro x θ t
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((a x : ℂ) * (θ : ℂ) + (b x : ℂ) * (u : ℂ)))
        (Complex.I * (b x : ℂ)) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 := ((h1.const_mul (b x : ℂ)).const_add ((a x : ℂ) * (θ : ℂ))).const_mul Complex.I
      simpa using h2
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  have hF_deriv_θ : ∀ θ t, HasDerivAt (fun u => F u t) (Fθ θ t) θ := by
    intro θ t
    have h1 : (fun u => F u t) = fun u => ∑ x ∈ S, p x * E x u t := funext fun u => hF u t
    rw [h1]
    have hsum := HasDerivAt.fun_sum (u := S) (A := fun x u => p x * E x u t)
      (A' := fun x => p x * (Complex.I * (a x : ℂ) * E x θ t))
      (fun x _ => (hE_deriv_θ x θ t).const_mul (p x))
    have heq : (∑ x ∈ S, p x * (Complex.I * (a x : ℂ) * E x θ t)) = Fθ θ t :=
      Finset.sum_congr rfl fun x _ => by ring
    rwa [heq] at hsum
  have hF_deriv_t : ∀ θ t, HasDerivAt (fun u => F θ u) (Ft θ t) t := by
    intro θ t
    have h1 : (fun u => F θ u) = fun u => ∑ x ∈ S, p x * E x θ u := funext fun u => hF θ u
    rw [h1]
    have hsum := HasDerivAt.fun_sum (u := S) (A := fun x u => p x * E x θ u)
      (A' := fun x => p x * (Complex.I * (b x : ℂ) * E x θ t))
      (fun x _ => (hE_deriv_t x θ t).const_mul (p x))
    have heq : (∑ x ∈ S, p x * (Complex.I * (b x : ℂ) * E x θ t)) = Ft θ t :=
      Finset.sum_congr rfl fun x _ => by ring
    rwa [heq] at hsum
  have hFt_deriv_θ : ∀ θ t, HasDerivAt (fun u => Ft u t) (Fθt θ t) θ := by
    intro θ t
    have hsum := HasDerivAt.fun_sum (u := S)
      (A := fun x u => p x * (Complex.I * (b x : ℂ)) * E x u t)
      (A' := fun x => p x * (Complex.I * (b x : ℂ)) * (Complex.I * (a x : ℂ) * E x θ t))
      (fun x _ => (hE_deriv_θ x θ t).const_mul (p x * (Complex.I * (b x : ℂ))))
    have heq : (∑ x ∈ S, p x * (Complex.I * (b x : ℂ)) * (Complex.I * (a x : ℂ) * E x θ t)) =
        Fθt θ t := Finset.sum_congr rfl fun x _ => by ring
    rwa [heq] at hsum
  have hFθ_deriv_t : ∀ θ t, HasDerivAt (fun u => Fθ θ u) (Fθt θ t) t := by
    intro θ t
    have hsum := HasDerivAt.fun_sum (u := S)
      (A := fun x u => p x * (Complex.I * (a x : ℂ)) * E x θ u)
      (A' := fun x => p x * (Complex.I * (a x : ℂ)) * (Complex.I * (b x : ℂ) * E x θ t))
      (fun x _ => (hE_deriv_t x θ t).const_mul (p x * (Complex.I * (a x : ℂ))))
    have heq : (∑ x ∈ S, p x * (Complex.I * (a x : ℂ)) * (Complex.I * (b x : ℂ) * E x θ t)) =
        Fθt θ t := Finset.sum_congr rfl fun x _ => by ring
    rwa [heq] at hsum
  have hG_deriv_t : ∀ θ t, HasDerivAt (fun u => G₁ θ u) (Gt θ t) t := by
    intro θ t
    have h1 : (fun u => G₁ θ u) = fun u => ∑ x ∈ S, q x * E x θ u := funext fun u => hG θ u
    rw [h1]
    have hsum := HasDerivAt.fun_sum (u := S) (A := fun x u => q x * E x θ u)
      (A' := fun x => q x * (Complex.I * (b x : ℂ) * E x θ t))
      (fun x _ => (hE_deriv_t x θ t).const_mul (q x))
    have heq : (∑ x ∈ S, q x * (Complex.I * (b x : ℂ) * E x θ t)) = Gt θ t :=
      Finset.sum_congr rfl fun x _ => by ring
    rwa [heq] at hsum
  let Mp : ℝ := ∑ x ∈ S, ‖p x‖
  let Mq : ℝ := ∑ x ∈ S, ‖q x‖
  let Mθ : ℝ := ∑ x ∈ S, ‖p x‖ * ‖(a x : ℂ)‖
  let Mt : ℝ := ∑ x ∈ S, ‖p x‖ * ‖(b x : ℂ)‖
  let Mθt : ℝ := ∑ x ∈ S, ‖p x‖ * ‖(a x : ℂ)‖ * ‖(b x : ℂ)‖
  have hF_le : ∀ θ t, ‖F θ t‖ ≤ Mp := by
    intro θ t; rw [hF]
    calc ‖∑ x ∈ S, p x * E x θ t‖ ≤ ∑ x ∈ S, ‖p x * E x θ t‖ := norm_sum_le _ _
      _ = Mp := Finset.sum_congr rfl fun x _ => by rw [norm_mul, hE_norm, mul_one]
  have hG_le : ∀ θ t, ‖G₁ θ t‖ ≤ Mq := by
    intro θ t; rw [hG]
    calc ‖∑ x ∈ S, q x * E x θ t‖ ≤ ∑ x ∈ S, ‖q x * E x θ t‖ := norm_sum_le _ _
      _ = Mq := Finset.sum_congr rfl fun x _ => by rw [norm_mul, hE_norm, mul_one]
  have hFθ_le : ∀ θ t, ‖Fθ θ t‖ ≤ Mθ := by
    intro θ t
    calc ‖Fθ θ t‖ ≤ ∑ x ∈ S, ‖p x * (Complex.I * (a x : ℂ)) * E x θ t‖ := norm_sum_le _ _
      _ = Mθ := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hE_norm, mul_one]
  have hFt_le : ∀ θ t, ‖Ft θ t‖ ≤ Mt := by
    intro θ t
    calc ‖Ft θ t‖ ≤ ∑ x ∈ S, ‖p x * (Complex.I * (b x : ℂ)) * E x θ t‖ := norm_sum_le _ _
      _ = Mt := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hE_norm, mul_one]
  have hFθt_le : ∀ θ t, ‖Fθt θ t‖ ≤ Mθt := by
    intro θ t
    calc ‖Fθt θ t‖
        ≤ ∑ x ∈ S, ‖p x * (Complex.I * (a x : ℂ)) * (Complex.I * (b x : ℂ)) * E x θ t‖ :=
          norm_sum_le _ _
      _ = Mθt := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
          hE_norm, mul_one]
  have hMq_nn : 0 ≤ Mq := Finset.sum_nonneg fun x _ => norm_nonneg _
  let cF : ℝ := (3 * δ / 4) / (Mq + 1)
  have hcF_pos : 0 < cF := by positivity
  have hprod_lb : ∀ θ t, 3 * δ / 4 < ‖F θ t * G₁ θ t‖ := by
    intro θ t
    have h1 := hprod θ t
    have h2 : ‖(δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)‖ = δ := by
      have harg : Complex.I * (D : ℂ) * (t : ℂ) = Complex.I * (((D : ℝ) * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, harg, norm_exp_I_real, mul_one]
    have htri : ‖(δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)‖ - ‖F θ t * G₁ θ t‖ ≤
        ‖F θ t * G₁ θ t - (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le ((δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t))
        (F θ t * G₁ θ t)
    linarith
  have hF_lb : ∀ θ t, cF ≤ ‖F θ t‖ := by
    intro θ t
    have h1 := hprod_lb θ t
    rw [norm_mul] at h1
    have h2 : ‖F θ t‖ * ‖G₁ θ t‖ ≤ ‖F θ t‖ * (Mq + 1) :=
      mul_le_mul_of_nonneg_left (le_trans (hG_le θ t) (by linarith)) (norm_nonneg _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Mq + 1)]
    linarith
  have hF_ne : ∀ θ t, F θ t ≠ 0 := by
    intro θ t h0
    have := hF_lb θ t
    rw [h0, norm_zero] at this
    linarith
  have hE_cont_t : ∀ x θ, Continuous (fun t => E x θ t) := fun x θ =>
    continuous_iff_continuousAt.mpr fun t => (hE_deriv_t x θ t).continuousAt
  have hF_cont_t : ∀ θ, Continuous (fun t => F θ t) := fun θ =>
    continuous_iff_continuousAt.mpr fun t => (hF_deriv_t θ t).continuousAt
  have hFt_cont_t : ∀ θ, Continuous (fun t => Ft θ t) := fun θ => by
    unfold Ft; exact continuous_finsetSum S fun x _ => continuous_const.mul (hE_cont_t x θ)
  have hFθ_cont_t : ∀ θ, Continuous (fun t => Fθ θ t) := fun θ => by
    unfold Fθ; exact continuous_finsetSum S fun x _ => continuous_const.mul (hE_cont_t x θ)
  have hFθt_cont_t : ∀ θ, Continuous (fun t => Fθt θ t) := fun θ => by
    unfold Fθt; exact continuous_finsetSum S fun x _ => continuous_const.mul (hE_cont_t x θ)
  have hGt_cont_t : ∀ θ, Continuous (fun t => Gt θ t) := fun θ => by
    unfold Gt; exact continuous_finsetSum S fun x _ => continuous_const.mul (hE_cont_t x θ)
  have hF_per : ∀ θ, F θ (2 * Real.pi) = F θ 0 := by
    intro θ; rw [hF, hF]
    exact Finset.sum_congr rfl fun x _ => congr_arg (p x * ·) (hE_per x θ)
  have hG_per : ∀ θ, G₁ θ (2 * Real.pi) = G₁ θ 0 := by
    intro θ; rw [hG, hG]
    exact Finset.sum_congr rfl fun x _ => congr_arg (q x * ·) (hE_per x θ)
  let W : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..(2 * Real.pi), Ft θ t / F θ t
  let B : ℝ := (Mθt * Mp + Mt * Mθ) / cF ^ 2
  have hW_deriv : ∀ θ : ℝ, HasDerivAt W 0 θ := by
    intro θ
    let H : ℝ → ℝ → ℂ := fun u t => Ft u t / F u t
    let H' : ℝ → ℝ → ℂ := fun u t => (Fθt u t * F u t - Ft u t * Fθ u t) / (F u t) ^ 2
    have hH_deriv : ∀ u t, HasDerivAt (fun s => H s t) (H' u t) u := fun u t =>
      (hFt_deriv_θ u t).div (hF_deriv_θ u t) (hF_ne u t)
    have hH_cont_t : ∀ u, Continuous (H u) := fun u =>
      (hFt_cont_t u).div (hF_cont_t u) (hF_ne u)
    have hH'_cont_t : ∀ u, Continuous (H' u) := fun u =>
      (((hFθt_cont_t u).mul (hF_cont_t u)).sub ((hFt_cont_t u).mul (hFθ_cont_t u))).div
        ((hF_cont_t u).pow 2) (fun t => pow_ne_zero 2 (hF_ne u t))
    have hH'_le : ∀ u t, ‖H' u t‖ ≤ B := by
      intro u t
      rw [norm_div, norm_pow]
      have hnum : ‖Fθt u t * F u t - Ft u t * Fθ u t‖ ≤ Mθt * Mp + Mt * Mθ := by
        calc ‖Fθt u t * F u t - Ft u t * Fθ u t‖
            ≤ ‖Fθt u t * F u t‖ + ‖Ft u t * Fθ u t‖ := norm_sub_le _ _
          _ = ‖Fθt u t‖ * ‖F u t‖ + ‖Ft u t‖ * ‖Fθ u t‖ := by rw [norm_mul, norm_mul]
          _ ≤ Mθt * Mp + Mt * Mθ := add_le_add
              (mul_le_mul (hFθt_le u t) (hF_le u t) (norm_nonneg _) (by positivity))
              (mul_le_mul (hFt_le u t) (hFθ_le u t) (norm_nonneg _) (by positivity))
      have hden : cF ^ 2 ≤ ‖F u t‖ ^ 2 :=
        pow_le_pow_left₀ hcF_pos.le (hF_lb u t) 2
      have hnum_nn : 0 ≤ Mθt * Mp + Mt * Mθ := by positivity
      calc ‖Fθt u t * F u t - Ft u t * Fθ u t‖ / ‖F u t‖ ^ 2
          ≤ (Mθt * Mp + Mt * Mθ) / ‖F u t‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ (Mθt * Mp + Mt * Mθ) / cF ^ 2 :=
            div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hcF_pos) hden
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := 0) (b := 2 * Real.pi)
      (F := H) (F' := H') (bound := fun _ => B) (x₀ := θ) (s := Set.univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun u => (hH_cont_t u).aestronglyMeasurable)
      ((hH_cont_t θ).intervalIntegrable _ _)
      (hH'_cont_t θ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t _ u _ => hH'_le u t)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun t _ u _ => hH_deriv u t)).2
    have hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), H' θ t = 0 := by
      have hanti : ∀ t, HasDerivAt (fun u => Fθ θ u / F θ u) (H' θ t) t := by
        intro t
        have hd := (hFθ_deriv_t θ t).div (hF_deriv_t θ t) (hF_ne θ t)
        have heq : (Fθt θ t * F θ t - Fθ θ t * Ft θ t) / (F θ t) ^ 2 = H' θ t := by
          unfold H'; ring
        rwa [heq] at hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hanti t)
        ((hH'_cont_t θ).intervalIntegrable _ _)]
      have hFθ_per : Fθ θ (2 * Real.pi) = Fθ θ 0 := by
        simp only [Fθ]; exact Finset.sum_congr rfl fun x _ => by rw [hE_per]
      rw [hF_per θ, hFθ_per, sub_self]
    rwa [hint0] at hleib
  have hW_const : W 0 = W (Real.pi / D) :=
    is_const_of_deriv_eq_zero (fun θ => (hW_deriv θ).differentiableAt)
      (fun θ => (hW_deriv θ).deriv) 0 (Real.pi / D)
  have hW0 : W 0 = 0 :=
    integral_logDeriv_eq_zero_of_norm_sub_one (hF_deriv_t 0) (hFt_cont_t 0) (hF_per 0) hF0
  let θ₁ : ℝ := Real.pi / D
  have hWG1 : ∫ t in (0 : ℝ)..(2 * Real.pi), Gt θ₁ t / G₁ θ₁ t = 0 :=
    integral_logDeriv_eq_zero_of_norm_sub_one (hG_deriv_t θ₁) (hGt_cont_t θ₁) (hG_per θ₁) hG1
  let R : ℝ → ℂ := fun t =>
    F θ₁ t * G₁ θ₁ t * ((δ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (D : ℂ) * t)))
  let R' : ℝ → ℂ := fun t =>
    (Ft θ₁ t * G₁ θ₁ t + F θ₁ t * Gt θ₁ t -
      F θ₁ t * G₁ θ₁ t * (Complex.I * (D : ℂ))) *
      ((δ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (D : ℂ) * t)))
  have hR_deriv : ∀ t, HasDerivAt R (R' t) t := by
    intro t
    have h1 := (hF_deriv_t θ₁ t).fun_mul (hG_deriv_t θ₁ t)
    have hlin : HasDerivAt (fun u : ℝ => -(Complex.I * (D : ℂ) * (u : ℂ)))
        (-(Complex.I * (D : ℂ))) t := by
      have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hmul := hu.const_mul (-(Complex.I * (D : ℂ)))
      have heq : (fun u : ℝ => -(Complex.I * (D : ℂ)) * (u : ℂ)) =
          (fun u : ℝ => -(Complex.I * (D : ℂ) * (u : ℂ))) := funext fun u => by ring
      rw [heq, mul_one] at hmul
      exact hmul
    have h2 := hlin.cexp.const_mul ((δ : ℂ)⁻¹)
    have h3 := h1.fun_mul h2
    have hR'eq : (Ft θ₁ t * G₁ θ₁ t + F θ₁ t * Gt θ₁ t) *
        ((δ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (D : ℂ) * (t : ℂ)))) +
        F θ₁ t * G₁ θ₁ t * ((δ : ℂ)⁻¹ * (Complex.exp (-(Complex.I * (D : ℂ) * (t : ℂ))) *
          -(Complex.I * (D : ℂ)))) = R' t := by
      unfold R'; ring
    rwa [hR'eq] at h3
  have hR'_cont : Continuous R' := by
    unfold R'
    have hG_cont : Continuous (fun t => G₁ θ₁ t) :=
      continuous_iff_continuousAt.mpr fun t => (hG_deriv_t θ₁ t).continuousAt
    have hexp_cont : Continuous (fun t : ℝ => Complex.exp (-(Complex.I * (D : ℂ) * (t : ℂ)))) := by
      fun_prop
    exact (((((hFt_cont_t θ₁).mul hG_cont).add ((hF_cont_t θ₁).mul (hGt_cont_t θ₁))).sub
      (((hF_cont_t θ₁).mul hG_cont).mul continuous_const)).mul
      (continuous_const.mul hexp_cont))
  have hR_per : R (2 * Real.pi) = R 0 := by
    simp only [R]
    have hexp : Complex.exp (-(Complex.I * (D : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * (D : ℂ) * ((0 : ℝ) : ℂ))) := by
      let k : ℤ := -(D : ℤ)
      have hk : (k : ℂ) = -(D : ℂ) := by simp [k]
      have h1 : -(Complex.I * (D : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          0 + Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) := by
        rw [hk]; ring
      rw [h1, exp_add_two_pi_int 0 k]
      simp
    rw [hF_per θ₁, hG_per θ₁, hexp]
  have hR_close : ∀ t, ‖R t - 1‖ < 1 / 2 := by
    intro t
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hinv : (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t) *
        ((δ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (D : ℂ) * t))) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hδC, one_mul, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero]
    have hdiff : R t - 1 = (F θ₁ t * G₁ θ₁ t - (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)) *
        ((δ : ℂ)⁻¹ * Complex.exp (-(Complex.I * (D : ℂ) * t))) := by
      simp only [R]; rw [sub_mul, hinv]
    rw [hdiff, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have hexp1 : ‖Complex.exp (-(Complex.I * (D : ℂ) * (t : ℂ)))‖ = 1 := by
      have : -(Complex.I * (D : ℂ) * (t : ℂ)) = Complex.I * (((-(D : ℝ) * t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, norm_exp_I_real]
    rw [hexp1, mul_one]
    have h1 := hprod θ₁ t
    have h2 : ‖F θ₁ t * G₁ θ₁ t - (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)‖ * δ⁻¹ <
        (δ / 4) * δ⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hδ)
    have h3 : (δ / 4) * δ⁻¹ = 1 / 4 := by field_simp
    linarith
  have hWR : ∫ t in (0 : ℝ)..(2 * Real.pi), R' t / R t = 0 :=
    integral_logDeriv_eq_zero_of_norm_sub_one hR_deriv hR'_cont hR_per hR_close
  have hG_ne : ∀ t, G₁ θ₁ t ≠ 0 := by
    intro t h0
    have := hG1 t
    rw [h0, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  have hR_logderiv : ∀ t, R' t / R t =
      Ft θ₁ t / F θ₁ t + Gt θ₁ t / G₁ θ₁ t - Complex.I * (D : ℂ) := by
    intro t
    have hFne := hF_ne θ₁ t
    have hGne := hG_ne t
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hexp_ne : Complex.exp (-(Complex.I * (D : ℂ) * (t : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    simp only [R, R']
    field_simp
  have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), R' t / R t =
      W θ₁ + (∫ t in (0 : ℝ)..(2 * Real.pi), Gt θ₁ t / G₁ θ₁ t) -
        (2 * Real.pi : ℝ) • (Complex.I * (D : ℂ)) := by
    simp_rw [hR_logderiv]
    have hi1 : IntervalIntegrable (fun t => Ft θ₁ t / F θ₁ t) volume 0 (2 * Real.pi) :=
      ((hFt_cont_t θ₁).div (hF_cont_t θ₁) (hF_ne θ₁)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => Gt θ₁ t / G₁ θ₁ t) volume 0 (2 * Real.pi) :=
      ((hGt_cont_t θ₁).div
        (continuous_iff_continuousAt.mpr fun t => (hG_deriv_t θ₁ t).continuousAt)
        hG_ne).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, sub_zero]
  rw [hWR, ← hW_const, hW0, hWG1, zero_add, zero_sub] at hint_eq
  have hzero : (2 * Real.pi : ℂ) * (Complex.I * (D : ℂ)) = 0 := by
    have : -((2 * Real.pi : ℝ) • (Complex.I * (D : ℂ))) = 0 := hint_eq.symm
    rw [neg_eq_zero, Complex.real_smul] at this
    simpa using this
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  exact mul_ne_zero hpi (mul_ne_zero Complex.I_ne_zero hDC) hzero

/-!
## Section 5: Bridge from atomic limits on Gamma to winding contradiction
-/

private lemma bridge_contradiction
    {f g : lp (fun _ : ℤ => ℂ) 1}
    (hf_sum1 : (∑' k : ℤ, f k) = 1)
    (hg_sum1 : (∑' k : ℤ, g k * (-1 : ℂ) ^ k) = 1)
    {δ : ℝ} (hδ : 0 < δ)
    {u v : ℕ → lp (fun _ : ℤ => ℂ) 1}
    (hu_close : ∀ N, ‖u N - f‖ < 1 / 4)
    (hv_close : ∀ N, ‖v N - g‖ < 1 / 4)
    (huv_conv : ∀ (N : ℕ) (n : ℤ),
      (lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) (δ : ℂ)) n = ∑' k : ℤ, u N k * v N (n - k)) :
    False := by
  classical
  let Cu : ℝ := ‖f‖ + 1 / 4
  let Cv : ℝ := ‖g‖ + 1 / 4
  have hCu_nn : 0 ≤ Cu := by positivity
  have hCv_nn : 0 ≤ Cv := by positivity
  have hCu : ∀ N, ‖u N‖ ≤ Cu := fun N => by
    have h := norm_add_le (u N - f) f
    rw [sub_add_cancel] at h
    dsimp only [Cu]
    linarith [hu_close N]
  have hCv : ∀ N, ‖v N‖ ≤ Cv := fun N => by
    have h := norm_add_le (v N - g) g
    rw [sub_add_cancel] at h
    dsimp only [Cv]
    linarith [hv_close N]
  have hCh : ∀ (N : ℕ), ‖lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) (δ : ℂ)‖ ≤ δ := fun N => by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1), Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
  let U_at : Γ → ℂ := atomLim u
  let V_at : Γ → ℂ := atomLim v
  let f_at : Γ → ℂ := atomLim (fun _ => f)
  let g_at : Γ → ℂ := atomLim (fun _ => g)
  have hU_sum : Summable (fun α : Γ => ‖U_at α‖) := (summable_and_tsum_norm_atomLim hCu).1
  have hU_le : (∑' α : Γ, ‖U_at α‖) ≤ Cu := (summable_and_tsum_norm_atomLim hCu).2
  have hV_sum : Summable (fun α : Γ => ‖V_at α‖) := (summable_and_tsum_norm_atomLim hCv).1
  have hV_le : (∑' α : Γ, ‖V_at α‖) ≤ Cv := (summable_and_tsum_norm_atomLim hCv).2
  have hUf_pair := summable_and_tsum_norm_atomLim (u := fun N => u N - f) (C := 1 / 4)
    (fun N => (hu_close N).le)
  have hUf_eq : (fun α : Γ => ‖atomLim (fun N => u N - f) α‖) = fun α => ‖U_at α - f_at α‖ :=
    funext fun α => congrArg norm (atomLim_sub hCu (fun _ => le_rfl) α)
  have hUf_sum : Summable (fun α : Γ => ‖U_at α - f_at α‖) := hUf_eq ▸ hUf_pair.1
  have hUf_le : (∑' α : Γ, ‖U_at α - f_at α‖) ≤ 1 / 4 := hUf_eq ▸ hUf_pair.2
  have hVg_pair := summable_and_tsum_norm_atomLim (u := fun N => v N - g) (C := 1 / 4)
    (fun N => (hv_close N).le)
  have hVg_eq : (fun α : Γ => ‖atomLim (fun N => v N - g) α‖) = fun α => ‖V_at α - g_at α‖ :=
    funext fun α => congrArg norm (atomLim_sub hCv (fun _ => le_rfl) α)
  have hVg_sum : Summable (fun α : Γ => ‖V_at α - g_at α‖) := hVg_eq ▸ hVg_pair.1
  have hVg_le : (∑' α : Γ, ‖V_at α - g_at α‖) ≤ 1 / 4 := hVg_eq ▸ hVg_pair.2
  have hconv_at : ∀ y : Γ, (if y = γΓ then (δ : ℂ) else 0) = ∑' α : Γ, U_at α * V_at (y - α) := by
    intro y
    have hc := atomLim_conv hCu hCv hCh hCv_nn huv_conv y
    have hs := atomLim_single (δ : ℂ)
    by_cases hy : y = γΓ
    · subst hy; rw [if_pos rfl, ← hs.1]; exact hc
    · rw [if_neg hy, ← hs.2 y hy]; exact hc
  -- Choose truncation tolerance eta and finite support S0
  let η : ℝ := min (1 / 8) (δ / (8 * (Cu + Cv + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_eig : η ≤ 1 / 8 := min_le_left _ _
  have hη_mul : (Cu + Cv) * η < δ / 4 := by
    have h1 : η ≤ δ / (8 * (Cu + Cv + 1)) := min_le_right _ _
    have h2 : (Cu + Cv) * η ≤ (Cu + Cv) * (δ / (8 * (Cu + Cv + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (Cu + Cv) * (δ / (8 * (Cu + Cv + 1))) < (Cu + Cv + 1) * (δ / (8 * (Cu + Cv + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h4 : (Cu + Cv + 1) * (δ / (8 * (Cu + Cv + 1))) = δ / 8 := by
      have hne : Cu + Cv + 1 ≠ 0 := by linarith
      field_simp
    linarith
  have hS1 : ∀ᶠ s : Finset Γ in Filter.atTop, (∑' α : Γ, ‖U_at α‖) - η < ∑ α ∈ s, ‖U_at α‖ :=
    hU_sum.hasSum (Ioi_mem_nhds (by linarith))
  have hS2 : ∀ᶠ s : Finset Γ in Filter.atTop, (∑' α : Γ, ‖V_at α‖) - η < ∑ α ∈ s, ‖V_at α‖ :=
    hV_sum.hasSum (Ioi_mem_nhds (by linarith))
  obtain ⟨S₀, hS₀_U, hS₀_V⟩ := (hS1.and hS2).exists
  have hU_tail : (∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖) < η := by
    have hsp := hU_sum.sum_add_tsum_compl (s := S₀)
    linarith
  have hV_tail : (∑' α : (S₀ᶜ : Set Γ), ‖V_at α.1‖) < η := by
    have hsp := hV_sum.sum_add_tsum_compl (s := S₀)
    linarith
  let P : Γ → ℂ := fun α => if α ∈ S₀ then U_at α else 0
  let Q : Γ → ℂ := fun α => if α ∈ S₀ then V_at α else 0
  have hPU_ind : (fun α : Γ => ‖P α - U_at α‖) = (S₀ᶜ : Set Γ).indicator (fun α => ‖U_at α‖) := by
    ext α
    by_cases hα : α ∈ S₀
    · simp [P, hα, Set.indicator_of_notMem]
    · simp [P, hα, Set.indicator_of_mem]
  have hQV_ind : (fun α : Γ => ‖Q α - V_at α‖) = (S₀ᶜ : Set Γ).indicator (fun α => ‖V_at α‖) := by
    ext α
    by_cases hα : α ∈ S₀
    · simp [Q, hα, Set.indicator_of_notMem]
    · simp [Q, hα, Set.indicator_of_mem]
  have hPU_sum : Summable (fun α : Γ => ‖P α - U_at α‖) := by
    rw [hPU_ind]; exact hU_sum.indicator _
  have hQV_sum : Summable (fun α : Γ => ‖Q α - V_at α‖) := by
    rw [hQV_ind]; exact hV_sum.indicator _
  have hPU_lt : (∑' α : Γ, ‖P α - U_at α‖) < η := by
    rw [hPU_ind, ← tsum_subtype (S₀ᶜ : Set Γ) (fun α => ‖U_at α‖)]
    exact hU_tail
  have hQV_lt : (∑' α : Γ, ‖Q α - V_at α‖) < η := by
    rw [hQV_ind, ← tsum_subtype (S₀ᶜ : Set Γ) (fun α => ‖V_at α‖)]
    exact hV_tail
  -- Build integer homomorphisms on subgroup G containing e1, gamma, S0
  obtain ⟨D, hD, G, ψ₁, ψ₂, he1, hγ, hS₀_mem, hψ_e1, hψ_γ⟩ := exists_int_homs S₀
  let S₀' : Finset G :=
    S₀.attach.map ⟨fun x : {a // a ∈ S₀} => (⟨x.1, hS₀_mem x.1 x.2⟩ : G),
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : G → Γ) h)⟩
  have hmem_S₀' : ∀ x : G, x ∈ S₀' ↔ x.1 ∈ S₀ := by
    intro x
    simp only [S₀', Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.1 := congrArg (Subtype.val : G → Γ) hax
      rwa [← this]
    · intro hx; exact ⟨x.1, hx, Subtype.ext rfl⟩
  let E : G → ℝ → ℝ → ℂ := fun x θ t =>
    Complex.exp (Complex.I * ((ψ₁ x : ℂ) * θ + (ψ₂ x : ℂ) * t))
  have hE_norm : ∀ x θ t, ‖E x θ t‖ = 1 := by
    intro x θ t
    have harg : Complex.I * ((ψ₁ x : ℂ) * (θ : ℂ) + (ψ₂ x : ℂ) * (t : ℂ)) =
        Complex.I * (((ψ₁ x : ℝ) * θ + (ψ₂ x : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
    change ‖Complex.exp _‖ = 1
    rw [harg, norm_exp_I_real]
  have hE_add : ∀ x y θ t, E (x + y) θ t = E x θ t * E y θ t := by
    intro x y θ t
    change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add, map_add, map_add]
    congr 1; push_cast; ring
  let F : ℝ → ℝ → ℂ := fun θ t => ∑ x ∈ S₀', U_at x.1 * E x θ t
  let G₁ : ℝ → ℝ → ℂ := fun θ t => ∑ x ∈ S₀', V_at x.1 * E x θ t
  -- Bound product F * G1 - delta * exp(i * D * t)
  let γ' : G := ⟨γΓ, hγ⟩
  have hE_γ : ∀ θ t, E γ' θ t = Complex.exp (Complex.I * (D : ℂ) * t) := by
    intro θ t
    have h1 := (hψ_γ hγ).1
    have h2 := (hψ_γ hγ).2
    change Complex.exp (Complex.I * ((ψ₁ ⟨γΓ, hγ⟩ : ℂ) * θ + (ψ₂ ⟨γΓ, hγ⟩ : ℂ) * t)) = _
    rw [h1, h2]
    congr 1; push_cast; ring
  have hprod : ∀ θ t, ‖F θ t * G₁ θ t - (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t)‖ < δ / 4 := by
    intro θ t
    let T' : Finset G := insert γ' ((S₀' ×ˢ S₀').image fun p => p.1 + p.2)
    have hmul_expand : F θ t * G₁ θ t =
        ∑ z ∈ T', (∑ x ∈ S₀, P x * Q (z.1 - x)) * E z θ t := by
      have h1 : F θ t * G₁ θ t =
          ∑ p ∈ S₀' ×ˢ S₀', (U_at p.1.1 * V_at p.2.1) * E (p.1 + p.2) θ t := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hE_add]; ring
      rw [h1]
      have hfib : (∑ p ∈ S₀' ×ˢ S₀', (U_at p.1.1 * V_at p.2.1) * E (p.1 + p.2) θ t) =
          ∑ z ∈ T', ∑ p ∈ (S₀' ×ˢ S₀').filter (fun p => p.1 + p.2 = z),
            (U_at p.1.1 * V_at p.2.1) * E (p.1 + p.2) θ t := by
        refine (Finset.sum_fiberwise_of_maps_to (s := S₀' ×ˢ S₀') (t := T')
          (g := fun p : G × G => p.1 + p.2) ?_ _).symm
        intro p hp
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
      rw [hfib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hpull : (∑ p ∈ (S₀' ×ˢ S₀').filter (fun p => p.1 + p.2 = z),
            (U_at p.1.1 * V_at p.2.1) * E (p.1 + p.2) θ t) =
          (∑ p ∈ (S₀' ×ˢ S₀').filter (fun p => p.1 + p.2 = z),
            U_at p.1.1 * V_at p.2.1) * E z θ t := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hpull]
      congr 1
      rw [Finset.sum_filter, Finset.sum_product]
      dsimp only
      have hinner : ∀ x ∈ S₀',
          (∑ y ∈ S₀', if x + y = z then U_at x.1 * V_at y.1 else 0) = P x.1 * Q (z.1 - x.1) := by
        intro x hx
        have hx0 : x.1 ∈ S₀ := (hmem_S₀' x).mp hx
        have hif : ∀ y : G, (if x + y = z then U_at x.1 * V_at y.1 else 0) =
            if y = z - x then U_at x.1 * V_at y.1 else 0 := by
          intro y
          have heq : (x + y = z) ↔ (y = z - x) :=
            ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
          simp only [heq]
        rw [Finset.sum_congr rfl (fun y _ => hif y)]
        simp only [Finset.sum_ite_eq']
        by_cases hzx : z - x ∈ S₀'
        · have hzx0 : z.1 - x.1 ∈ S₀ := (hmem_S₀' (z - x)).mp hzx
          simp only [if_pos hzx, P, Q, if_pos hx0, if_pos hzx0, AddSubgroup.coe_sub]
        · have hzx0 : z.1 - x.1 ∉ S₀ := fun h => hzx ((hmem_S₀' (z - x)).mpr h)
          simp only [if_neg hzx, Q, if_neg hzx0, mul_zero]
      rw [Finset.sum_congr rfl hinner]
      simp only [S₀', Finset.sum_map]
      exact Finset.sum_attach S₀ (fun x => P x * Q (z.1 - x))
    have hδ_expand : (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t) =
        ∑ z ∈ T', (if z = γ' then (δ : ℂ) else 0) * E z θ t := by
      have hite : (fun z : G => (if z = γ' then (δ : ℂ) else 0) * E z θ t) =
          fun z => if z = γ' then (δ : ℂ) * E γ' θ t else 0 := by
        ext z; split_ifs with hz
        · subst hz; rfl
        · simp
      rw [hite, Finset.sum_ite_eq' T' γ', if_pos (Finset.mem_insert_self _ _), hE_γ]
    have hdiff_eq : F θ t * G₁ θ t - (δ : ℂ) * Complex.exp (Complex.I * (D : ℂ) * t) =
        ∑ z ∈ T', ((∑ x ∈ S₀, P x * Q (z.1 - x)) - (if z.1 = γΓ then (δ : ℂ) else 0)) * E z θ t := by
      rw [hmul_expand, hδ_expand, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzeq : (z = γ') ↔ (z.1 = γΓ) := Subtype.ext_iff
      simp only [hzeq]; ring
    rw [hdiff_eq]
    let T : Finset Γ := T'.image Subtype.val
    have hstep1 : ‖∑ z ∈ T', ((∑ x ∈ S₀, P x * Q (z.1 - x)) - (if z.1 = γΓ then (δ : ℂ) else 0)) * E z θ t‖ ≤
        ∑ y ∈ T, ‖(∑ x ∈ S₀, P x * Q (y - x)) - (if y = γΓ then (δ : ℂ) else 0)‖ := by
      calc ‖∑ z ∈ T', ((∑ x ∈ S₀, P x * Q (z.1 - x)) - (if z.1 = γΓ then (δ : ℂ) else 0)) * E z θ t‖
          ≤ ∑ z ∈ T', ‖((∑ x ∈ S₀, P x * Q (z.1 - x)) - (if z.1 = γΓ then (δ : ℂ) else 0)) * E z θ t‖ :=
            norm_sum_le _ _
        _ = ∑ z ∈ T', ‖(∑ x ∈ S₀, P x * Q (z.1 - x)) - (if z.1 = γΓ then (δ : ℂ) else 0)‖ :=
            Finset.sum_congr rfl fun z _ => by rw [norm_mul, hE_norm, mul_one]
        _ = ∑ y ∈ T, ‖(∑ x ∈ S₀, P x * Q (y - x)) - (if y = γΓ then (δ : ℂ) else 0)‖ :=
            (Finset.sum_image (f := fun y => ‖(∑ x ∈ S₀, P x * Q (y - x)) - (if y = γΓ then (δ : ℂ) else 0)‖)
              (fun _ _ _ _ h => Subtype.ext h)).symm
    have hpoint : ∀ y : Γ,
        ‖(∑ x ∈ S₀, P x * Q (y - x)) - (if y = γΓ then (δ : ℂ) else 0)‖ ≤
          (∑ x ∈ S₀, ‖U_at x‖ * ‖Q (y - x) - V_at (y - x)‖) +
          (∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖ * ‖V_at (y - α.1)‖) := by
      intro y
      rw [hconv_at y]
      have hprod_y : Summable (fun α : Γ => ‖U_at α * V_at (y - α)‖) := by
        have hv_sh : Summable (fun α : Γ => ‖V_at (y - α)‖) :=
          (Equiv.subLeft y).summable_iff (f := fun β : Γ => ‖V_at β‖) |>.mpr hV_sum
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_)
          (hv_sh.mul_left (∑' β : Γ, ‖U_at β‖))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hU_sum.le_tsum α (fun _ _ => norm_nonneg _)) (norm_nonneg _)
      have hsp := hprod_y.of_norm.sum_add_tsum_compl (s := S₀)
      rw [← hsp]
      have hsub1 : (∑ x ∈ S₀, P x * Q (y - x)) -
          ((∑ x ∈ S₀, U_at x * V_at (y - x)) + ∑' α : (S₀ᶜ : Set Γ), U_at α.1 * V_at (y - α.1)) =
          (∑ x ∈ S₀, U_at x * (Q (y - x) - V_at (y - x))) -
          (∑' α : (S₀ᶜ : Set Γ), U_at α.1 * V_at (y - α.1)) := by
        have hPsum : (∑ x ∈ S₀, P x * Q (y - x)) - (∑ x ∈ S₀, U_at x * V_at (y - x)) =
            ∑ x ∈ S₀, U_at x * (Q (y - x) - V_at (y - x)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [P, if_pos hx]; ring
        rw [← sub_sub, hPsum]
      rw [hsub1]
      calc ‖(∑ x ∈ S₀, U_at x * (Q (y - x) - V_at (y - x))) -
              (∑' α : (S₀ᶜ : Set Γ), U_at α.1 * V_at (y - α.1))‖
          ≤ ‖∑ x ∈ S₀, U_at x * (Q (y - x) - V_at (y - x))‖ +
            ‖∑' α : (S₀ᶜ : Set Γ), U_at α.1 * V_at (y - α.1)‖ := norm_sub_le _ _
        _ ≤ (∑ x ∈ S₀, ‖U_at x * (Q (y - x) - V_at (y - x))‖) +
            (∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1 * V_at (y - α.1)‖) :=
            add_le_add (norm_sum_le _ _) (norm_tsum_le_tsum_norm (hprod_y.subtype _))
        _ = (∑ x ∈ S₀, ‖U_at x‖ * ‖Q (y - x) - V_at (y - x)‖) +
            (∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖ * ‖V_at (y - α.1)‖) := by
            congr 1
            · exact Finset.sum_congr rfl fun x _ => norm_mul _ _
            · exact tsum_congr fun α => norm_mul _ _
    have hsum_T1 : (∑ y ∈ T, ∑ x ∈ S₀, ‖U_at x‖ * ‖Q (y - x) - V_at (y - x)‖) ≤ Cu * η := by
      rw [Finset.sum_comm]
      calc (∑ x ∈ S₀, ∑ y ∈ T, ‖U_at x‖ * ‖Q (y - x) - V_at (y - x)‖)
          = ∑ x ∈ S₀, ‖U_at x‖ * ∑ y ∈ T, ‖Q (y - x) - V_at (y - x)‖ :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum T _ _).symm
        _ ≤ ∑ x ∈ S₀, ‖U_at x‖ * η := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hinj : Function.Injective (fun y : Γ => y - x) := fun _ _ h => sub_left_injective h
            have hle : (∑ y ∈ T, ‖Q (y - x) - V_at (y - x)‖) =
                ∑ β ∈ T.image (fun y => y - x), ‖Q β - V_at β‖ :=
              (Finset.sum_image (f := fun β => ‖Q β - V_at β‖) (fun _ _ _ _ h => hinj h)).symm
            rw [hle]
            exact le_trans (hQV_sum.sum_le_tsum _ (fun _ _ => norm_nonneg _)) hQV_lt.le
        _ = (∑ x ∈ S₀, ‖U_at x‖) * η := (Finset.sum_mul S₀ _ _).symm
        _ ≤ Cu * η := mul_le_mul_of_nonneg_right
            (le_trans (hU_sum.sum_le_tsum S₀ (fun _ _ => norm_nonneg _)) hU_le) hη_pos.le
    have hsum_T2 : (∑ y ∈ T, ∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖ * ‖V_at (y - α.1)‖) ≤ Cv * η := by
      have hterm_s : ∀ y ∈ T, Summable (fun α : (S₀ᶜ : Set Γ) => ‖U_at α.1‖ * ‖V_at (y - α.1)‖) := by
        intro y _
        have hv_sh : Summable (fun α : Γ => ‖V_at (y - α)‖) :=
          (Equiv.subLeft y).summable_iff (f := fun β : Γ => ‖V_at β‖) |>.mpr hV_sum
        refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (fun α => mul_le_mul_of_nonneg_right (hU_sum.le_tsum α.1 (fun _ _ => norm_nonneg _)) (norm_nonneg _))
          ((hv_sh.subtype _).mul_left (∑' β : Γ, ‖U_at β‖))
      rw [← Summable.tsum_finsetSum hterm_s]
      have htsum_bound : ∀ α : (S₀ᶜ : Set Γ),
          (∑ y ∈ T, ‖U_at α.1‖ * ‖V_at (y - α.1)‖) ≤ ‖U_at α.1‖ * Cv := by
        intro α
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hinj : Function.Injective (fun y : Γ => y - α.1) := fun _ _ h => sub_left_injective h
        have hle : (∑ y ∈ T, ‖V_at (y - α.1)‖) = ∑ β ∈ T.image (fun y => y - α.1), ‖V_at β‖ :=
          (Finset.sum_image (f := fun β => ‖V_at β‖) (fun _ _ _ _ h => hinj h)).symm
        rw [hle]
        exact le_trans (hV_sum.sum_le_tsum _ (fun _ _ => norm_nonneg _)) hV_le
      calc (∑' α : (S₀ᶜ : Set Γ), ∑ y ∈ T, ‖U_at α.1‖ * ‖V_at (y - α.1)‖)
          ≤ ∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖ * Cv :=
            Summable.tsum_le_tsum htsum_bound (summable_sum hterm_s) ((hU_sum.subtype _).mul_right Cv)
        _ = (∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖) * Cv := tsum_mul_right
        _ ≤ η * Cv := mul_le_mul_of_nonneg_right hU_tail.le hCv_nn
        _ = Cv * η := mul_comm _ _
    have htotal : (∑ y ∈ T, ‖(∑ x ∈ S₀, P x * Q (y - x)) - (if y = γΓ then (δ : ℂ) else 0)‖) ≤
        (Cu + Cv) * η := by
      calc (∑ y ∈ T, ‖(∑ x ∈ S₀, P x * Q (y - x)) - (if y = γΓ then (δ : ℂ) else 0)‖)
          ≤ ∑ y ∈ T, ((∑ x ∈ S₀, ‖U_at x‖ * ‖Q (y - x) - V_at (y - x)‖) +
              (∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖ * ‖V_at (y - α.1)‖)) :=
            Finset.sum_le_sum fun y _ => hpoint y
        _ = (∑ y ∈ T, ∑ x ∈ S₀, ‖U_at x‖ * ‖Q (y - x) - V_at (y - x)‖) +
            (∑ y ∈ T, ∑' α : (S₀ᶜ : Set Γ), ‖U_at α.1‖ * ‖V_at (y - α.1)‖) :=
            Finset.sum_add_distrib
        _ ≤ Cu * η + Cv * η := add_le_add hsum_T1 hsum_T2
        _ = (Cu + Cv) * η := by ring
    linarith
  -- Evaluate F at theta = 0 and G1 at theta = pi / D
  have hι_mem : ∀ k : ℤ, ιΓ k ∈ G := by
    intro k
    have h1 : ιΓ k = k • ιΓ 1 := by
      have hsmul : k • (1 : ℤ) = k := by simp
      rw [← map_zsmul ιΓ k 1, hsmul]
    rw [h1]
    exact G.zsmul_mem he1 k
  let ιG : ℤ → G := fun k => ⟨ιΓ k, hι_mem k⟩
  have hιG_inj : Function.Injective ιG := fun _ _ h => ιΓ_injective (congrArg Subtype.val h)
  have hψ_ιG : ∀ k : ℤ, ψ₁ (ιG k) = k * (D : ℤ) ∧ ψ₂ (ιG k) = 0 := by
    intro k
    have hk : ιG k = k • (⟨ιΓ 1, he1⟩ : G) := by
      apply Subtype.ext
      change ιΓ k = k • ιΓ 1
      have hsmul : k • (1 : ℤ) = k := by simp
      rw [← map_zsmul ιΓ k 1, hsmul]
    rw [hk, map_zsmul, map_zsmul, (hψ_e1 he1).1, (hψ_e1 he1).2, zsmul_eq_mul, zsmul_eq_mul,
      mul_zero]
    exact ⟨rfl, rfl⟩
  have hPf_sum : Summable (fun α : Γ => ‖P α - f_at α‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_) (hPU_sum.add hUf_sum)
    have : P α - f_at α = (P α - U_at α) + (U_at α - f_at α) := by ring
    rw [this]; exact norm_add_le _ _
  have hPf_lt : (∑' α : Γ, ‖P α - f_at α‖) < 1 / 2 := by
    have hle : (∑' α : Γ, ‖P α - f_at α‖) ≤ (∑' α : Γ, ‖P α - U_at α‖) + (∑' α : Γ, ‖U_at α - f_at α‖) := by
      rw [← hPU_sum.tsum_add hUf_sum]
      refine Summable.tsum_le_tsum (fun α => ?_) hPf_sum (hPU_sum.add hUf_sum)
      have : P α - f_at α = (P α - U_at α) + (U_at α - f_at α) := by ring
      rw [this]; exact norm_add_le _ _
    linarith
  have hQg_sum : Summable (fun α : Γ => ‖Q α - g_at α‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_) (hQV_sum.add hVg_sum)
    have : Q α - g_at α = (Q α - V_at α) + (V_at α - g_at α) := by ring
    rw [this]; exact norm_add_le _ _
  have hQg_lt : (∑' α : Γ, ‖Q α - g_at α‖) < 1 / 2 := by
    have hle : (∑' α : Γ, ‖Q α - g_at α‖) ≤ (∑' α : Γ, ‖Q α - V_at α‖) + (∑' α : Γ, ‖V_at α - g_at α‖) := by
      rw [← hQV_sum.tsum_add hVg_sum]
      refine Summable.tsum_le_tsum (fun α => ?_) hQg_sum (hQV_sum.add hVg_sum)
      have : Q α - g_at α = (Q α - V_at α) + (V_at α - g_at α) := by ring
      rw [this]; exact norm_add_le _ _
    linarith
  have hf_at_sum : Summable (fun x : G => ‖f_at x.1‖) :=
    (summable_and_tsum_norm_atomLim (u := fun _ => f) (C := ‖f‖) (fun _ => le_rfl)).1.subtype _
  have hg_at_sum : Summable (fun x : G => ‖g_at x.1‖) :=
    (summable_and_tsum_norm_atomLim (u := fun _ => g) (C := ‖g‖) (fun _ => le_rfl)).1.subtype _
  have hF0 : ∀ t, ‖F 0 t - 1‖ < 1 / 2 := by
    intro t
    have hE0 : ∀ k : ℤ, E (ιG k) 0 t = 1 := by
      intro k
      change Complex.exp (Complex.I * ((ψ₁ (ιG k) : ℂ) * (0 : ℝ) + (ψ₂ (ιG k) : ℂ) * t)) = 1
      rw [(hψ_ιG k).2]; simp
    have h1_eq : (1 : ℂ) = ∑' x : G, f_at x.1 * E x 0 t := by
      rw [← hf_sum1]
      have hts : (∑' x : G, f_at x.1 * E x 0 t) = ∑' k : ℤ, f_at (ιG k).1 * E (ιG k) 0 t := by
        symm
        refine hιG_inj.tsum_eq (f := fun x : G => f_at x.1 * E x 0 t) fun x hx => ?_
        simp only [Function.mem_support, ne_eq] at hx
        by_contra hnot
        have hne : ∀ k : ℤ, x.1 ≠ ιΓ k := fun k hk => hnot ⟨k, Subtype.ext hk.symm⟩
        exact hx (by simp [f_at, atomLim_const_eq_zero_of_ne f hne])
      rw [hts]
      refine tsum_congr fun k => ?_
      rw [hE0 k, mul_one]
      exact (atomLim_const_apply f k).symm
    have hF_eq_tsum : F 0 t = ∑' x : G, P x.1 * E x 0 t := by
      rw [tsum_eq_sum (s := S₀')]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [P, if_pos ((hmem_S₀' x).mp hx)]
      · intro x hx
        have hnot : x.1 ∉ S₀ := fun h => hx ((hmem_S₀' x).mpr h)
        simp only [P, if_neg hnot, zero_mul]
    have hPs : Summable (fun x : G => P x.1 * E x 0 t) :=
      summable_of_ne_finset_zero (s := S₀') fun x hx => by
        have hnot : x.1 ∉ S₀ := fun h => hx ((hmem_S₀' x).mpr h)
        simp only [P, if_neg hnot, zero_mul]
    have hfs : Summable (fun x : G => f_at x.1 * E x 0 t) :=
      (hf_at_sum.congr fun x => by rw [norm_mul, hE_norm, mul_one]).of_norm
    rw [hF_eq_tsum, h1_eq, ← hPs.tsum_sub hfs]
    have hsub_s : Summable (fun x : G => ‖(P x.1 - f_at x.1) * E x 0 t‖) :=
      (hPf_sum.subtype (G : Set Γ)).congr fun x => by
        change ‖P x.1 - f_at x.1‖ = ‖(P x.1 - f_at x.1) * E x 0 t‖
        rw [norm_mul, hE_norm, mul_one]
    have hsub_eq : (fun x : G => P x.1 * E x 0 t - f_at x.1 * E x 0 t) =
        fun x => (P x.1 - f_at x.1) * E x 0 t := funext fun x => (sub_mul _ _ _).symm
    rw [hsub_eq]
    calc ‖∑' x : G, (P x.1 - f_at x.1) * E x 0 t‖
        ≤ ∑' x : G, ‖(P x.1 - f_at x.1) * E x 0 t‖ := norm_tsum_le_tsum_norm hsub_s
      _ = ∑' x : G, ‖P x.1 - f_at x.1‖ := tsum_congr fun x => by rw [norm_mul, hE_norm, mul_one]
      _ ≤ ∑' α : Γ, ‖P α - f_at α‖ := by
          have hsp := hPf_sum.tsum_subtype_add_tsum_subtype_compl (G : Set Γ)
          have hnn : 0 ≤ ∑' α : ((G : Set Γ)ᶜ : Set Γ), ‖P α.1 - f_at α.1‖ :=
            tsum_nonneg fun _ => norm_nonneg _
          change (∑' x : (G : Set Γ), ‖P x.1 - f_at x.1‖) ≤ ∑' α : Γ, ‖P α - f_at α‖
          linarith
      _ < 1 / 2 := hPf_lt
  have hG1 : ∀ t, ‖G₁ (Real.pi / D) t - 1‖ < 1 / 2 := by
    intro t
    have hE1 : ∀ k : ℤ, E (ιG k) (Real.pi / D) t = (-1 : ℂ) ^ k := by
      intro k
      change Complex.exp (Complex.I * ((ψ₁ (ιG k) : ℂ) * ((Real.pi / D : ℝ) : ℂ) +
        (ψ₂ (ιG k) : ℂ) * t)) = (-1 : ℂ) ^ k
      rw [(hψ_ιG k).1, (hψ_ιG k).2]
      have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have harg : Complex.I * (((k * (D : ℤ) : ℤ) : ℂ) * ((Real.pi / D : ℝ) : ℂ) +
          ((0 : ℤ) : ℂ) * (t : ℂ)) = (k : ℂ) * (Real.pi * Complex.I) := by
        push_cast; field_simp; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have h1_eq : (1 : ℂ) = ∑' x : G, g_at x.1 * E x (Real.pi / D) t := by
      rw [← hg_sum1]
      have hts : (∑' x : G, g_at x.1 * E x (Real.pi / D) t) =
          ∑' k : ℤ, g_at (ιG k).1 * E (ιG k) (Real.pi / D) t := by
        symm
        refine hιG_inj.tsum_eq (f := fun x : G => g_at x.1 * E x (Real.pi / D) t) fun x hx => ?_
        simp only [Function.mem_support, ne_eq] at hx
        by_contra hnot
        have hne : ∀ k : ℤ, x.1 ≠ ιΓ k := fun k hk => hnot ⟨k, Subtype.ext hk.symm⟩
        exact hx (by simp [g_at, atomLim_const_eq_zero_of_ne g hne])
      rw [hts]
      refine tsum_congr fun k => ?_
      rw [hE1 k]
      exact congrArg (· * (-1 : ℂ) ^ k) (atomLim_const_apply g k).symm
    have hG_eq_tsum : G₁ (Real.pi / D) t = ∑' x : G, Q x.1 * E x (Real.pi / D) t := by
      rw [tsum_eq_sum (s := S₀')]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Q, if_pos ((hmem_S₀' x).mp hx)]
      · intro x hx
        have hnot : x.1 ∉ S₀ := fun h => hx ((hmem_S₀' x).mpr h)
        simp only [Q, if_neg hnot, zero_mul]
    have hQs : Summable (fun x : G => Q x.1 * E x (Real.pi / D) t) :=
      summable_of_ne_finset_zero (s := S₀') fun x hx => by
        have hnot : x.1 ∉ S₀ := fun h => hx ((hmem_S₀' x).mpr h)
        simp only [Q, if_neg hnot, zero_mul]
    have hgs : Summable (fun x : G => g_at x.1 * E x (Real.pi / D) t) :=
      (hg_at_sum.congr fun x => by rw [norm_mul, hE_norm, mul_one]).of_norm
    rw [hG_eq_tsum, h1_eq, ← hQs.tsum_sub hgs]
    have hsub_s : Summable (fun x : G => ‖(Q x.1 - g_at x.1) * E x (Real.pi / D) t‖) :=
      (hQg_sum.subtype (G : Set Γ)).congr fun x => by
        change ‖Q x.1 - g_at x.1‖ = ‖(Q x.1 - g_at x.1) * E x (Real.pi / D) t‖
        rw [norm_mul, hE_norm, mul_one]
    have hsub_eq : (fun x : G => Q x.1 * E x (Real.pi / D) t - g_at x.1 * E x (Real.pi / D) t) =
        fun x => (Q x.1 - g_at x.1) * E x (Real.pi / D) t := funext fun x => (sub_mul _ _ _).symm
    rw [hsub_eq]
    calc ‖∑' x : G, (Q x.1 - g_at x.1) * E x (Real.pi / D) t‖
        ≤ ∑' x : G, ‖(Q x.1 - g_at x.1) * E x (Real.pi / D) t‖ := norm_tsum_le_tsum_norm hsub_s
      _ = ∑' x : G, ‖Q x.1 - g_at x.1‖ := tsum_congr fun x => by rw [norm_mul, hE_norm, mul_one]
      _ ≤ ∑' α : Γ, ‖Q α - g_at α‖ := by
          have hsp := hQg_sum.tsum_subtype_add_tsum_subtype_compl (G : Set Γ)
          have hnn : 0 ≤ ∑' α : ((G : Set Γ)ᶜ : Set Γ), ‖Q α.1 - g_at α.1‖ :=
            tsum_nonneg fun _ => norm_nonneg _
          change (∑' x : (G : Set Γ), ‖Q x.1 - g_at x.1‖) ≤ ∑' α : Γ, ‖Q α - g_at α‖
          linarith
      _ < 1 / 2 := hQg_lt
  exact trig_poly_winding_contradiction S₀' ψ₁ ψ₂ (fun x => U_at x.1) (fun x => V_at x.1)
    hD hδ F G₁ (fun _ _ => rfl) (fun _ _ => rfl) hprod hF0 hG1

end MO504613

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504613.main) := by
  intro hopen
  obtain ⟨f, g, hfg_conv, hf_sum1, hg_sum1⟩ := MO504613.exists_fg_disjoint
  let W : Set (lp (fun _ : ℤ => ℂ) 1 × lp (fun _ : ℤ => ℂ) 1) :=
    Metric.ball f (1 / 4) ×ˢ Metric.ball g (1 / 4)
  have hW_open : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0_mem : (0 : lp (fun _ : ℤ => ℂ) 1) ∈
      {h : lp (fun _ : ℤ => ℂ) 1 | ∃ p ∈ W, OMA.S_mo_504613.IsConvolution p.1 p.2 h} :=
    ⟨(f, g), ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩, hfg_conv⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp (hopen W hW_open) 0 h0_mem
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀_pos
  have hex : ∀ N : ℕ, ∃ p ∈ W,
      OMA.S_mo_504613.IsConvolution p.1 p.2 (lp.single 1 (N : ℤ) (δ : ℂ)) := by
    intro N
    apply hδ₀_sub
    rw [Metric.mem_ball, dist_zero_right, lp.norm_single (by norm_num : (0 : ENNReal) < 1),
      Complex.norm_real, Real.norm_of_nonneg hδ.le]
    dsimp only [δ]
    linarith
  let u : ℕ → lp (fun _ : ℤ => ℂ) 1 := fun N => (Classical.choose (hex N)).1
  let v : ℕ → lp (fun _ : ℤ => ℂ) 1 := fun N => (Classical.choose (hex N)).2
  have hu_close : ∀ N, ‖u N - f‖ < 1 / 4 := fun N => by
    have hmem := (Classical.choose_spec (hex N)).1.1
    simpa [Metric.mem_ball, dist_eq_norm] using hmem
  have hv_close : ∀ N, ‖v N - g‖ < 1 / 4 := fun N => by
    have hmem := (Classical.choose_spec (hex N)).1.2
    simpa [Metric.mem_ball, dist_eq_norm] using hmem
  have huv_conv : ∀ (N : ℕ) (n : ℤ),
      (lp.single (E := fun _ : ℤ => ℂ) 1 (N : ℤ) (δ : ℂ)) n = ∑' k : ℤ, u N k * v N (n - k) :=
    fun N => (Classical.choose_spec (hex N)).2
  exact MO504613.bridge_contradiction hf_sum1 hg_sum1 hδ hu_close hv_close huv_conv
