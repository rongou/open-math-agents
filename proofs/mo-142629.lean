import OMAStatements.S_mo_142629
import Mathlib

/-!
Proof outline. Write `w = s - 1` and `a = n + 1`.

* `leftTerm s n = s a^{-s} - 2 (-1)^n a^{-w} - (-1)^n a^{-s}` and
  `rightTerm s n = s a^{-s} + 2 (-1)^n a^{-w} - (-1)^n a^{-s}`; the first and last pieces are
  absolutely summable for `Re s > 1`.
* The alternating series `∑ (-1)^n a^{-w}` converges to `dirichletEta w` for `Re w > 0`:
  its pairs `(2k+1)^{-w} - (2k+2)^{-w}` are bounded by `|w| (2k+1)^{-Re w - 1}` (mean value
  bound), so the paired sum is holomorphic on the half plane; it equals `(1 - 2^{1-w}) ζ(w)`
  for `Re w > 1`; `dirichletEta` is entire (removable singularity at `1`, residue of `ζ`);
  the identity theorem gives equality on the half plane.
* So `leftSum - rightSum = -4 η(s-1)`, and the absolute series behave like `∑ a^{1 - Re s}`.
-/

namespace OMA.P142629

open Filter Topology Complex OMA.S_mo_142629

noncomputable def alt (w : ℂ) (n : ℕ) : ℂ := (-1 : ℂ) ^ n * ((n : ℂ) + 1) ^ (-w)

noncomputable def pair (w : ℂ) (k : ℕ) : ℂ := alt w (2 * k) + alt w (2 * k + 1)

noncomputable def F (w : ℂ) : ℂ := ∑' k, pair w k

def H : Set ℂ := {z | 0 < z.re}

lemma succ_ne (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

lemma succ_eq (n : ℕ) : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring

lemma norm_cpow_succ (n : ℕ) (w : ℂ) : ‖((n : ℂ) + 1) ^ w‖ = ((n : ℝ) + 1) ^ w.re := by
  rw [succ_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

lemma norm_alt (w : ℂ) (n : ℕ) : ‖alt w n‖ = ((n : ℝ) + 1) ^ (-w.re) := by
  simp [alt, norm_cpow_succ]

lemma summable_succ_rpow {p : ℝ} : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  have h := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h, Real.summable_nat_rpow]

lemma summable_alt {w : ℂ} (hw : 1 < w.re) : Summable (alt w) := by
  refine Summable.of_norm ?_
  simp_rw [norm_alt]
  exact summable_succ_rpow.2 (by linarith)

lemma cpow_ne {n : ℕ} (w : ℂ) : ((n : ℂ) + 1) ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (succ_ne n)]
  exact Complex.exp_ne_zero _

/-! ### The pair bound -/

lemma rpow_anti {x y : ℝ} (p : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) : y ^ p ≤ x ^ p :=
  Real.rpow_le_rpow_of_nonpos hx hxy hp

lemma pair_eq (w : ℂ) (k : ℕ) :
    pair w k = (((2 * k + 1 : ℝ)) : ℂ) ^ (-w) - (((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-w) := by
  have he : (-1 : ℂ) ^ (2 * k) = 1 := by
    rw [pow_mul]; norm_num
  have ho : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  simp only [pair, alt, he, ho]
  push_cast
  ring

lemma pair_bound (w : ℂ) (hw : 0 ≤ w.re) (k : ℕ) :
    ‖pair w k‖ ≤ ‖w‖ * ((2 * k + 1 : ℝ)) ^ (-(w.re + 1)) := by
  rw [pair_eq, norm_sub_rev]
  set a : ℝ := 2 * k + 1 with ha_def
  have ha : 1 ≤ a := by rw [ha_def]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-w)
  let f' : ℝ → ℂ := fun t => -w * (t : ℂ) ^ (-w - 1)
  have hderiv : ∀ t ∈ Set.Icc a (a + 1), HasDerivWithinAt f (f' t) (Set.Icc a (a + 1)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := (Complex.hasStrictDerivAt_cpow_const (c := -w)
      (Complex.ofReal_mem_slitPlane.2 ht0)).hasDerivAt
    exact (h1.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a (a + 1), ‖f' t‖ ≤ ‖w‖ * a ^ (-(w.re + 1)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [f', norm_mul, norm_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-w - 1).re = -(w.re + 1) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left (rpow_anti _ (by linarith) ht.1 (by linarith))
      (norm_nonneg w)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1)
    ⟨by linarith, le_rfl⟩
  simpa [f] using this

/-! ### `F` is holomorphic on the right half plane -/

lemma alt_differentiable (n : ℕ) : Differentiable ℂ (fun w => alt w n) := by
  intro w
  unfold alt
  exact (differentiableAt_id.neg.const_cpow (Or.inl (succ_ne n))).const_mul _

lemma summable_bound (σ R : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => R * ((2 * k + 1 : ℝ)) ^ (-(σ + 1))) := by
  refine Summable.mul_left R ?_
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_succ_rpow.2 (show -(σ + 1) < -1 by linarith))
  apply rpow_anti _ (by positivity) _ (by linarith)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma F_differentiableOn : DifferentiableOn ℂ F H := by
  intro w0 hw0
  have hw0' : 0 < w0.re := hw0
  set U : Set ℂ := {z | w0.re / 2 < z.re} ∩ {z | ‖z‖ < ‖w0‖ + 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hmem : w0 ∈ U := ⟨by show w0.re / 2 < w0.re; linarith, by show ‖w0‖ < ‖w0‖ + 1; linarith⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' k, pair w k) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_bound (w0.re / 2) (‖w0‖ + 1)
      (by linarith)) (fun k => ?_) hUo (fun k z hz => ?_)
    · exact ((alt_differentiable _).add (alt_differentiable _)).differentiableOn
    · have hz1 : w0.re / 2 < z.re := hz.1
      have hz2 : ‖z‖ < ‖w0‖ + 1 := hz.2
      refine (pair_bound z (by linarith) k).trans ?_
      have h1 : (1 : ℝ) ≤ 2 * k + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      apply mul_le_mul hz2.le _ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  exact (hd.differentiableAt (hUo.mem_nhds hmem)).differentiableWithinAt

/-! ### `F = η` for `Re w > 1` -/

lemma two_mul_succ_cpow (w : ℂ) (k : ℕ) :
    (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-w) = (2 : ℂ) ^ (-w) * ((k : ℂ) + 1) ^ (-w) := by
  have := Complex.natCast_mul_natCast_cpow 2 (k + 1) (-w)
  push_cast at this ⊢
  rw [← this]
  ring_nf

lemma F_eq_of_one_lt {w : ℂ} (hw : 1 < w.re) : F w = dirichletEta w := by
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  set z : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-w) with hz
  have hzs : Summable z := by
    refine Summable.of_norm ?_
    simp_rw [hz, norm_cpow_succ, neg_re]
    exact summable_succ_rpow.2 (by linarith)
  have he : Summable (fun k => z (2 * k)) :=
    hzs.comp_injective (fun a b h => by simpa using h)
  have ho : Summable (fun k => z (2 * k + 1)) :=
    hzs.comp_injective (fun a b h => by simpa using h)
  have hzeta : riemannZeta w = ∑' n, z n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    congr 1; funext n
    show 1 / ((n : ℂ) + 1) ^ w = ((n : ℂ) + 1) ^ (-w)
    rw [Complex.cpow_neg, one_div]
  have hodd : ∑' k, z (2 * k + 1) = (2 : ℂ) ^ (-w) * riemannZeta w := by
    rw [hzeta, ← tsum_mul_left]
    congr 1; funext k
    simp only [hz]
    exact_mod_cast two_mul_succ_cpow w k
  have hpair : ∀ k, pair w k = z (2 * k) - z (2 * k + 1) := by
    intro k
    have he1 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have ho1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [pair, alt, he1, ho1, hz]
    ring
  have h2 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hsplit : ∑' n, z n = ∑' k, z (2 * k) + ∑' k, z (2 * k + 1) :=
    (HasSum.even_add_odd he.hasSum ho.hasSum).tsum_eq
  have hdiff : ∑' k, (z (2 * k) - z (2 * k + 1)) = ∑' k, z (2 * k) - ∑' k, z (2 * k + 1) :=
    (he.hasSum.sub ho.hasSum).tsum_eq
  have hev : ∑' k, z (2 * k) = riemannZeta w - ∑' k, z (2 * k + 1) := by
    rw [hzeta, hsplit]; ring
  unfold F
  simp_rw [hpair]
  rw [hdiff, dirichletEta, if_neg hw1, h2, hev, hodd]
  ring

/-! ### `η` is entire -/

lemma eta_eq_of_ne {w : ℂ} (hw : w ≠ 1) :
    dirichletEta w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  rw [dirichletEta, if_neg hw]

lemma h_hasDeriv : HasDerivAt (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) (Real.log 2 : ℂ) 1 := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub 1
  have h := (h1.const_cpow (c := (2 : ℂ)) (Or.inl two_ne_zero)).const_sub 1
  have hlog : (Real.log 2 : ℂ) = Complex.log 2 := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  exact h.congr_deriv (by rw [hlog]; simp)

lemma eta_continuousAt_one : ContinuousAt dirichletEta 1 := by
  rw [← continuousWithinAt_compl_self]
  have hval : dirichletEta 1 = (Real.log 2 : ℂ) := by simp [dirichletEta]
  rw [ContinuousWithinAt, hval]
  have hs := (hasDerivAt_iff_tendsto_slope.1 h_hasDeriv)
  have hres := riemannZeta_residue_one
  have hprod := hs.mul hres
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw1 : w ≠ 1 := hw
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  rw [eta_eq_of_ne hw1, slope_def_field]
  simp only [sub_self, Complex.cpow_zero, sub_zero]
  field_simp

lemma eta_differentiable : DifferentiableOn ℂ dirichletEta Set.univ := by
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1)
    Filter.univ_mem).1 ⟨fun w hw => ?_, eta_continuousAt_one⟩
  have hw1 : w ≠ 1 := hw.2
  have hg : DifferentiableAt ℂ (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) w :=
    ((differentiableAt_const _).sub ((differentiableAt_const _).sub
      differentiableAt_id |>.const_cpow (Or.inl two_ne_zero))).mul
      (differentiableAt_riemannZeta hw1)
  refine (hg.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [eventually_ne_nhds hw1] with z hz
  exact eta_eq_of_ne hz

/-! ### Identity theorem -/

lemma H_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re

lemma H_preconnected : IsPreconnected H := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  simp only [H, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at *
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left x.re y.re) ha,
    mul_le_mul_of_nonneg_left (min_le_right x.re y.re) hb, lt_min hx hy]

lemma F_eq_eta {w : ℂ} (hw : 0 < w.re) : F w = dirichletEta w := by
  have hF := F_differentiableOn.analyticOnNhd H_open
  have hE := (eta_differentiable.mono (Set.subset_univ H)).analyticOnNhd H_open
  have h2 : (2 : ℂ) ∈ H := by show (0 : ℝ) < (2 : ℂ).re; simp
  refine hF.eqOn_of_preconnected_of_eventuallyEq hE H_preconnected h2 ?_ hw
  have hO : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hO.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
  exact F_eq_of_one_lt hz

/-! ### Partial sums of the alternating series -/

lemma sum_range_two_mul (w : ℂ) (K : ℕ) :
    ∑ n ∈ Finset.range (2 * K), alt w n = ∑ k ∈ Finset.range K, pair w k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, pair, add_assoc]

lemma tendsto_of_even_odd {f : ℕ → ℂ} {L : ℂ} (he : Tendsto (fun K => f (2 * K)) atTop (𝓝 L))
    (ho : Tendsto (fun K => f (2 * K + 1)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at he ho ⊢
  intro ε hε
  obtain ⟨N1, h1⟩ := he ε hε
  obtain ⟨N2, h2⟩ := ho ε hε
  refine ⟨2 * (N1 + N2) + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact h1 k (by omega)
  · exact h2 k (by omega)

lemma tendsto_alt {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, alt w n) atTop (𝓝 (dirichletEta w)) := by
  rw [← F_eq_eta hw]
  have hsum : Summable (pair w) := by
    refine Summable.of_norm_bounded (summable_bound w.re ‖w‖ hw) (fun k => pair_bound w hw.le k)
  have heven : Tendsto (fun K => ∑ n ∈ Finset.range (2 * K), alt w n) atTop (𝓝 (F w)) := by
    simp_rw [sum_range_two_mul]
    exact hsum.hasSum.tendsto_sum_nat
  have h0 : Tendsto (fun n => alt w n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_alt]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_rpow_neg_atTop hw).comp h1
  have h2K : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hodd : Tendsto (fun K => ∑ n ∈ Finset.range (2 * K + 1), alt w n) atTop (𝓝 (F w)) := by
    simp_rw [Finset.sum_range_succ]
    simpa using heven.add (h0.comp h2K)
  exact tendsto_of_even_odd heven hodd

/-! ### The absolute series -/

lemma summable_norm_iff (s : ℂ) (c : ℕ → ℂ) (K : ℝ) (hup : ∀ n : ℕ, ‖c n‖ ≤ K * ((n : ℝ) + 1))
    (hlow : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ ‖c n‖) :
    Summable (fun n => ‖c n / ((n : ℂ) + 1) ^ s‖) ↔ 2 < s.re := by
  have hnorm : ∀ n : ℕ, ‖c n / ((n : ℂ) + 1) ^ s‖ = ‖c n‖ * ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    rw [norm_div, norm_cpow_succ, Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hpow : ∀ n : ℕ, ((n : ℝ) + 1) ^ (1 - s.re) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  simp_rw [hnorm]
  constructor
  · intro h
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - s.re)) := by
      refine Summable.of_norm_bounded_eventually_nat h ?_
      filter_upwards [hlow] with n hn
      rw [Real.norm_of_nonneg (by positivity), hpow]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    have := summable_succ_rpow.1 h2
    linarith
  · intro h
    have h2 : Summable (fun n : ℕ => K * ((n : ℝ) + 1) ^ (1 - s.re)) :=
      (summable_succ_rpow.2 (by linarith)).mul_left K
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hup n) (by positivity)

lemma norm_odd_part (n : ℕ) (k : ℕ) (b : ℝ) (hb : 0 ≤ (n : ℝ) * 2 + b) :
    ‖(-1 : ℂ) ^ k * (((n : ℝ) * 2 + b : ℝ) : ℂ)‖ = (n : ℝ) * 2 + b := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_of_nonneg hb]

lemma bounds (s : ℂ) (k : ℕ → ℕ) (b : ℝ) (hb0 : 1 ≤ b) (hb3 : b ≤ 3)
    (c : ℕ → ℂ) (hc : ∀ n, c n = s + (-1 : ℂ) ^ (k n) * (((n : ℝ) * 2 + b : ℝ) : ℂ)) :
    (∀ n : ℕ, ‖c n‖ ≤ (‖s‖ + 3) * ((n : ℝ) + 1)) ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ ‖c n‖ := by
  constructor
  · intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_odd_part n _ b (by linarith)]
    nlinarith [norm_nonneg s]
  · refine Filter.eventually_atTop.2 ⟨⌈‖s‖⌉₊, fun n hn => ?_⟩
    have hs : ‖s‖ ≤ n := Nat.ceil_le.1 hn
    rw [hc]
    have h := norm_sub_le (s + (-1 : ℂ) ^ (k n) * (((n : ℝ) * 2 + b : ℝ) : ℂ)) s
    rw [add_sub_cancel_left, norm_odd_part n _ b (by positivity)] at h
    linarith

/-! ### Rewriting the two series -/

lemma leftTerm_eq (s : ℂ) (n : ℕ) :
    leftTerm s n = s * ((n : ℂ) + 1) ^ (-s) - 2 * alt (s - 1) n - alt s n := by
  have ha := succ_ne n
  have hw := cpow_ne (n := n) (s - 1)
  have hsplit : ((n : ℂ) + 1) ^ s = ((n : ℂ) + 1) ^ (s - 1) * ((n : ℂ) + 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ ha, Complex.cpow_one]
  simp only [leftTerm, alt, Complex.cpow_neg, hsplit]
  field_simp
  ring

lemma rightTerm_eq (s : ℂ) (n : ℕ) :
    rightTerm s n = s * ((n : ℂ) + 1) ^ (-s) + 2 * alt (s - 1) n - alt s n := by
  have ha := succ_ne n
  have hw := cpow_ne (n := n) (s - 1)
  have hsplit : ((n : ℂ) + 1) ^ s = ((n : ℂ) + 1) ^ (s - 1) * ((n : ℂ) + 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ ha, Complex.cpow_one]
  simp only [rightTerm, alt, Complex.cpow_neg, hsplit]
  field_simp
  ring

end OMA.P142629

open OMA.P142629 OMA.S_mo_142629 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_142629.main := by
  intro s hs
  have hw : 0 < (s - 1).re := by simp; linarith
  have hw0 : s - 1 ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hw0' : 1 - s ≠ 0 := by intro h; apply hw0; linear_combination -h
  have hP : Summable (fun n : ℕ => s * ((n : ℂ) + 1) ^ (-s)) := by
    refine Summable.mul_left s (Summable.of_norm ?_)
    simp_rw [norm_cpow_succ, Complex.neg_re]
    exact summable_succ_rpow.2 (by linarith)
  have hQ := summable_alt hs
  have hE := tendsto_alt hw
  have hE2 : Tendsto (fun N => ∑ n ∈ Finset.range N, 2 * alt (s - 1) n) atTop
      (𝓝 (2 * dirichletEta (s - 1))) := by
    simpa only [Finset.mul_sum] using hE.const_mul 2
  have hPt := hP.hasSum.tendsto_sum_nat
  have hQt := hQ.hasSum.tendsto_sum_nat
  refine ⟨(∑' n : ℕ, s * ((n : ℂ) + 1) ^ (-s)) - 2 * dirichletEta (s - 1) - ∑' n, alt s n,
    (∑' n : ℕ, s * ((n : ℂ) + 1) ^ (-s)) + 2 * dirichletEta (s - 1) - ∑' n, alt s n,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [leftTerm_eq, Finset.sum_sub_distrib]
    exact (hPt.sub hE2).sub hQt
  · simp_rw [rightTerm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact (hPt.add hE2).sub hQt
  · field_simp
    ring
  · obtain ⟨h1, h2⟩ := bounds s (fun n => n + 1) 3 (by norm_num) le_rfl
      (fun n => s + (-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1)))
      (fun n => by push_cast; ring)
    unfold leftTerm
    exact summable_norm_iff s _ _ h1 h2
  · obtain ⟨h1, h2⟩ := bounds s (fun n => n) 1 le_rfl (by norm_num)
      (fun n => s + (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)))
      (fun n => by push_cast; ring)
    unfold rightTerm
    exact summable_norm_iff s _ _ h1 h2
