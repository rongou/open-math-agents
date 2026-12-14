import OMAStatements.S_mo_482032
import Mathlib

namespace OMA.P482032

open Polynomial Filter Topology Set

/-- The complex exponent -1/x^2 + i c/x. -/
noncomputable def ex (c x : ℝ) : ℂ := ((-(x⁻¹) ^ 2 : ℝ) : ℂ) + ((c * x⁻¹ : ℝ) : ℂ) * Complex.I

noncomputable def Ψ (c x : ℝ) : ℂ := if x = 0 then 0 else Complex.exp (ex c x)

noncomputable def K (c : ℝ) (P : ℂ[X]) (x : ℝ) : ℂ := P.eval ((x⁻¹ : ℝ) : ℂ) * Ψ c x

lemma norm_Ψ (c x : ℝ) : ‖Ψ c x‖ = expNegInvGlue (x ^ 2) := by
  unfold Ψ
  by_cases hx : x = 0
  · simp [hx]
  · have : ¬ x ^ 2 ≤ 0 := by
      have : 0 < x ^ 2 := by positivity
      linarith
    simp only [hx, if_false, Complex.norm_exp, expNegInvGlue, this]
    have hre : (ex c x).re = -(x⁻¹) ^ 2 := by
      simp only [ex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    rw [hre, inv_pow]

lemma poly_bound (P : ℂ[X]) : ∃ S : ℝ, ∀ y : ℝ,
    ‖P.eval (y : ℂ)‖ ≤ S * (1 + y ^ 2) ^ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, fun y => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : |y| ≤ 1 + y ^ 2 := by
    nlinarith [abs_nonneg y, sq_abs y]
  calc |y| ^ i ≤ (1 + y ^ 2) ^ i := by gcongr
    _ ≤ (1 + y ^ 2) ^ P.natDegree := pow_le_pow_right₀ (by nlinarith) hi'

lemma tendsto_K (c : ℝ) (P : ℂ[X]) : Tendsto (K c P) (𝓝 0) (𝓝 0) := by
  obtain ⟨S, hS⟩ := poly_bound P
  set R : ℝ[X] := Polynomial.C S * (1 + Polynomial.X) ^ P.natDegree
  have hR : Tendsto (fun x : ℝ => R.eval (x ^ 2)⁻¹ * expNegInvGlue (x ^ 2)) (𝓝 0) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
      have := (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).tendsto 0
      simpa using this
    exact (expNegInvGlue.tendsto_polynomial_inv_mul_zero R).comp h2
  refine squeeze_zero_norm (fun x => ?_) hR
  unfold K
  rw [norm_mul, norm_Ψ]
  gcongr
  · exact expNegInvGlue.nonneg _
  · calc _ ≤ S * (1 + (x⁻¹) ^ 2) ^ P.natDegree := hS _
      _ = R.eval (x ^ 2)⁻¹ := by simp [R]

/-- The polynomial giving the derivative of K c P. -/
noncomputable def D (c : ℝ) (P : ℂ[X]) : ℂ[X] :=
  X ^ 2 * (2 * X * P - derivative P - Polynomial.C ((c : ℂ) * Complex.I) * P)

lemma hasDerivAt_K (c : ℝ) (P : ℂ[X]) (x : ℝ) : HasDerivAt (K c P) (K c (D c P) x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hK0 : K c (D c P) 0 = 0 := by simp [K, Ψ]
    rw [hK0, hasDerivAt_iff_tendsto_slope]
    have hK0' : K c P 0 = 0 := by simp [K, Ψ]
    refine ((tendsto_K c (P * X)).mono_left inf_le_left).congr fun y => ?_
    rw [slope_def_module, hK0', sub_zero, sub_zero]
    simp only [K, eval_mul, eval_X, Complex.real_smul]
    push_cast
    ring
  · have hy : HasDerivAt (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) ((-(x ^ 2)⁻¹ : ℝ) : ℂ) x :=
      (hasDerivAt_inv hx).ofReal_comp
    have hP := (P.hasDerivAt (((x⁻¹ : ℝ) : ℂ))).comp x hy
    have h1 := ((hasDerivAt_inv hx).pow 2).neg
    have h2 : HasDerivAt (fun x : ℝ => c * x⁻¹) (c * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx).const_mul c
    have hex := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
    have hex' : HasDerivAt (ex c) _ x := hex
    have hE := hex'.cexp
    have hprod := hP.mul hE
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [K, Ψ, hx, if_false, D, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
        Function.comp, eval_ofNat]
      push_cast
      ring
    · filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp only [K, Ψ, hy, if_false, Function.comp, Pi.mul_apply]


lemma contDiff_K (c : ℝ) (P : ℂ[X]) {n : ℕ∞} : ContDiff ℝ n (K c P) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing P with
  | zero =>
    exact contDiff_zero.2 (Differentiable.continuous fun x => (hasDerivAt_K c P x).differentiableAt)
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_K c P x).differentiableAt, by simp, ?_⟩
    have : deriv (K c P) = K c (D c P) := funext fun x => (hasDerivAt_K c P x).deriv
    rw [this]
    exact ihm _

/-- The counterexample f(x) = e^(-1/x^2) sin^2(pi/x) + e^(-4/x^2), written in smooth form. -/
noncomputable def F (x : ℝ) : ℝ :=
  (1 / 2) * expNegInvGlue (x ^ 2) - (1 / 2) * (K (2 * Real.pi) 1 x).re +
    expNegInvGlue (x ^ 2 / 4)

lemma F_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
  unfold F
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => expNegInvGlue (x ^ 2)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => expNegInvGlue (x ^ 2 / 4)) :=
    expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).div_const 4)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (K (2 * Real.pi) 1 x).re) :=
    Complex.reCLM.contDiff.comp (contDiff_K _ _)
  exact ((h1.const_smul (1 / 2 : ℝ)).sub (h3.const_smul (1 / 2 : ℝ))).add h2

lemma F_zero : F 0 = 0 := by simp [F, K, Ψ]

lemma F_eq (x : ℝ) (hx : x ≠ 0) :
    F x = Real.exp (-(x⁻¹) ^ 2) * Real.sin (Real.pi * x⁻¹) ^ 2 + Real.exp (-(4 * (x⁻¹) ^ 2)) := by
  have hx2 : ¬ x ^ 2 ≤ 0 := by
    have : 0 < x ^ 2 := by positivity
    linarith
  have hx3 : ¬ x ^ 2 / 4 ≤ 0 := by
    have : 0 < x ^ 2 / 4 := by positivity
    linarith
  have hre : (K (2 * Real.pi) 1 x).re = Real.exp (-(x⁻¹) ^ 2) * Real.cos (2 * Real.pi * x⁻¹) := by
    simp only [K, Ψ, hx, if_false, eval_one, one_mul, Complex.exp_re, ex, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    ring_nf
  unfold F
  rw [hre]
  simp only [expNegInvGlue, hx2, hx3, if_false]
  have e1 : (x ^ 2)⁻¹ = (x⁻¹) ^ 2 := by rw [inv_pow]
  have e2 : (x ^ 2 / 4)⁻¹ = 4 * (x⁻¹) ^ 2 := by field_simp
  rw [e1, e2]
  have hc : Real.cos (2 * Real.pi * x⁻¹) = 1 - 2 * Real.sin (Real.pi * x⁻¹) ^ 2 := by
    rw [show 2 * Real.pi * x⁻¹ = 2 * (Real.pi * x⁻¹) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (Real.pi * x⁻¹)
    linarith
  rw [hc]
  ring

lemma F_pos (x : ℝ) (hx : x ≠ 0) : 0 < F x := by
  rw [F_eq x hx]
  have := Real.exp_pos (-(4 * (x⁻¹) ^ 2))
  have : 0 ≤ Real.exp (-(x⁻¹) ^ 2) * Real.sin (Real.pi * x⁻¹) ^ 2 := by positivity
  linarith

lemma F_even (x : ℝ) : F (-x) = F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [F_eq x hx, F_eq (-x) (neg_ne_zero.mpr hx), inv_neg, neg_sq, mul_neg, Real.sin_neg,
      neg_sq]

private theorem secondProduct {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun t => f t * g t) x =
      f x * iteratedDeriv 2 g x + 2 * deriv f x * deriv g x +
      iteratedDeriv 2 f x * g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one]

set_option maxHeartbeats 1000000 in
private theorem secondGap {h g w s : ℝ → ℝ} {a : ℝ}
    (hh : ContDiffAt ℝ 2 h a) (hg : ContDiffAt ℝ 2 g a)
    (hw : ContDiffAt ℝ 2 w a) (hs : ContDiffAt ℝ 2 s a)
    (hs0 : s a = 0) (hg0 : 0 < g a)
    (heq : (fun x => h x * h x) =ᶠ[𝓝 a] fun x => w x * (s x * s x) + g x * g x) :
    |h a| = g a ∧
      w a * (deriv s a)^2 = h a * iteratedDeriv 2 h a - g a * iteratedDeriv 2 g a := by
  have hsq := heq.eq_of_nhds
  change h a * h a = w a * (s a * s a) + g a * g a at hsq
  rw [hs0, zero_mul, mul_zero, zero_add] at hsq
  have hsign : h a = g a ∨ h a = -g a := by
    have hd : (h a - g a) * (h a + g a) = 0 := by nlinarith
    rcases mul_eq_zero.mp hd with hd | hd
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hh' := (hh.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hg' := (hg.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hw' := (hw.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hs' := (hs.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hfirst := heq.deriv_eq
  change deriv (h * h) a = deriv (w * (s * s) + g * g) a at hfirst
  rw [(hh'.mul hh').deriv, ((hw'.mul (hs'.mul hs')).add (hg'.mul hg')).deriv] at hfirst
  simp only [Pi.mul_apply, hs0, mul_zero, zero_mul, add_zero, zero_add] at hfirst
  have hmul : h a * deriv h a = g a * deriv g a := by nlinarith only [hfirst]
  have hprime : (deriv h a)^2 = (deriv g a)^2 := by
    rcases hsign with hp | hp
    · rw [hp] at hmul
      rw [mul_left_cancel₀ hg0.ne' hmul]
    · rw [hp] at hmul
      have hneg : g a * (-deriv h a) = g a * deriv g a := by
        simpa only [neg_mul, mul_neg] using hmul
      rw [← mul_left_cancel₀ hg0.ne' hneg, neg_sq]
  have hsprod : deriv (fun x => s x * s x) a = 0 := by
    change deriv (s * s) a = 0
    rw [(hs'.mul hs').deriv, hs0]
    ring
  have hsecond := heq.iteratedDeriv_eq 2
  rw [secondProduct hh hh, iteratedDeriv_fun_add (hw.mul (hs.mul hs)) (hg.mul hg),
    secondProduct hw (hs.mul hs), secondProduct hs hs, secondProduct hg hg,
    hsprod, hs0] at hsecond
  refine ⟨?_, by nlinarith only [hprime, hsecond]⟩
  rcases hsign with hs | hs
  · rw [hs, abs_of_pos hg0]
  · rw [hs, abs_neg, abs_of_pos hg0]

set_option maxHeartbeats 1000000 in
theorem disproof_aux : ¬ (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → f 0 = 0 →
    (∀ x, x ≠ 0 → 0 < f x) → (∀ x, f (-x) = f x) →
      ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x, h x ^ 2 = f x) := by
  intro hmain
  obtain ⟨h, hh, hsq⟩ := hmain F F_smooth F_zero F_pos F_even
  let g : ℝ → ℝ := fun x => expNegInvGlue (x ^ 2 / 2)
  let w : ℝ → ℝ := fun x => Real.exp (-(x⁻¹) ^ 2)
  let s : ℝ → ℝ := fun x => Real.sin (Real.pi * x⁻¹)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).div_const 2)
  have hg_eq (x : ℝ) (hx : x ≠ 0) : g x = Real.exp (-(2 * (x⁻¹)^2)) := by
    have hx' : 0 < x ^ 2 / 2 := by positivity
    unfold g
    simp only [expNegInvGlue, not_le.mpr hx', if_false]
    congr 1
    field_simp
  have hc (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Continuous (iteratedDeriv 2 u) := by
    simpa [iteratedDeriv_succ] using (hu.iterate_deriv 2).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc h hh).continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc g hg).continuousOn (s := Icc (0 : ℝ) 1))
  let k : ℕ := ⌈M + N⌉₊ + 2
  have hk1 : (1 : ℝ) ≤ k := by
    exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hkbig : M + N < k := by
    have := Nat.le_ceil (M + N)
    change M + N < ((⌈M + N⌉₊ + 2 : ℕ) : ℝ)
    push_cast
    linarith
  let a : ℝ := (k : ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr hkpos
  have hmem : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, inv_le_one_of_one_le₀ hk1⟩
  have hinv : a⁻¹ = (k : ℝ) := inv_inv _
  have hs0 : s a = 0 := by simpa [s, hinv, mul_comm] using Real.sin_nat_mul_pi k
  have ha_inv : ContDiffAt ℝ 2 (fun x : ℝ => x⁻¹) a := contDiffAt_id.inv ha.ne'
  have hw : ContDiffAt ℝ 2 w a := (ha_inv.pow 2).neg.exp
  have hs : ContDiffAt ℝ 2 s a :=
    ((contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => Real.pi) a).mul ha_inv).sin
  have hga : 0 < g a := by rw [hg_eq a ha.ne']; exact Real.exp_pos _
  have hgw : g a ≤ w a := by rw [hg_eq a ha.ne']; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a⁻¹])
  have heq : (fun x => h x * h x) =ᶠ[𝓝 a] fun x => w x * (s x * s x) + g x * g x := by
    filter_upwards [isOpen_ne.mem_nhds ha.ne'] with x hx
    rw [← sq, hsq, F_eq x hx, hg_eq x hx, ← Real.exp_add]
    congr 1 <;> simp [w, s, pow_two] <;> ring
  have htwo : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  obtain ⟨habs, hgap⟩ := secondGap ((hh.of_le htwo).contDiffAt)
    ((hg.of_le htwo).contDiffAt) hw hs hs0 hga heq
  have hb : (deriv s a)^2 ≤ M + N := by
    have hapos : 0 ≤ (deriv s a)^2 := sq_nonneg _
    have hm := hM a hmem
    have hn := hN a hmem
    rw [Real.norm_eq_abs] at hm hn
    apply le_of_mul_le_mul_left _ hga
    calc
      g a * (deriv s a)^2 ≤ w a * (deriv s a)^2 := mul_le_mul_of_nonneg_right hgw hapos
      _ = h a * iteratedDeriv 2 h a - g a * iteratedDeriv 2 g a := hgap
      _ ≤ |h a * iteratedDeriv 2 h a - g a * iteratedDeriv 2 g a| := le_abs_self _
      _ ≤ |h a * iteratedDeriv 2 h a| + |g a * iteratedDeriv 2 g a| := abs_sub _ _
      _ ≤ g a * (M + N) := by
        rw [abs_mul, abs_mul, habs, abs_of_pos hga, mul_add]
        gcongr
  have hd : deriv s a = Real.cos (Real.pi * a⁻¹) * (Real.pi * (-(a^2)⁻¹)) := by
    exact ((Real.hasDerivAt_sin _).comp a ((hasDerivAt_inv ha.ne').const_mul Real.pi)).deriv
  have hc2 : Real.cos (Real.pi * a⁻¹)^2 = 1 := by
    have hsin : Real.sin (Real.pi * a⁻¹) = 0 := hs0
    simpa [hsin] using Real.sin_sq_add_cos_sq (Real.pi * a⁻¹)
  have hinv2 : (a^2)⁻¹ = (k : ℝ)^2 := calc
    (a^2)⁻¹ = a⁻¹ ^ 2 := (inv_pow a 2).symm
    _ = _ := congrArg (fun x : ℝ => x^2) hinv
  have hds : (deriv s a)^2 = Real.pi^2 * (k : ℝ)^4 := by
    rw [hd, mul_pow, hc2, one_mul, mul_pow, neg_sq, hinv2]
    ring
  have hpi2 : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hlower : (k : ℝ) ≤ (deriv s a)^2 := by
    rw [hds]
    calc
      (k : ℝ) ≤ (k : ℝ)^4 := le_self_pow₀ hk1 (by decide)
      _ ≤ Real.pi^2 * (k : ℝ)^4 := le_mul_of_one_le_left (by positivity) hpi2
  exact (not_lt_of_ge (hlower.trans hb)) hkbig

end OMA.P482032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482032.main) :=
  OMA.P482032.disproof_aux
