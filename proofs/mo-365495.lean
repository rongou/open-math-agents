import OMAStatements.S_mo_365495
import Mathlib
open OMA.S_mo_365495
open Filter Set Complex MeasureTheory Asymptotics DirichletCharacter
open scoped Topology

namespace OMA.Mo365495

noncomputable def err {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  psi χ x - principalIndicator χ * (x : ℂ)

noncomputable def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

lemma indic_norm {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖principalIndicator χ‖ ≤ 1 := by
  classical
  by_cases h : χ = 1 <;> simp [principalIndicator, h]

lemma nonnegative_exponent {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℝ} (h : ∀ᶠ x : ℝ in atTop, ‖err χ x‖ < x ^ a) : 0 ≤ a := by
  by_contra! ha
  have ht : Tendsto (fun x : ℝ => x ^ a) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha))
  have hsmall : ∀ᶠ x : ℝ in atTop, ‖err χ x‖ < 1 / 2 := by
    filter_upwards [h, ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with x hx hx' using hx.trans hx'
  obtain ⟨B, hB⟩ := eventually_atTop.1 hsmall
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (max (B + 1) (Real.exp 2))
  obtain ⟨p, hpN, hp, hpq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (a := (1 : ZMod q)) isUnit_one N
  have hpR : (N : ℝ) < p := by exact_mod_cast hpN
  have hB' : B + 1 < (p : ℝ) := (le_max_left _ _).trans_lt (hN.trans hpR)
  have hl : 2 < Real.log (p : ℝ) :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).2 ((le_max_right _ _).trans_lt (hN.trans hpR))
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hp.one_lt.le)
  have hdiff : err χ (p : ℝ) - err χ ((p - 1 : ℕ) : ℝ) =
      (Real.log (p : ℝ) : ℂ) - principalIndicator χ := by
    have hi : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    unfold err psi
    simp only [Nat.floor_natCast]
    rw [hi, Finset.sum_insert (by simp [Finset.mem_Icc]; omega), hpq, map_one, mul_one,
      ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.ofReal_natCast,
      Complex.ofReal_natCast, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    ring
  have hnorm := norm_sub_le (err χ (p : ℝ)) (err χ ((p - 1 : ℕ) : ℝ))
  rw [hdiff] at hnorm
  have hlog := norm_sub_le ((Real.log (p : ℝ) : ℂ) - principalIndicator χ)
    (-principalIndicator χ)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (p : ℝ))] at hlog
  have h₁ := hB (p : ℝ) (by linarith)
  have h₂ := hB ((p - 1 : ℕ) : ℝ) (by rw [hcast]; linarith)
  linarith [indic_norm χ]

noncomputable def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * mellin ((Ioi (1 : ℝ)).indicator (err χ)) (-s)

lemma locIntegrable_psi {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn (psi χ) (Ici (0 : ℝ)) := by
  unfold psi
  simpa only [coeff, one_mul] using
    (locallyIntegrableOn_mul_sum_Icc (m := 1) (coeff χ) (a := 0) le_rfl
      (g := fun _ => (1 : ℂ)) ((continuous_const.locallyIntegrable (μ := volume)).locallyIntegrableOn _))

lemma transform_mellin {q : ℕ} (χ : DirichletCharacter ℂ q) {a : ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ‖err χ x‖ < x ^ a) {s : ℂ} (hs : a < s.re) :
    DifferentiableAt ℂ (transform χ) s ∧ MellinConvergent ((Ioi (1 : ℝ)).indicator (err χ)) (-s) := by
  let f := (Ioi (1 : ℝ)).indicator (err χ)
  have hl : LocallyIntegrableOn (err χ) (Ici (0 : ℝ)) := by
    refine (locIntegrable_psi χ).sub ?_
    exact (show Continuous (fun x : ℝ => principalIndicator χ * (x : ℂ)) by
      fun_prop).locallyIntegrable (μ := volume) |>.locallyIntegrableOn _
  have hf : LocallyIntegrableOn f (Ioi (0 : ℝ)) := by
    refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 ?_
    intro K hK hc
    exact (hl.integrableOn_compact_subset (fun x hx => mem_Ici.mpr (mem_Ioi.mp (hK hx)).le) hc).indicator measurableSet_Ioi
  have ht : f =O[atTop] (fun x : ℝ => x ^ (-(-a))) := by
    apply IsBigO.of_bound 1
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx'
    rw [show f x = err χ x from Set.indicator_of_mem (mem_Ioi.mpr hx') _, one_mul,
      neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)]
    exact hx.le
  have hb : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-((-s).re - 1))) := by
    apply IsBigO.of_bound 0
    have hh : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [hh] with x hx
    rw [show f x = 0 from Set.indicator_of_notMem (fun hh' => hx.not_gt (mem_Ioi.mp hh')) _]
    simp
  have hd := mellin_differentiableAt_of_isBigO_rpow hf ht (by simpa using hs) hb
    (sub_lt_self _ zero_lt_one)
  exact ⟨differentiableAt_id.mul (hd.comp s differentiableAt_id.neg),
    mellinConvergent_of_isBigO_rpow hf ht (by simpa using hs) hb (sub_lt_self _ zero_lt_one)⟩

lemma transform_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℝ}
    (ha : a ≤ 1) (h : ∀ᶠ x : ℝ in atTop, ‖err χ x‖ < x ^ a)
    {s : ℂ} (hs : 1 < s.re) :
    transform χ s = -deriv χ.LFunction s / χ.LFunction s - s * (principalIndicator χ * (1 / (s - 1))) := by
  let k : ℝ → ℂ := fun x => (x : ℂ) ^ (-(s + 1))
  have hk (x : ℝ) : (x : ℂ) ^ (-s - 1) = k x := by
    congr 1
    ring
  have heq : (fun x : ℝ => (x : ℂ) ^ (-s - 1) • (Ioi (1 : ℝ)).indicator (err χ) x) =
      (Ioi (1 : ℝ)).indicator (fun x => err χ x * k x) := by
    funext x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hk, smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun x hx => zero_lt_one.trans (mem_Ioi.mp hx)
  have he : IntegrableOn (fun x => err χ x * k x) (Ioi (1 : ℝ)) := by
    have H := (transform_mellin χ h (ha.trans_lt hs)).2
    rw [MellinConvergent, heq] at H
    exact (H.mono_set hsub).congr_fun (fun x hx => Set.indicator_of_mem hx _) measurableSet_Ioi
  have htr : transform χ s = s * ∫ x in Ioi (1 : ℝ), err χ x * k x := by
    rw [transform, mellin, heq, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]
  have hpow : (-s).re < -1 := by simpa using hs
  have hm : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hpow zero_lt_one
  have hxk (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      (x : ℂ) * k x = (x : ℂ) ^ (-s) := by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hsub hx).ne'
    dsimp [k]
    nth_rw 1 [← Complex.cpow_one (x : ℂ)]
    rw [← Complex.cpow_add _ _ hx0]
    congr 1
    ring
  have hsum : (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, coeff χ j) =O[atTop]
      (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound 2
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hpow' := Real.rpow_le_rpow_of_exponent_le hnr ha
    have hpsi : (∑ j ∈ Finset.Icc 1 n, coeff χ j) = (err χ (n : ℝ)) +
        principalIndicator χ * (n : ℂ) := by
      simp [err, psi, coeff]
    rw [hpsi, Real.rpow_one, Real.norm_of_nonneg hn0]
    calc
      _ ≤ ‖err χ (n : ℝ)‖ + ‖principalIndicator χ * (n : ℂ)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + 1 * (n : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        exact add_le_add (hn.le.trans (by simpa using hpow')) (mul_le_mul_of_nonneg_right (indic_norm χ) hn0)
      _ = _ := by ring
  have hcoeff : coeff χ = (fun n : ℕ => χ (n : ZMod q)) * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    funext n
    exact mul_comm _ _
  have hLs := LSeries_eq_mul_integral (coeff χ) zero_le_one hs
    (by rw [hcoeff]; exact χ.LSeriesSummable_twist_vonMangoldt hs) hsum
  have hlog := χ.LSeries_twist_vonMangoldt_eq hs
  rw [← χ.LFunction_eq_LSeries hs, ← χ.deriv_LFunction_eq_deriv_LSeries hs] at hlog
  have hint : (∫ x in Ioi (1 : ℝ), psi χ x * k x) =
      (∫ x in Ioi (1 : ℝ), err χ x * k x) +
        principalIndicator χ * (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s)) := by
    calc
      _ = ∫ x in Ioi (1 : ℝ), err χ x * k x + principalIndicator χ * (x : ℂ) ^ (-s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [← hxk x hx, err]
        ring
      _ = _ := by rw [integral_add he (hm.const_mul _), integral_const_mul]
  have hi := integral_Ioi_cpow_of_lt hpow zero_lt_one
  rw [ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring] at hi
  simp only [div_neg, neg_div, neg_neg] at hi
  change LSeries (coeff χ) s = s * (∫ x in Ioi (1 : ℝ), psi χ x * k x) at hLs
  rw [hcoeff, hlog, hint, hi] at hLs
  rw [htr]
  linear_combination -hLs

noncomputable def regularL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction

lemma regularL_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularL χ) := by
  classical
  by_cases h : χ = 1
  · simpa [regularL, h] using differentiable_LFunctionTrivChar₁ q
  · simpa [regularL, h] using differentiable_LFunction h

lemma regularL_ne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularL χ 2 ≠ 0 := by
  classical
  have hn := LFunction_ne_zero_of_one_le_re χ (s := 2)
    (Or.inr (by norm_num)) (by norm_num)
  by_cases h : χ = 1
  · subst χ
    simpa [regularL, LFunctionTrivChar₁, Function.update_of_ne (show (2 : ℂ) ≠ 1 by norm_num)]
      using mul_ne_zero (show (2 : ℂ) - 1 ≠ 0 by norm_num) hn
  · simpa [regularL, h] using hn

lemma right_deriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℝ}
    (ha : a ≤ 1) (h : ∀ᶠ x : ℝ in atTop, ‖err χ x‖ < x ^ a)
    {s : ℂ} (hs : 1 < s.re) :
    deriv (regularL χ) s = (-(transform χ s + principalIndicator χ)) * regularL χ s := by
  classical
  have hs₁ : s ≠ 1 := by
    rintro rfl
    simp at hs
  have hn := LFunction_ne_zero_of_one_le_re χ (Or.inr hs₁) hs.le
  have H := transform_right χ ha h hs
  by_cases hh : χ = 1
  · subst χ
    simp only [regularL, principalIndicator, if_true, eq_self] at H ⊢
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q hs₁, H, LFunctionTrivChar₁,
      Function.update_of_ne hs₁]
    field_simp
    ring
  · simp only [regularL, principalIndicator, if_neg hh] at H ⊢
    rw [H]
    simp
    field_simp

lemma ode_nonvanish {a : ℝ} (ha : a ≤ 1) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : ∀ s : ℂ, a < s.re → DifferentiableAt ℂ g s)
    (h₂ : f 2 ≠ 0) (h : ∀ s : ℂ, 1 < s.re → deriv f s = g s * f s)
    (z : ℂ) (hz : a < z.re) : f z ≠ 0 := by
  let U := {s : ℂ | a < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hv : Convex ℝ (Ioi a) := convex_Ioi _
  have hcv : Convex ℝ U :=
    Convex.affine_preimage Complex.reCLM.toLinearMap.toAffineMap hv
  have hc : IsPreconnected U := hcv.isPreconnected
  have h2u : (2 : ℂ) ∈ U := by change a < (2 : ℂ).re; norm_num; linarith
  have hfa : AnalyticOnNhd ℂ f U := fun _ _ => hf.analyticAt _
  have hga : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from fun s hs => (hg s hs).differentiableWithinAt).analyticOnNhd ho
  have hid : EqOn (deriv f) (fun s => g s * f s) U := by
    refine (hfa.deriv).eqOn_of_preconnected_of_eventuallyEq (hga.mul hfa) hc h2u ?_
    have hop : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    exact Filter.eventually_of_mem (hop.mem_nhds (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})) (fun s hs => h s hs)
  intro hzero
  have he : deriv f =ᶠ[𝓝 z] (fun s => g s * f s) := Filter.eventually_of_mem (ho.mem_nhds hz) hid
  have hd := analyticOrderAt_congr he
  change _ = analyticOrderAt (g * f) z at hd
  rw [analyticOrderAt_mul (hga z hz) (hfa z hz)] at hd
  have hfini : analyticOrderAt f z ≠ ⊤ :=
    hfa.analyticOrderAt_ne_top_of_isPreconnected hc h2u hz
      (by rw [(hfa 2 h2u).analyticOrderAt_eq_zero.mpr h₂]; simp)
  have ho' := (hfa z hz).analyticOrderAt_deriv_add_one
  simp only [hzero, sub_zero] at ho'
  have hle : analyticOrderAt f z ≤ analyticOrderAt (deriv f) z := by
    rw [hd]
    exact le_add_left le_rfl
  have hle' : analyticOrderAt f z + 1 ≤ analyticOrderAt f z := by
    exact (add_le_add_left hle 1).trans_eq ho'
  lift analyticOrderAt f z to ℕ using hfini with n hn
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self n)) hle'

end OMA.Mo365495

open OMA.Mo365495

theorem OMA.solution : type_of% @OMA.S_mo_365495.main := by
  classical
  intro q hq χ ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  let a := theta χ - ε
  change ∃ᶠ x : ℝ in atTop, 1 * x ^ a ≤ ‖err χ x‖
  by_contra hb
  have h : ∀ᶠ x : ℝ in atTop, ‖err χ x‖ < x ^ a := by
    simpa only [Filter.Frequently, not_not, not_le, one_mul] using hb
  have ha := nonnegative_exponent χ h
  let Z := {r : ℝ | ∃ s : ℂ, s.re = r ∧ (χ ≠ 1 ∨ s ≠ 1) ∧ χ.LFunction s = 0}
  have hbound : ∀ x ∈ Z, x ≤ 1 := by
    rintro x ⟨s, rfl, hs, hz⟩
    by_contra! hgt
    exact LFunction_ne_zero_of_one_le_re χ hs hgt.le hz
  have hnonempty : Z.Nonempty := by
    by_contra he
    have hz : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have ht : theta χ = 0 := by change sSup Z = 0; simp [hz]
    dsimp [a] at ha
    linarith
  have ht₁ : theta χ ≤ 1 := csSup_le hnonempty hbound
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have haz : a < sSup Z := by change theta χ - ε < theta χ; linarith
  obtain ⟨r, hr, har⟩ := exists_lt_of_lt_csSup hnonempty haz
  obtain ⟨z, rfl, hgood, hz⟩ := hr
  have hn := ode_nonvanish ha₁ (regularL_diff χ)
    (g := fun s => -(transform χ s + principalIndicator χ))
    (fun s hs => ((transform_mellin χ h hs).1.add_const _).neg)
    (regularL_ne χ) (fun s hs => right_deriv χ ha₁ h hs) z har
  apply hn
  by_cases hh : χ = 1
  · have hz₁ := hgood.resolve_left (not_not_intro hh)
    subst χ
    simp [regularL, LFunctionTrivChar₁, Function.update_of_ne hz₁, hz]
  · simp [regularL, hh, hz]
