import OMAReductions.R_mo_401855_R1
import Mathlib

-- Credit: @longvvy

/-!
For every fixed distance d, the primes on either side of n contribute
two copies of the prime number theorem for θ. First take the average
with just one factor log n. A summable bound in d lets us sum the limits.
A partial summation estimate then supplies the second logarithm.

The proof through PNT.theta_lim is from @Air-crypto, PR #113830, shortened
to omit the application to harmonic numbers.
https://github.com/lefttosolve2/open-math-agents/blob/32467802614943b390034d7ecf8db1cdd73c3a0a/proofs/oeis-a114467.lean
-/

namespace PNT
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### boundary behaviour of `1 / (s ζ(s))` -/

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    have h1 : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
      have a : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
        have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := a.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
      rw [zero_mul] at this
      exact this
    rw [continuousAt_iff_punctured_nhds]
    have e : qz 1 = 0 := by simp [qz]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    have : s - 1 ≠ 0 := sub_ne_zero.2 hs'
    unfold qz
    rw [if_neg hs', mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · have h1 : ContinuousAt (fun s => (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    unfold qz; rw [if_neg hz]

noncomputable def Gz (p : ℝ × ℝ) : ℂ := qz (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

lemma Gz_cont : Continuous Gz := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (qz_cont _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

/-! ### the summatory function -/

noncomputable def mu (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)
lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

noncomputable def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, mu k

lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : |Mx x| ≤ x := by
  unfold Mx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Mx y - Mx x| ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx y - Mx x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℝ := Mx (Real.exp u) * Real.exp (-u)

lemma hh_abs (u : ℝ) : |hh u| ≤ 1 := by
  unfold hh
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right (Mx_abs (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : |hh t - hh u| ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh t - hh u = (Mx (Real.exp t) - Mx (Real.exp u)) * Real.exp (-t) - Mx (Real.exp u) * (Real.exp (-u) - Real.exp (-t)) := by
    unfold hh; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 u t h
  · have := hh_osc1 t u h
    rw [abs_sub_comm, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable hh := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, mu k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

/-! ### Laplace transform -/

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(ArithmeticFunction.moebius k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => ?_).trans ?_
    · rw [Complex.norm_intCast]; exact mu_abs k
    · rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' (fun n => (ArithmeticFunction.moebius n : ℂ)) zero_le_one hs1 hO
  rw [LS s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) = ((Mx (Real.exp v) : ℝ) : ℂ) := by
      unfold Mx mu; push_cast; rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (↑(Mx (Real.exp v)) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        ↑(Mx (Real.exp v)) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (↑(Mx (Real.exp v)) * Complex.exp (v * (-(s + 1)))) = ↑(Mx (Real.exp v)) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs]
  unfold qz
  rw [if_neg hne1, h1]
  field_simp

/-! ### smoothed vanishing -/

lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) := by
        refine Integrable.ofReal ?_
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        show ‖hh u * Real.exp (-(σ * u))‖ ≤ _
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs u)
        · rw [hh_neg u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u => 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u => 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n => by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n => ∫ u : ℝ, ((hh u * Real.exp (-(sg n * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact (Complex.measurable_ofReal.comp (hh_meas.mul (by fun_prop))).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs u) (Real.exp_pos _).le this
        · rw [hh_neg u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have : Tendsto (fun n => hh u * Real.exp (-(sg n * u))) atTop (𝓝 (hh u * Real.exp (-(0 * u)))) :=
          ((hsg0.mul_const u).neg.rexp).const_mul _
        rwa [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn Gz_cont.continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact (Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

/-! ### conclusion -/

theorem hh_lim : Tendsto hh atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd with hF
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
    rw [hKS]
    simpa using this
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v => by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    intro L hL
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hL, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hL.ne').const_mul _
    have h := smooth ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, (hh u : ℂ) * (L * K (L * (u - t))) = ∫ v : ℝ, (hh (t + v) : ℂ) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hL, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have e3 : ∫ x : ℝ, (hh (t + x / L) : ℂ) * (L * K (L * (x / L))) = L * ∫ x : ℝ, (hh (t + x / L) : ℂ) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hL.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hL).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right, Real.norm_eq_abs]
  simp only [Function.comp, abs_abs]
  have hhi : Integrable (fun v : ℝ => (hh (t + v / L) : ℂ) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact (Complex.measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
    · rw [Complex.norm_real]; exact hh_abs _
  have e : (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := hh_osc (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖(hh t : ℂ)‖ ≤ ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ + ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ := by
    have := norm_add_le ((hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  linarith

/-- `M(x) = o(x)` -/
theorem Mx_lim : Tendsto (fun x : ℝ => Mx x / x) atTop (𝓝 0) := by
  have h := hh_lim.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx]; rfl

/-! ### from M(x) = o(x) to the prime number theorem -/

lemma mertens (N : ℕ) : Mx N = ∑ k ∈ Icc 1 N, mu k := by unfold Mx; rw [Nat.floor_natCast]

noncomputable def dsum (N : ℕ) : ℕ := ∑ n ∈ Icc 1 N, n.divisors.card

lemma dsum_eq (N : ℕ) : dsum N = ∑ a ∈ Icc 1 N, N / a := by
  unfold dsum
  have h1 : ∀ n ∈ Icc 1 N, n.divisors.card = ∑ a ∈ Icc 1 N, if a ∣ n then 1 else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    rw [← card_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hn.2⟩, h⟩
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter, ← Nat.Ioc_filter_dvd_card_eq_div]; rfl

lemma cnt_le (N a : ℕ) (ha : 1 ≤ a) : ((Icc 1 N).filter (fun b => a * b ≤ N)).card = N / a := by
  have : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le ha, mul_comm b a]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (Nat.le_mul_of_pos_left b ha).trans h2⟩, h2⟩
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

lemma hyperbola (N : ℕ) : dsum N + (Nat.sqrt N) ^ 2 = 2 * ∑ a ∈ Icc 1 (Nat.sqrt N), N / a := by
  set s := Nat.sqrt N with hs
  have hsN : s ≤ N := Nat.sqrt_le_self N
  have hs2 : s * s ≤ N := Nat.sqrt_le N
  have hs3 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  set P := (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) with hP
  have cP : P.card = dsum N := by
    rw [hP, card_filter, sum_product, dsum_eq]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter, cnt_le N a (mem_Icc.1 ha).1]
  set A := P.filter (fun p => p.1 ≤ s) with hA
  set B := P.filter (fun p => p.2 ≤ s) with hB
  have cA : A.card = ∑ a ∈ Icc 1 s, N / a := by
    rw [hA, hP, filter_filter, card_filter, sum_product]
    rw [← sum_subset (Icc_subset_Icc_right hsN) (by
      intro a ha hna
      rw [mem_Icc] at ha hna
      refine sum_eq_zero fun b _ => ?_
      rw [if_neg]; rintro ⟨_, h⟩; omega)]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    rw [← cnt_le N a ha.1, card_filter]
    refine sum_congr rfl fun b _ => ?_
    simp [ha.2]
  have cB : B.card = A.card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      simp only [hA, hB, hP, mem_coe, mem_filter, mem_product, Prod.swap] at h ⊢
      rw [mul_comm b a]; tauto
    · rintro ⟨a, b⟩ h
      simp only [hA, hB, hP, mem_coe, mem_filter, mem_product, Prod.swap] at h ⊢
      rw [mul_comm b a]; tauto
  have hU : A ∪ B = P := by
    ext p
    simp only [hA, hB, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_contra hc
      push Not at hc
      have h1 := hc.1 h
      have h2 := hc.2 h
      have h3 := (mem_filter.1 h).2
      have : (s + 1) * (s + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h1 h2
      omega
  have hI : A ∩ B = Icc 1 s ×ˢ Icc 1 s := by
    ext p
    simp only [hA, hB, hP, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨_, h5⟩⟩; exact ⟨⟨h1.1, h4⟩, ⟨h2.1, h5⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have : p.1 * p.2 ≤ N := (Nat.mul_le_mul h2 h4).trans hs2
      exact ⟨⟨⟨⟨⟨h1, h2.trans hsN⟩, ⟨h3, h4.trans hsN⟩⟩, this⟩, h2⟩, ⟨⟨⟨h1, h2.trans hsN⟩, ⟨h3, h4.trans hsN⟩⟩, this⟩, h4⟩
  have := card_union_add_card_inter A B
  rw [hU, hI, cP, cB, cA, card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq] at this
  rw [this]; ring

noncomputable def Hs (s : ℕ) : ℝ := ∑ a ∈ Icc 1 s, 1 / (a:ℝ)

lemma Hs_harm (s : ℕ) : Hs s = harmonic s := by
  unfold Hs; rw [harmonic_eq_sum_Icc]; push_cast; simp

lemma Hs_low (s : ℕ) (hs : 1 ≤ s) : Real.log s + Real.eulerMascheroniConstant ≤ Hs s := by
  have := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
  unfold Real.eulerMascheroniSeq' at this
  rw [if_neg (by omega)] at this
  rw [Hs_harm]; linarith

lemma Hs_up (s : ℕ) (hs : 1 ≤ s) : Hs s ≤ Real.log s + 1 / s + Real.eulerMascheroniConstant := by
  have := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
  unfold Real.eulerMascheroniSeq at this
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have h2 : Real.log ((s:ℝ) + 1) ≤ Real.log s + 1 / s := by
    have : (s:ℝ) + 1 = s * (1 + 1 / s) := by field_simp
    rw [this, Real.log_mul hs0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (s:ℝ) by positivity)
    linarith
  rw [Hs_harm]; linarith

lemma dsum_est (N : ℕ) (hN : 1 ≤ N) : |(dsum N : ℝ) - (N * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)| ≤ 12 * Real.sqrt N := by
  set γ := Real.eulerMascheroniConstant with hγ
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  set s := Nat.sqrt N with hs
  have hs1 : 1 ≤ s := Nat.sqrt_pos.2 hN
  have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs1
  set r := Real.sqrt N with hr
  have hr2 : r * r = N := Real.mul_self_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsr1 : (s:ℝ) ≤ r := Real.nat_sqrt_le_real_sqrt
  have hsr2 : r ≤ s + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hh := hyperbola N
  rw [← hs] at hh
  have hhr : (dsum N : ℝ) = 2 * ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) - s ^ 2 := by
    have : (dsum N : ℝ) + s ^ 2 = 2 * ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) := by exact_mod_cast hh
    linarith
  have hup : ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) ≤ N * Hs s := by
    unfold Hs; rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_one_div]; exact Nat.cast_div_le
  have hlow : N * Hs s - s ≤ ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) := by
    have : N * Hs s - s = ∑ a ∈ Icc 1 s, ((N:ℝ) / a - 1) := by
      unfold Hs; rw [sum_sub_distrib, mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
    rw [this]
    refine sum_le_sum fun a ha => ?_
    have ha1 := (mem_Icc.1 ha).1
    have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
    have := Nat.lt_div_mul_add (a := N) (b := a) ha1
    have h2 : (N:ℝ) < (N / a : ℕ) * a + a := by exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ ha0]; linarith
  have h1 := Hs_low s hs1
  have h2 := Hs_up s hs1
  -- log s versus log N / 2
  have hlogr : Real.log r = Real.log N / 2 := Real.log_sqrt (by linarith)
  have l1 : Real.log s ≤ Real.log N / 2 := by rw [← hlogr]; exact Real.log_le_log (by linarith) hsr1
  have l2 : Real.log N / 2 ≤ Real.log s + 1 / s := by
    rw [← hlogr]
    have e : (s:ℝ) + 1 = s * (1 + 1 / s) := by field_simp
    calc Real.log r ≤ Real.log (s + 1) := Real.log_le_log (by linarith) hsr2
      _ = Real.log s + Real.log (1 + 1 / s) := by rw [e, Real.log_mul (by linarith) (by positivity)]
      _ ≤ _ := by have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (s:ℝ) by positivity)
                  linarith
  have hNs : (N:ℝ) * (1 / s) ≤ 2 * r := by
    rw [mul_one_div, div_le_iff₀ (by linarith), ← hr2]
    nlinarith
  have u1 : (N:ℝ) * Hs s ≤ N * (Real.log N / 2 + γ) + 2 * r := by
    have : (N:ℝ) * Hs s ≤ N * (Real.log s + 1 / s + γ) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have : (N:ℝ) * (Real.log s) ≤ N * (Real.log N / 2) := mul_le_mul_of_nonneg_left l1 (by linarith)
    nlinarith
  have u2 : N * (Real.log N / 2 + γ) - 2 * r ≤ (N:ℝ) * Hs s := by
    have a1 : (N:ℝ) * (Real.log s + γ) ≤ N * Hs s := mul_le_mul_of_nonneg_left h1 (by linarith)
    have a2 : (N:ℝ) * (Real.log N / 2) ≤ N * (Real.log s + 1 / s) := mul_le_mul_of_nonneg_left l2 (by linarith)
    nlinarith
  have s2 : (s:ℝ) ^ 2 ≤ N := by rw [← hr2]; nlinarith
  have s3 : (N:ℝ) - 4 * r ≤ (s:ℝ) ^ 2 := by rw [← hr2]; nlinarith
  rw [hhr, abs_le]
  constructor <;> nlinarith

lemma log_fact (N : ℕ) (hN : 1 ≤ N) : |∑ n ∈ Icc 1 N, Real.log n - (N * Real.log N - N)| ≤ 2 * Real.sqrt N := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have key : N * Real.log N - N ≤ ∑ n ∈ Icc 1 N, Real.log n ∧ ∑ n ∈ Icc 1 N, Real.log n ≤ N * Real.log N - N + 1 + Real.log N := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      obtain ⟨i1, i2⟩ := ih hN1
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
      have e : ((N + 1 : ℕ):ℝ) = N * (1 + 1 / N) := by push_cast; field_simp
      have el : Real.log ((N + 1 : ℕ):ℝ) = Real.log N + Real.log (1 + 1 / N) := by rw [e, Real.log_mul (by linarith) (by positivity)]
      have b1 : Real.log (1 + 1 / (N:ℝ)) ≤ 1 / N := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (N:ℝ) by positivity); linarith
      have b2 : 1 / ((N:ℝ) + 1) ≤ Real.log (1 + 1 / N) := by
        have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (N:ℝ) by positivity)
        have e2 : 1 - (1 + 1 / (N:ℝ))⁻¹ = 1 / (N + 1) := by field_simp; ring
        rw [e2] at this; exact this
      have c1 : (N:ℝ) * Real.log (1 + 1 / N) ≤ 1 := by
        calc _ ≤ (N:ℝ) * (1 / N) := mul_le_mul_of_nonneg_left b1 (by linarith)
          _ = 1 := by field_simp
      have c2 : 1 ≤ ((N:ℝ) + 1) * Real.log (1 + 1 / N) := by
        calc (1:ℝ) = (N + 1) * (1 / (N + 1)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by linarith)
      rw [el]; push_cast
      constructor <;> nlinarith
  have hr : 1 + Real.log N ≤ 2 * Real.sqrt N := by
    have h1 : Real.log (Real.sqrt N) = Real.log N / 2 := Real.log_sqrt (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < N))
    linarith
  have := Real.sqrt_nonneg (N:ℝ)
  rw [abs_le]; constructor <;> linarith [key.1, key.2]

noncomputable def fL (n : ℕ) : ℝ := Real.log n - n.divisors.card + 2 * Real.eulerMascheroniConstant
noncomputable def FL (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, fL n

lemma FL_bd (N : ℕ) : |FL N| ≤ 14 * Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with h | hN
  · subst h; simp [FL]
  have e : FL N = (∑ n ∈ Icc 1 N, Real.log n - (N * Real.log N - N)) - ((dsum N : ℝ) - (N * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)) := by
    unfold FL fL dsum
    rw [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
  rw [e]
  have h1 := log_fact N hN
  have h2 := dsum_est N hN
  refine (abs_sub _ _).trans ?_
  linarith

lemma sumrt (T : ℕ) : ∑ k ∈ Icc 1 T, 1 / Real.sqrt k ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have ha : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
    have hb : 0 < Real.sqrt ((T + 1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt ((T + 1 : ℕ):ℝ) ^ 2 = T + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have key : 1 / Real.sqrt ((T + 1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((T + 1 : ℕ):ℝ) - 2 * Real.sqrt T := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((T + 1 : ℕ):ℝ) - Real.sqrt T)]
    linarith

lemma M_unif (η : ℝ) (hη : 0 < η) : ∃ X : ℝ, 0 ≤ X ∧ ∀ N m : ℕ, m ≤ N → |Mx m| ≤ η * N + X := by
  have h := (Metric.tendsto_nhds.1 Mx_lim) η hη
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine ⟨max X 1, by positivity, fun N m hm => ?_⟩
  have hmN : (m:ℝ) ≤ N := by exact_mod_cast hm
  by_cases hc : max X 1 ≤ (m:ℝ)
  · have h1 := hX m ((le_max_left _ _).trans hc)
    have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hc)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0] at h1
    have : 0 ≤ max X 1 := by positivity
    nlinarith
  · have h1 := Mx_abs m (by positivity)
    have : 0 ≤ η * N := by positivity
    linarith [not_le.1 hc]

lemma axer : Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N, mu d * FL (N / d)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 56 / ε + 1 ≤ b := exists_nat_ge _
  have hb1 : (1:ℝ) ≤ b := by have : 0 < 56 / ε := by positivity
                             linarith
  have hbn : 1 ≤ b := by exact_mod_cast hb1
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = b ^ 2 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow _ _ hbn
  set S : ℝ := ∑ k ∈ Icc 1 B, |FL k| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨X, hX0, hX⟩ := M_unif (ε / (8 * (S + 1))) (by positivity)
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 16 * (S + 1) * X / ε ≤ N0 := exists_nat_ge _
  refine ⟨N0 + B + 1, fun N hN => ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNX : (S + 1) * X ≤ ε / 16 * N := by
    have : 16 * (S + 1) * X / ε ≤ N := hN0.trans (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_le_iff₀ hε] at this
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNr, div_lt_iff₀ hNr]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = N / B := ⟨_, rfl⟩
  have hDN : D ≤ N := by rw [hD]; exact Nat.div_le_self _ _
  have hsplit : ∑ d ∈ Icc 1 N, mu d * FL (N / d) = ∑ d ∈ Icc 1 D, mu d * FL (N / d) + ∑ d ∈ Ioc D N, mu d * FL (N / d) := by
    rw [← sum_union]
    · congr 1; ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    · rw [disjoint_left]; intro d h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
  have h1 : |∑ d ∈ Icc 1 D, mu d * FL (N / d)| ≤ ε / 2 * N := by
    calc _ ≤ ∑ d ∈ Icc 1 D, |mu d * FL (N / d)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 D, 14 * Real.sqrt N * (1 / Real.sqrt d) := by
          refine sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have a1 := FL_bd (N / d)
          have a2 : Real.sqrt ((N / d : ℕ):ℝ) ≤ Real.sqrt N * (1 / Real.sqrt d) := by
            rw [mul_one_div, ← Real.sqrt_div (by positivity)]
            exact Real.sqrt_le_sqrt Nat.cast_div_le
          calc _ ≤ 1 * (14 * Real.sqrt ((N / d : ℕ):ℝ)) := mul_le_mul (mu_abs d) a1 (abs_nonneg _) (by norm_num)
            _ ≤ _ := by linarith
      _ ≤ 14 * Real.sqrt N * (2 * Real.sqrt D) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sumrt D) (by positivity)
      _ ≤ 14 * Real.sqrt N * (2 * (Real.sqrt N / b)) := by
          have : Real.sqrt D ≤ Real.sqrt N / b := by
            have e : (b:ℝ) = Real.sqrt ((B:ℕ):ℝ) := by rw [hB]; push_cast; exact (Real.sqrt_sq (by positivity)).symm
            rw [e, ← Real.sqrt_div (by positivity)]
            rw [hD]; exact Real.sqrt_le_sqrt Nat.cast_div_le
          gcongr
      _ = 28 * (Real.sqrt N * Real.sqrt N) / b := by ring
      _ = 28 * N / b := by rw [Real.mul_self_sqrt hNr.le]
      _ ≤ ε / 2 * N := by
          rw [div_le_iff₀ (by linarith)]
          have : 56 ≤ ε * b := by
            have : 56 / ε ≤ (b:ℝ) := by linarith
            rw [div_le_iff₀ hε] at this; linarith
          nlinarith
  have h2 : ∑ d ∈ Ioc D N, mu d * FL (N / d) = ∑ k ∈ Icc 1 (B - 1), FL k * (Mx ((N / k : ℕ):ℝ) - Mx ((N / (k + 1) : ℕ):ℝ)) := by
    have hm : ∀ d ∈ Ioc D N, N / d ∈ Icc 1 (B - 1) := by
      intro d hd
      rw [mem_Ioc] at hd
      rw [mem_Icc]
      refine ⟨Nat.div_pos hd.2 (by omega), ?_⟩
      have : N / d < B := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.lt_div_mul_add (a := N) (b := B) hB1
        rw [← hD] at this
        calc N < D * B + B := this
          _ = B * (D + 1) := by ring
          _ ≤ B * d := Nat.mul_le_mul_left _ hd.1
      exact Nat.le_sub_one_of_lt this
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    have hset : (Ioc D N).filter (fun d => N / d = k) = Ioc (N / (k + 1)) (N / k) := by
      ext d
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hd : 0 < d := by omega
        constructor
        · rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← Nat.div_lt_iff_lt_mul hd, h3]; exact Nat.lt_succ_self k
        · rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← Nat.le_div_iff_mul_le hd, h3]
      · rintro ⟨h1, h2⟩
        have hDk : D ≤ N / (k + 1) := by rw [hD]; exact Nat.div_le_div_left (by omega) (by omega)
        have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h1
        refine ⟨⟨lt_of_le_of_lt hDk h1, h2.trans (Nat.div_le_self _ _)⟩, ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← Nat.div_lt_iff_lt_mul hd] at h1
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← Nat.le_div_iff_mul_le hd] at h2
        exact le_antisymm (Nat.lt_succ_iff.1 h1) h2
    rw [hset]
    have hle : N / (k + 1) ≤ N / k := Nat.div_le_div_left (by omega) (by omega)
    rw [mertens, mertens]
    have : ∑ i ∈ Icc 1 (N / k), mu i = ∑ i ∈ Icc 1 (N / (k + 1)), mu i + ∑ i ∈ Ioc (N / (k + 1)) (N / k), mu i := by
      generalize N / (k + 1) = x at hle ⊢
      generalize N / k = y at hle ⊢
      rw [← sum_union]
      · congr 1; ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      · rw [disjoint_left]; intro d h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [this, add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have : N / d = k := by
      have : d ∈ (Ioc D N).filter (fun d => N / d = k) := by rw [hset]; exact hd
      exact (mem_filter.1 this).2
    rw [this]; ring
  have h3 : |∑ d ∈ Ioc D N, mu d * FL (N / d)| ≤ S * (2 * (ε / (8 * (S + 1)) * N + X)) := by
    rw [h2]
    calc _ ≤ ∑ k ∈ Icc 1 (B - 1), |FL k * (Mx ((N / k : ℕ):ℝ) - Mx ((N / (k + 1) : ℕ):ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 (B - 1), |FL k| * (2 * (ε / (8 * (S + 1)) * N + X)) := by
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have a1 := hX N (N / k) (Nat.div_le_self _ _)
          have a2 := hX N (N / (k + 1)) (Nat.div_le_self _ _)
          have := abs_sub (Mx ((N / k : ℕ):ℝ)) (Mx ((N / (k + 1) : ℕ):ℝ))
          linarith
      _ = (∑ k ∈ Icc 1 (B - 1), |FL k|) * (2 * (ε / (8 * (S + 1)) * N + X)) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun _ _ _ => abs_nonneg _) (by positivity)
  have h4 : S * (2 * (ε / (8 * (S + 1)) * N + X)) ≤ ε / 4 * N + ε / 8 * N := by
    have e : (S + 1) * (ε / (8 * (S + 1)) * N) = ε / 8 * N := by field_simp
    have : 0 ≤ ε / (8 * (S + 1)) * N + X := by positivity
    nlinarith
  rw [hsplit]
  have := abs_add_le (∑ d ∈ Icc 1 D, mu d * FL (N / d)) (∑ d ∈ Ioc D N, mu d * FL (N / d))
  have : 0 < ε * N := by positivity
  linarith

lemma ioc_icc (N : ℕ) : Ioc 0 N = Icc 1 N := rfl

lemma psi_id (N : ℕ) (hN : 1 ≤ N) : Chebyshev.psi N = N - 2 * Real.eulerMascheroniConstant + ∑ d ∈ Icc 1 N, mu d * FL (N / d) := by
  have a1 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) ArithmeticFunction.log N
  rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt] at a1
  have a2 := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.moebius : ArithmeticFunction ℤ) N
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at a2
  have a3 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (ArithmeticFunction.moebius : ArithmeticFunction ℤ) ((ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) N
  have b3 : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * ((ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) = (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    rw [ArithmeticFunction.natCoe_mul, ← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
  rw [b3] at a3
  have hz : (ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) = ArithmeticFunction.sigma 0 := by
    have := ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0)
    rwa [ArithmeticFunction.pow_zero_eq_zeta] at this
  have c2 : ∑ d ∈ Icc 1 N, mu d * ((N / d : ℕ):ℝ) = 1 := by
    have : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
      rw [sum_eq_single 1]
      · simp
      · intro b _ hb; exact ArithmeticFunction.one_apply_ne hb
      · intro h; exact absurd (mem_Ioc.2 ⟨by norm_num, hN⟩) h
    rw [this] at a2
    have a2' : ∑ d ∈ Icc 1 N, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ) = 1 := a2.symm
    have a4 := congrArg (Int.cast (R := ℝ)) a2'
    unfold mu
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using a4
  have c3 : ∑ d ∈ Icc 1 N, mu d * ((dsum (N / d) : ℕ):ℝ) = N := by
    have e1 : ∑ n ∈ Ioc 0 N, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = N := by
      have := ArithmeticFunction.sum_Ioc_zeta N
      simp only [ArithmeticFunction.natCoe_apply]
      exact_mod_cast this
    rw [e1] at a3
    have e2 : ∀ K : ℕ, ∑ m ∈ Ioc 0 K, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) m = (dsum K : ℤ) := by
      intro K
      unfold dsum
      rw [Nat.cast_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [ArithmeticFunction.natCoe_apply, hz, ArithmeticFunction.sigma_zero_apply]
    simp only [e2] at a3
    have a3' : ∑ d ∈ Icc 1 N, ArithmeticFunction.moebius d * ((dsum (N / d) : ℕ) : ℤ) = N := a3.symm
    have a4 := congrArg (Int.cast (R := ℝ)) a3'
    unfold mu
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using a4
  have c1 : Chebyshev.psi N = ∑ d ∈ Icc 1 N, mu d * ∑ m ∈ Icc 1 (N / d), Real.log m := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, a1]
    refine sum_congr rfl fun d _ => ?_
    unfold mu
    rw [ArithmeticFunction.intCoe_apply]; rfl
  have e : ∀ K : ℕ, FL K = ∑ m ∈ Icc 1 K, Real.log m - dsum K + 2 * Real.eulerMascheroniConstant * K := by
    intro K
    unfold FL fL dsum
    rw [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
  have : ∑ d ∈ Icc 1 N, mu d * FL (N / d) = ∑ d ∈ Icc 1 N, mu d * ∑ m ∈ Icc 1 (N / d), Real.log m - ∑ d ∈ Icc 1 N, mu d * ((dsum (N / d) : ℕ):ℝ) + 2 * Real.eulerMascheroniConstant * ∑ d ∈ Icc 1 N, mu d * ((N / d : ℕ):ℝ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [e]; ring
  rw [this, c1, c2, c3]; ring

/-- The prime number theorem for psi. -/
theorem psi_lim : Tendsto (fun N : ℕ => Chebyshev.psi N / N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => 1 - 2 * Real.eulerMascheroniConstant * (1 / (N:ℝ)) + (∑ d ∈ Icc 1 N, mu d * FL (N / d)) / N) atTop (𝓝 (1 - 2 * Real.eulerMascheroniConstant * 0 + 0)) :=
    (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).add axer
  rw [mul_zero, sub_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0:ℝ) < N := by exact_mod_cast hN
  rw [psi_id N hN]; field_simp

theorem theta_lim : Tendsto (fun N : ℕ => Chebyshev.theta N / N) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun N : ℕ => (Chebyshev.psi N - Chebyshev.theta N) / N) atTop (𝓝 0) := by
    have hs : Tendsto (fun N : ℕ => C / Real.sqrt N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hs
    · exact div_nonneg (by have := Chebyshev.theta_le_psi (N:ℝ); linarith) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNr : (0:ℝ) < N := by exact_mod_cast hN
      rw [div_le_div_iff₀ hNr (Real.sqrt_pos.2 hNr)]
      have := mul_le_mul_of_nonneg_right (hC N) (Real.sqrt_nonneg (N:ℝ))
      rwa [mul_assoc, Real.mul_self_sqrt hNr.le] at this
  have := psi_lim.sub h0
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  ring

end PNT

namespace PrimeAverage
open Finset Filter Real Topology
noncomputable section

private def wt (q : ℕ) : ℝ := if q.Prime then log q else 0

private lemma wt_nonneg (q : ℕ) : 0 ≤ wt q := by
  unfold wt
  split <;> simp [Real.log_natCast_nonneg]

private lemma weights (N : ℕ) :
    ∑ i ∈ range N, wt (i+1) = Chebyshev.theta N := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, sum_filter,
    ← show range (N+1) = Icc 0 N by simp [Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero N)],
    sum_range_succ']
  simp [wt]

private lemma ahead (N d : ℕ) :
    ∑ i ∈ range N, wt (i+1+d) = Chebyshev.theta (N+d : ℕ) - Chebyshev.theta d := by
  rw [← weights, ← weights, Nat.add_comm N d, sum_range_add, add_sub_cancel_left]
  exact sum_congr rfl fun i _ => congrArg wt (by omega)

private lemma behind (N d : ℕ) :
    ∑ i ∈ range N, wt (i+1-d) = Chebyshev.theta (N-d : ℕ) := by
  have hz (m : ℕ) (hm : m ≤ d) : ∑ i ∈ range m, wt (i+1-d) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    simp [show i+1-d=0 by omega, wt]
  rcases le_total N d with h|h
  · rw [hz N h, Nat.sub_eq_zero_of_le h]
    simp
  · conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add, hz d le_rfl, zero_add]
    rw [← weights]
    exact sum_congr rfl fun i _ => congrArg wt (by omega)

private lemma ratio_add (d : ℕ) :
    Tendsto (fun n : ℕ => ((n+d : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x := (1:ℝ))).add h
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_add, add_div, div_self (by positivity : (n:ℝ) ≠ 0)]

private lemma ratio_sub (d : ℕ) :
    Tendsto (fun n : ℕ => ((n-d : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have : 0 < n := by omega
  rw [Nat.cast_sub hn.le, sub_div, div_self (by positivity : (n:ℝ) ≠ 0)]

private def term (n q : ℕ) : ℝ := if q.Prime then log n else 0

private lemma term_nn (n q : ℕ) : 0 ≤ term n q := by
  unfold term
  split <;> simp [Real.log_natCast_nonneg]

/-- For a fixed shift, changing the logarithm back to the original argument
introduces an error tending to zero, hence also zero in Cesàro mean. -/
private lemma shifted (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 1))
    (ht : Tendsto (fun N : ℕ => (∑ i ∈ range N, wt (s (i+1))) / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, term (i+1) (s (i+1))) / N) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => wt (s n) - term n (s n)) atTop (𝓝 0) := by
    have hl := (hr.log one_ne_zero).norm
    rw [log_one, norm_zero] at hl
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_gt_atTop 0)] with n hn hn'
    rw [log_div (by positivity) (by positivity)]
    unfold wt term
    split
    · exact le_rfl
    · simp
  have t := ht.sub (h.comp (tendsto_add_atTop_nat 1)).cesaro
  rw [sub_zero] at t
  refine t.congr fun N => ?_
  simp only [Function.comp_apply, sum_sub_distrib]
  ring

private lemma shifted_theta (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 1))
    (hpnt : Tendsto (fun N : ℕ => Chebyshev.theta N / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => Chebyshev.theta (s N) / N) atTop (𝓝 1) := by
  have t := (hpnt.comp hs).mul hr
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  have : (s n : ℝ) ≠ 0 := by positivity
  field_simp

private def ker (d : ℕ) : ℝ := 1 / (d:ℝ)^2
private def row (i d : ℕ) : ℝ :=
  ker d * (term (i+1) (i+1+d) + term (i+1) (i+1-d))
private def avg (N d : ℕ) := (∑ i ∈ range N, row i d) / N

private lemma avg_limit (d : ℕ)
    (hpnt : Tendsto (fun N : ℕ => Chebyshev.theta N / N) atTop (𝓝 1)) :
    Tendsto (fun N => avg N d) atTop (𝓝 (ker d * (1 + 1))) := by
  have ha := tendsto_add_atTop_nat d
  have hb := tendsto_sub_atTop_nat d
  have c : Tendsto (fun n : ℕ => Chebyshev.theta d / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a := (shifted_theta _ ha (ratio_add d) hpnt).sub c
  rw [sub_zero] at a
  have u := shifted _ ha (ratio_add d) (by simpa only [ahead, sub_div] using a)
  have v := shifted _ hb (ratio_sub d) (by simpa only [behind] using shifted_theta _ hb (ratio_sub d) hpnt)
  refine ((u.add v).const_mul (ker d)).congr fun N => ?_
  simp only [avg, row, ← mul_sum, sum_add_distrib]
  ring

private lemma log_bound {n q d : ℕ} (hd : 0 < d) (hn : 0 < n) (h : n ≤ q+d) :
    term n q ≤ wt q + (log 2 + log d) := by
  have hl : 0 ≤ log 2 + log d := add_nonneg (by positivity) (log_natCast_nonneg _)
  unfold term wt
  split
  · rename_i hq
    have hq' := hq.one_lt
    have hnq : n ≤ q * (2 * d) := by nlinarith
    rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hnq)
  · simpa using hl

private def major (d : ℕ) : ℝ := ker d * (3 * log 4 + 2 * (log 2 + log d))

private lemma avg_bound (N d : ℕ) (hN : 0 < N) : ‖avg N d‖ ≤ major d := by
  have hw : 0 ≤ ker d := by unfold ker; positivity
  have hz : 0 ≤ avg N d := by
    exact div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg hw (add_nonneg (term_nn _ _) (term_nn _ _))) (by positivity)
  rw [Real.norm_of_nonneg hz]
  by_cases hd : d = 0
  · simp [avg, row, major, ker, hd]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  have hl : 0 ≤ log 4 := by positivity
  have h2 : 0 ≤ log 2 := by positivity
  unfold avg major row
  rw [← mul_sum, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
  by_cases h : d ≤ N
  · calc
      _ ≤ ∑ i ∈ range N, (wt (i+1+d) + (log 2 + log d) +
          (wt (i+1-d) + (log 2 + log d))) :=
        sum_le_sum fun i _ => add_le_add (log_bound hd' (by omega) (by omega))
          (log_bound hd' (by omega) (by omega))
      _ ≤ _ := by
        simp only [sum_add_distrib, ahead, behind, sum_const, card_range, nsmul_eq_mul]
        have hu := Chebyshev.theta_le_log4_mul_x (x := ((N+d : ℕ) : ℝ)) (by positivity)
        have hv := Chebyshev.theta_le_log4_mul_x (x := ((N-d : ℕ) : ℝ)) (by positivity)
        rw [Nat.cast_add] at hu
        rw [Nat.cast_sub h] at hv
        rw [Nat.cast_add, Nat.cast_sub h]
        linarith only [hu, hv, Chebyshev.theta_nonneg (d:ℝ),
          mul_nonneg hl (Nat.cast_nonneg (α := ℝ) N)]
  · calc
      _ ≤ ∑ _i ∈ range N, (log d + log d) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have hle : log (↑(i+1 : ℕ)) ≤ log d :=
          Real.log_le_log (by positivity) (by exact_mod_cast (show i+1 ≤ d by omega))
        have hterm (q : ℕ) : term (i+1) q ≤ log d := by
          unfold term
          split
          · exact hle
          · exact log_natCast_nonneg _
        exact add_le_add (hterm _) (hterm _)
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        nlinarith [show (0:ℝ) ≤ N by positivity]

private lemma major_sum : Summable major := by
  have hk : Summable ker := hasSum_zeta_two.summable
  have hs : Summable (fun d : ℕ => 1 / (d:ℝ) ^ ((2:ℝ) - 1/2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((hk.mul_right (3 * log 4 + 2 * log 2)).add (hs.mul_right 4))
  · have := log_natCast_nonneg d
    unfold major ker
    positivity
  · simp only [major, ker]
    by_cases h : d = 0
    · rw [h]
      norm_num
    have hd : (0:ℝ) < d := by positivity
    rw [Real.rpow_sub hd, Real.rpow_two, one_div_div]
    have hlog := Real.log_le_rpow_div hd.le (show (0:ℝ) < 1/2 by norm_num)
    field_simp
    linarith

private lemma row_sum (i : ℕ) : Summable (row i) := by
  have hk : Summable ker := hasSum_zeta_two.summable
  have ht (q : ℕ) : term (i+1) q ≤ log (↑(i+1 : ℕ)) := by
    unfold term
    split
    · exact le_rfl
    · exact log_natCast_nonneg _
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    (hk.mul_right (log (↑(i+1 : ℕ)) + log (↑(i+1 : ℕ))))
  · exact mul_nonneg (by unfold ker; positivity) (add_nonneg (term_nn _ _) (term_nn _ _))
  · exact mul_le_mul_of_nonneg_left (add_le_add (ht _) (ht _)) (by unfold ker; positivity)

private def mass (i : ℕ) := ∑' d, row i d

private lemma mean_limit
    (hpnt : Tendsto (fun N : ℕ => Chebyshev.theta N / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, mass i) / N) atTop (𝓝 (π ^ 2 / 3)) := by
  have t := tendsto_tsum_of_dominated_convergence (f := avg) (g := fun d => ker d * (1+1))
    major_sum (fun d => avg_limit d hpnt)
    ((eventually_gt_atTop 0).mono fun N hN d => avg_bound N d hN)
  have hk : HasSum ker (π^2/6) := hasSum_zeta_two
  rw [hk.summable.tsum_mul_right, hk.tsum_eq, show π^2/6*(1+1) = π^2/3 by ring] at t
  refine t.congr fun N => ?_
  unfold avg mass
  rw [tsum_div_const, Summable.tsum_finsetSum (fun i _ => row_sum i)]

/-- Each increment of the logarithmic weighting error is bounded by
the preceding partial sum times log(1 + 1/N). -/
private lemma weighted {f : ℕ → ℝ} {L : ℝ} (hf : ∀ i, 0 ≤ f i)
    (ht : Tendsto (fun N : ℕ => (∑ i ∈ range N, f i) / N) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, log (↑(i+1 : ℕ)) * f i) / (N * log N))
      atTop (𝓝 L) := by
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  let C := max B 0
  have hc : 0 ≤ C := le_max_right _ _
  let S (N : ℕ) := ∑ i ∈ range N, f i
  let E (N : ℕ) := log N * S N - ∑ i ∈ range N, log (↑(i+1 : ℕ)) * f i
  have he (N : ℕ) : 0 ≤ E N ∧ E N ≤ C * N := by
    induction N with
    | zero => simp [E, S]
    | succ n ih =>
      have e : E (n+1) = E n + (log (↑(n+1 : ℕ)) - log n) * S n := by
        simp only [E, S, sum_range_succ]
        ring
      rw [e]
      by_cases hn : n = 0
      · subst n
        simpa [E, S] using hc
      have hn' : (0:ℝ) < n := by positivity
      have hinc : 0 ≤ log (↑(n+1 : ℕ)) - log n :=
        sub_nonneg.mpr (Real.log_le_log hn' (by simp))
      have hS : S n ≤ C * n :=
        (div_le_iff₀ hn').mp (le_trans (hB (Set.mem_range_self n)) (le_max_left _ _))
      have hup : (log (↑(n+1 : ℕ)) - log n) * (n:ℝ) ≤ 1 := by
        rw [← Real.log_div (by positivity) hn'.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < ↑(n+1 : ℕ)) hn')
        rw [Nat.cast_add, Nat.cast_one] at h ⊢
        field_simp at h
        linarith
      constructor
      · exact add_nonneg ih.1 (mul_nonneg hinc (sum_nonneg fun i _ => hf i))
      · have h := mul_le_mul_of_nonneg_left hS hinc
        rw [Nat.cast_add, Nat.cast_one] at h hup ⊢
        linarith only [h, ih.2, mul_le_mul_of_nonneg_left hup hc]
  have err : Tendsto (fun n : ℕ => E n / (n * log n)) atTop (𝓝 0) := by
    have lim : Tendsto (fun n : ℕ => C / log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' ?_ ?_ lim
    · exact Eventually.of_forall fun n => div_nonneg (he n).1
        (mul_nonneg (by positivity) (log_natCast_nonneg n))
    · filter_upwards [eventually_gt_atTop 1] with n hn
      have hp : (0:ℝ) < n := by positivity
      have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
      field_simp
      simpa only [mul_comm] using (he n).2
  have t := ht.sub err
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
  unfold E S
  field_simp
  ring

/-- Split the defining sum at n and reflect its finite lower half.
The zero-distance term vanishes on both sides. -/
private lemma mass_eq (i : ℕ) :
    mass i = log (↑(i+1 : ℕ)) * ∑' q : ℕ,
      if q.Prime ∧ q ≠ i+1 then 1 / ((↑(i+1 : ℕ) : ℝ) - q)^2 else 0 := by
  let n := i + 1
  let r (q : ℕ) : ℝ := log n *
    (if q.Prime ∧ q ≠ n then 1 / ((n:ℝ) - q)^2 else 0)
  let a (d : ℕ) := ker d * term n (n+d)
  let b (d : ℕ) := ker d * term n (n-d)
  have hs (s : ℕ → ℕ) : Summable (fun d => ker d * term n (s d)) := by
    have hk : Summable ker := hasSum_zeta_two.summable
    refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) (hk.mul_right (log n))
    · exact mul_nonneg (by unfold ker; positivity) (term_nn _ _)
    · apply mul_le_mul_of_nonneg_left _ (by unfold ker; positivity)
      unfold term
      split
      · exact le_rfl
      · exact log_natCast_nonneg _
  have ha : Summable a := hs (fun d => n+d)
  have hb : Summable b := hs (fun d => n-d)
  have far (d : ℕ) : r (d+n) = a d := by
    by_cases hd : d = 0
    · simp [hd, r, a, ker]
    have e : n + d ≠ n := by omega
    have eq : (n:ℝ) - ↑(n+d : ℕ) = -(d:ℝ) := by push_cast; ring
    simp only [Nat.add_comm d n, r, a, ker, term, e, ne_eq, not_false_eq_true, and_true, eq, neg_sq]
    split <;> ring
  have near (d : ℕ) (hd : d ≤ n) : r (n-d) = b d := by
    by_cases hz : d = 0
    · simp [hz, r, b, ker]
    have e : n - d ≠ n := by omega
    have eq : (n:ℝ) - ↑(n-d : ℕ) = (d:ℝ) := by rw [Nat.cast_sub hd]; ring
    simp only [r, b, ker, term, e, ne_eq, not_false_eq_true, and_true, eq]
    split <;> ring
  have hr : Summable r := (summable_nat_add_iff n).mp (by simpa only [far] using ha)
  have low : ∑' d, b d = ∑ q ∈ range n, r q := by
    rw [tsum_eq_sum (s := range (n+1)) (fun d hd => by
      have h : n ≤ d := by simp only [mem_range] at hd; omega
      simp [b, term, Nat.sub_eq_zero_of_le h, Nat.not_prime_zero])]
    calc
      _ = ∑ d ∈ range (n+1), r (n+1-1-d) := by
        refine sum_congr rfl fun d hd => ?_
        have h := mem_range.mp hd
        rw [Nat.add_sub_cancel, near d (by omega)]
      _ = _ := by rw [sum_range_reflect, sum_range_succ]; simp [r]
  rw [← tsum_mul_left]
  change (∑' d, ker d * (term n (n+d) + term n (n-d))) = ∑' q, r q
  simp only [mul_add]
  rw [ha.tsum_add hb, low, ← hr.sum_add_tsum_nat_add n, add_comm]
  simp only [far]

private theorem conclude
    (hpnt : Tendsto (fun N : ℕ => Chebyshev.theta N / N) atTop (𝓝 1)) :
    OMA.R_mo_401855_R1.H1 := by
  have nn (i : ℕ) : 0 ≤ mass i := by
    exact tsum_nonneg fun d => mul_nonneg (by unfold ker; positivity)
      (add_nonneg (term_nn _ _) (term_nn _ _))
  refine (weighted nn (mean_limit hpnt)).congr fun N => ?_
  rw [← show Ico 1 (N+1) = Icc 1 N from Ico_succ_right_eq_Icc 1 N,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1 i, OMA.S_mo_401855.alpha, mass_eq, sq, mul_assoc]

end
end PrimeAverage

theorem OMA.solution : OMA.R_mo_401855_R1.H1 :=
  PrimeAverage.conclude PNT.theta_lim
