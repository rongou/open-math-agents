import OMAReductions.R_oeis_a091590_R1
import Mathlib

-- Credit: @longvvy
/-!
# Harmonic denominators at decimal indices

The entire `PNT` section through `den_lim` below is from @Air-crypto's proof
of OEIS A114467 (Apache-2.0), included here because submissions cannot
import other proof files.
https://github.com/lefttosolve2/open-math-agents/pull/113830
Source: proofs/oeis-a114467.lean, blob 473755e37e9bfc5f2518953d340f125449c813bd.

The denominator divides the lcm of 1 through N. For fixed K and large N,
each prime p in (N/K, N] survives reduction since the multiples of p
contribute harmonic (N / p) divided by p, with only finitely many
possible numerators. The two prime number theorem estimates give the
limit for all N. The final theorem specializes it to the decimal subsequence.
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

/-! ### harmonic numbers -/

lemma harm_split (p N : ℕ) (hp : 1 ≤ p) : harmonic N = (p:ℚ)⁻¹ * harmonic (N / p) + ∑ m ∈ (Icc 1 N).filter (fun m => ¬ p ∣ m), (m:ℚ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc, ← sum_filter_add_sum_filter_not (Icc 1 N) (fun m => p ∣ m)]
  congr 1
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => p * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_filter, mem_Icc]
    have := (Nat.le_div_iff_mul_le hp).1 hj.2
    exact ⟨⟨Nat.mul_pos hp hj.1, by rw [mul_comm]; exact this⟩, Dvd.intro _ rfl⟩
  · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hp hab
  · intro m hm
    rw [mem_filter, mem_Icc] at hm
    obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hm
    refine ⟨j, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left h1, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hp, mul_comm]; exact h2
  · intro j _; push_cast; rw [mul_inv]

lemma norm_rat (p : ℕ) [Fact p.Prime] (q : ℚ) (h : ¬ p ∣ q.den) : padicNorm p q ≤ 1 := by
  have e : q = (q.num : ℚ) / ((q.den : ℕ) : ℚ) := (Rat.num_div_den q).symm
  have h1 : padicNorm p ((q.den : ℕ) : ℚ) = 1 := by rw [padicNorm.nat_eq_one_iff]; exact h
  have h2 : padicNorm p ((q.num : ℚ) / ((q.den : ℕ) : ℚ)) ≤ 1 := by
    rw [padicNorm.div, h1, div_one]; exact padicNorm.of_int _
  rwa [← e] at h2

lemma harm_den (p N : ℕ) (hp : p.Prime) (h1 : p ≤ N) (hsq : N / p < p) (hbig : (harmonic (N / p)).num < p) : p ∣ (harmonic N).den := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hc
  set k := N / p with hk
  have hk0 : k ≠ 0 := (Nat.div_pos h1 hp.pos).ne'
  have hpos : 0 < harmonic k := harmonic_pos hk0
  have hnum : 0 < (harmonic k).num := Rat.num_pos.2 hpos
  have n1 : padicNorm p (((harmonic k).num : ℤ) : ℚ) = 1 := by
    rw [padicNorm.int_eq_one_iff]
    intro hd
    have := Int.le_of_dvd hnum hd
    omega
  have n2 : padicNorm p (((harmonic k).den : ℕ) : ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]
    intro hd
    have hle : padicNorm p (harmonic k) ≤ 1 := by
      rw [harmonic_eq_sum_Icc]
      refine padicNorm.sum_le' (fun m hm => ?_) zero_le_one
      rw [mem_Icc] at hm
      have : padicNorm p ((m:ℚ)) = 1 := by
        rw [padicNorm.nat_eq_one_iff]; intro hd; have := Nat.le_of_dvd hm.1 hd; omega
      have e : ((m:ℚ))⁻¹ = 1 / m := by ring
      rw [e, padicNorm.div, this, padicNorm.one, div_one]
    have hlt : padicNorm p (((harmonic k).den : ℕ) : ℚ) < 1 := by
      rw [padicNorm.nat_lt_one_iff]; exact hd
    have e : harmonic k = ((harmonic k).num : ℚ) / (((harmonic k).den : ℕ) : ℚ) := (Rat.num_div_den _).symm
    rw [e, padicNorm.div, n1] at hle
    have hd0 : 0 < padicNorm p (((harmonic k).den : ℕ) : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (by exact_mod_cast (harmonic k).den_nz)))
    rw [div_le_one hd0] at hle
    exact absurd hlt (not_lt.2 hle)
  have n3 : padicNorm p (harmonic k) = 1 := by
    have e : harmonic k = ((harmonic k).num : ℚ) / (((harmonic k).den : ℕ) : ℚ) := (Rat.num_div_den _).symm
    rw [e, padicNorm.div, n1, n2, div_one]
  have hs := harm_split p N hp.pos
  rw [← hk] at hs
  set R := ∑ m ∈ (Icc 1 N).filter (fun m => ¬ p ∣ m), (m:ℚ)⁻¹ with hR
  have nR : padicNorm p R ≤ 1 := by
    refine padicNorm.sum_le' (fun m hm => ?_) zero_le_one
    rw [mem_filter] at hm
    have : padicNorm p ((m:ℚ)) = 1 := by rw [padicNorm.nat_eq_one_iff]; exact hm.2
    have e : ((m:ℚ))⁻¹ = 1 / m := by ring
    rw [e, padicNorm.div, this, padicNorm.one, div_one]
  have nH := norm_rat p (harmonic N) hc
  have e : (harmonic k) / (p:ℚ) = harmonic N - R := by rw [hs]; ring
  have n4 : padicNorm p ((harmonic k) / (p:ℚ)) = p := by
    rw [padicNorm.div, n3, padicNorm.padicNorm_p_of_prime]; simp
  have n5 : padicNorm p (harmonic N - R) ≤ 1 := (padicNorm.sub).trans (max_le nH nR)
  rw [← e, n4] at n5
  have : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  linarith

lemma den_dvd (N : ℕ) : (harmonic N).den ∣ Nat.lcmUpto N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [harmonic_succ]
    refine (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ?_ ?_)
    · refine ih.trans ?_
      unfold Nat.lcmUpto
      exact Finset.lcm_dvd fun b hb => Finset.dvd_lcm (by simp only [mem_Icc] at hb ⊢; omega)
    · have : (((N + 1 : ℕ) : ℚ)⁻¹).den = N + 1 := by rw [Rat.inv_natCast_den]; simp
      rw [this]
      unfold Nat.lcmUpto
      exact Finset.dvd_lcm (f := id) (by simp)

lemma den_up (N : ℕ) : Real.log (harmonic N).den ≤ Chebyshev.psi N := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  refine Real.log_le_log (by exact_mod_cast (harmonic N).den_pos) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero N)) (den_dvd N)

lemma den_low (K : ℕ) (hK : 1 ≤ K) : ∀ᶠ N : ℕ in atTop, Chebyshev.theta N - Chebyshev.theta ((N / K : ℕ):ℝ) ≤ Real.log (harmonic N).den := by
  set X : ℕ := ∑ k ∈ range K, (harmonic k).num.natAbs + 1 with hX
  filter_upwards [eventually_ge_atTop (K * (X + K + 1))] with N hN
  have hprod : ∏ p ∈ (Ioc (N / K) N).filter Nat.Prime, p ∣ (harmonic N).den := by
    refine Finset.prod_primes_dvd _ (fun p hp => (mem_filter.1 hp).2.prime) (fun p hp => ?_)
    rw [mem_filter, mem_Ioc] at hp
    have h1 : X + K + 1 ≤ N / K := by rw [Nat.le_div_iff_mul_le hK, mul_comm]; exact hN
    have h2 : N / p < K := by
      rw [Nat.div_lt_iff_lt_mul hp.2.pos]
      have := (Nat.div_lt_iff_lt_mul hK).1 hp.1.1
      rw [mul_comm]; exact this
    refine harm_den p N hp.2 hp.1.2 (by omega) ?_
    have h3 : (harmonic (N / p)).num.natAbs ≤ ∑ k ∈ range K, (harmonic k).num.natAbs := single_le_sum (f := fun k => (harmonic k).num.natAbs) (fun _ _ => Nat.zero_le _) (mem_range.2 h2)
    have h4 : (harmonic (N / p)).num ≤ ((harmonic (N / p)).num.natAbs : ℤ) := Int.le_natAbs
    generalize (harmonic (N / p)).num.natAbs = A at h3 h4
    generalize N / K = B at h1 hp
    have h5 : (A:ℤ) < p := by exact_mod_cast (by omega : A < p)
    linarith
  have hle : ((∏ p ∈ (Ioc (N / K) N).filter Nat.Prime, p : ℕ):ℝ) ≤ (harmonic N).den := by
    exact_mod_cast Nat.le_of_dvd (harmonic N).den_pos hprod
  have hpos : (0:ℝ) < ((∏ p ∈ (Ioc (N / K) N).filter Nat.Prime, p : ℕ):ℝ) := by
    have h0 : 0 < ∏ p ∈ (Ioc (N / K) N).filter Nat.Prime, p := prod_pos fun p hp => (mem_filter.1 hp).2.pos
    exact_mod_cast h0
  refine le_trans (le_of_eq ?_) (Real.log_le_log hpos hle)
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.1 hp).2.ne_zero)]
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hKN : N / K ≤ N := Nat.div_le_self _ _
  generalize N / K = B at hKN ⊢
  have : (Ioc 0 N).filter Nat.Prime = (Ioc 0 B).filter Nat.Prime ∪ (Ioc B N).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_or_gt p B with h | h
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨h, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, h2.trans hKN⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [this, sum_union, add_sub_cancel_left]
  rw [disjoint_left]; intro p h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega

theorem den_lim : Tendsto (fun N : ℕ => Real.log (harmonic N).den / N) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 4 / ε + 1 ≤ K := exists_nat_ge _
  have hKr : (1:ℝ) ≤ K := by have : 0 < 4 / ε := by positivity
                             linarith
  have hK1 : 1 ≤ K := by exact_mod_cast hKr
  have hdiv : Tendsto (fun N : ℕ => N / K) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have e1 := theta_lim.eventually (lt_mem_nhds (show 1 - ε/4 < (1:ℝ) by linarith))
  have e2 := (theta_lim.comp hdiv).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have e3 := psi_lim.eventually (gt_mem_nhds (show (1:ℝ) < 1 + ε by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and ((den_low K hK1).and (eventually_ge_atTop K)))))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  simp only [Function.comp] at h2
  have hB : (0:ℝ) < ((N / K : ℕ):ℝ) := by exact_mod_cast Nat.div_pos h5 (by omega)
  rw [div_lt_iff₀ hB] at h2
  rw [lt_div_iff₀ hNr] at h1
  rw [div_lt_iff₀ hNr] at h3
  have hB2 : ((N / K : ℕ):ℝ) ≤ ε / 4 * N := by
    refine (Nat.cast_div_le).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 4 ≤ ε * K := by
      have : 4 / ε ≤ (K:ℝ) := by linarith
      rw [div_le_iff₀ hε] at this; linarith
    nlinarith
  have h6 := den_up N
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : (1 - ε) < Real.log (harmonic N).den / N := by
      rw [lt_div_iff₀ hNr]
      have : 0 < ε * N := by positivity
      linarith
    linarith
  · have : Real.log (harmonic N).den / N < 1 + ε := by
      rw [div_lt_iff₀ hNr]; linarith
    linarith

end PNT

open Filter in
theorem OMA.solution : OMA.R_oeis_a091590_R1.H1 := by
  have hpow : Tendsto (fun n : ℕ => (10 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  unfold OMA.R_oeis_a091590_R1.H1
  simpa only [Function.comp_def, OMA.S_oeis_a091590.H, one_div,
    harmonic_eq_sum_Icc, Nat.cast_pow, Nat.cast_ofNat] using PNT.den_lim.comp hpow
