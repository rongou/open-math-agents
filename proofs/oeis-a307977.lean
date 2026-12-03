import OMAStatements.S_oeis_a307977

/-!
The prime-series logarithmic derivative has an isolated dominant simple pole.
The strict real-part estimate uses the coefficient at exponent one, which comes
from the prime 3. The normalized coefficients then tend to -1.

The linked Math Stack Exchange answer by reuns (2019) suggested dominant-pole
transfer conditional on verifying the nearest zero. The proof below establishes
that zero's uniqueness and simplicity and verifies the formal coefficient
identity. Two GPT-6.2-sol agents contributed, including the normalized limit
to ratio conversion.
-/

open OMA.S_oeis_a307977
open Filter Set
open scoped Topology
namespace A307977
def kernel (z : ℝ) (n : ℕ) : ℝ :=
  if (n+3).Prime then z ^ (n+1) else 0

noncomputable def sum (z : ℝ) := ∑' n, kernel z n

theorem kernel_summable {z : ℝ} (hz : ‖z‖ < 1) : Summable (kernel z) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖)
  intro n
  unfold kernel
  split_ifs
  · simp [norm_pow, pow_succ, mul_comm]
  · simp; positivity

theorem sum_cont : ContinuousOn sum (Set.Icc (0 : ℝ) (3/4)) := by
  unfold sum
  apply continuousOn_tsum (u := fun n => (3/4 : ℝ) ^ (n+1))
  · intro n
    unfold kernel
    split_ifs
    · exact (continuous_id.pow _).continuousOn
    · exact continuousOn_const
  · simpa [pow_succ, mul_comm] using
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ))
        (by norm_num : (3/4 : ℝ) < 1)).mul_left (3/4)
  · intro n z hz
    unfold kernel
    split_ifs
    · rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact pow_le_pow_left₀ hz.1 hz.2 _
    · simpa using pow_nonneg (by norm_num : 0 ≤ (3/4 : ℝ)) (n+1)

theorem sum_zero : sum 0 = 0 := by simp [sum, kernel]

theorem sum_threequarters : 1 < sum (3/4) := by
  have hs := (kernel_summable (z := 3/4) (by norm_num)).sum_le_tsum {0,2} (by
    intro n hn
    unfold kernel
    split_ifs <;> positivity)
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  norm_num [sum, Finset.sum_insert, kernel, hp3, hp5] at hs ⊢
  exact lt_of_lt_of_le (by norm_num) hs

theorem sum_strict : StrictMonoOn sum (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hkernel (z : ℝ) (hz : z ∈ Set.Ico 0 1) : Summable (kernel z) :=
    kernel_summable (by rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2)
  unfold sum
  apply Summable.tsum_lt_tsum (i := 0) _ _ (hkernel x hx) (hkernel y hy)
  · intro n
    unfold kernel
    split_ifs
    · exact pow_le_pow_left₀ hx.1 hxy.le _
    · exact le_rfl
  · have hp : Nat.Prime 3 := by decide
    simpa [kernel, hp] using hxy

theorem exists_root : ∃ r ∈ Set.Ioo (0 : ℝ) (3/4), sum r = 1 := by
  obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc (by norm_num) sum_cont
    (show (1 : ℝ) ∈ Set.Icc (sum 0) (sum (3/4)) by
      exact ⟨by simp [sum_zero], sum_threequarters.le⟩)
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hrs⟩
  · intro h
    rw [← h, sum_zero] at hrs
    norm_num at hrs
  · intro h
    rw [h] at hrs
    have := sum_threequarters
    linarith

end A307977

namespace A307977
theorem primeSeries_neg (z : ℝ) (hz : ‖z‖ < 1) :
    primeSeries (-z) = z^2 * (1 - sum z) := by
  have hs : Summable (fun n : ℕ => if n.Prime then (-z)^n else 0) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
    intro n
    split_ifs <;> simp [norm_pow]
  have hsplit := hs.sum_add_tsum_nat_add 3
  have ht : (fun n : ℕ => if (n+3).Prime then (-z)^(n+3) else 0) =
      (fun n : ℕ => -(z^2) * kernel z n) := by
    funext n
    unfold kernel
    split_ifs with hp
    · have ho : Odd (n+3) := hp.odd_of_ne_two (by omega)
      rw [ho.neg_pow]
      rw [show n+3 = n+1+2 by omega, pow_add]
      ring
    · simp
  unfold primeSeries sum
  rw [← hsplit, ht, (kernel_summable hz).tsum_mul_left]
  norm_num [Finset.sum_range_succ, Nat.prime_two]
  ring

theorem unique_negative : ∃ x ∈ Set.Ioo (-1 : ℝ) 0, primeSeries x = 0 ∧
    (∀ y ∈ Set.Ioo (-1 : ℝ) 0, primeSeries y = 0 → y = x) := by
  obtain ⟨r, hr, hsum⟩ := exists_root
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr.1]; linarith [hr.2]
  refine ⟨-r, ⟨by linarith [hr.2], neg_neg_of_pos hr.1⟩, ?_, ?_⟩
  · rw [primeSeries_neg _ hr', hsum, sub_self, mul_zero]
  · intro y hy h
    have hy' : ‖-y‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hy.2)]; linarith [hy.1]
    rw [← neg_neg y, primeSeries_neg _ hy'] at h
    have hsumy : sum (-y) = 1 := by
      rcases mul_eq_zero.mp h with hz | hz
      · exact False.elim ((pow_ne_zero _ (neg_ne_zero.mpr hy.2.ne)) hz)
      · linarith
    have he := sum_strict.injOn
      (show -y ∈ Set.Ico (0 : ℝ) 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (show r ∈ Set.Ico (0 : ℝ) 1 from ⟨hr.1.le, by linarith [hr.2]⟩) (hsumy.trans hsum.symm)
    linarith
end A307977

namespace A307977
theorem counting_eq (x : ℝ) (hx : ‖x‖ < 1) :
    (1-x) * countingSeries x = primeSeries x := by
  let f : ℕ → ℝ := fun n => (Nat.primeCounting n : ℝ) * x^n
  have hf : Summable f := by
    apply Summable.of_norm_bounded ((summable_pow_mul_geometric_of_norm_lt_one 1
      (r := ‖x‖) (by simpa using hx)).add
        (summable_geometric_of_lt_one (norm_nonneg x) hx))
    intro n
    dsimp [f]
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (Nat.primeCounting n : ℝ))]
    have hn : (Nat.primeCounting n : ℝ) ≤ (n : ℝ)+1 := by
      exact_mod_cast (Nat.count_le Nat.Prime (n := n+1))
    simpa [Pi.add_apply, add_mul] using mul_le_mul_of_nonneg_right hn (pow_nonneg (abs_nonneg x) n)
  have hfx : Summable (fun n => x * f n) := hf.mul_left x
  have hpos : Summable (fun n : ℕ => f (n+1)) := (summable_nat_add_iff 1).2 hf
  have hterm (n : ℕ) : f (n+1) - x*f n = if (n+1).Prime then x^(n+1) else 0 := by
    have hr : Nat.primeCounting (n+1) = Nat.primeCounting n + if (n+1).Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime (n+1)
    dsimp [f]
    rw [hr]
    split_ifs <;> push_cast <;> rw [pow_succ] <;> ring
  have h0 : f 0 = 0 := by
    have hpi : Nat.primeCounting 0 = 0 := by decide
    simp [f,hpi]
  have hg0 : ¬ Nat.Prime 0 := by decide
  have hg : Summable (fun n : ℕ => if n.Prime then x^n else 0) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx)
    intro n
    split_ifs <;> simp [norm_pow]
  have hd : ∑' n : ℕ, (f (n+1) - x*f n) = primeSeries x := by
    simp_rw [hterm]
    simpa [Finset.sum_range_one, hg0, primeSeries] using hg.sum_add_tsum_nat_add 1
  rw [hpos.tsum_sub hfx, hf.tsum_mul_left] at hd
  have hh : ∑' n, f (n+1) = ∑' n, f n := by
    simpa [Finset.sum_range_one, h0] using hf.sum_add_tsum_nat_add 1
  rw [hh] at hd
  change (1-x) * (∑' n, f n) = primeSeries x
  linarith
end A307977

namespace A307977
def kernelC (z : ℂ) (n : ℕ) : ℂ :=
  if (n+3).Prime then z^(n+1) else 0

noncomputable def sumC (z : ℂ) := ∑' n, kernelC z n

theorem kernelC_summable {z : ℂ} (hz : ‖z‖ < 1) : Summable (kernelC z) := by
  apply Summable.of_norm_bounded (kernel_summable (z := ‖z‖) (by simpa using hz))
  intro n
  simp [kernelC, kernel, apply_ite norm, norm_pow]

theorem sumC_real {z : ℝ} (hz : ‖z‖ < 1) : sumC (z : ℂ) = (sum z : ℂ) := by
  rw [sum, sumC]
  change _ = Complex.ofRealCLM (∑' n, kernel z n)
  rw [Complex.ofRealCLM.map_tsum (kernel_summable hz)]
  congr 1
  funext n
  simp [Complex.ofRealCLM_apply, kernelC, kernel, apply_ite Complex.ofReal]

theorem sumC_unique {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (hroot : sum r = 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) (he : sumC z = 1) : z = (r : ℂ) := by
  have hzn : ‖z‖ < 1 := hz.trans_lt hr.2
  have hs : Summable (fun n => (kernelC z n).re) :=
    Complex.reCLM.summable (kernelC_summable hzn)
  have hrn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2
  have heq : (∑' n, (kernelC z n).re) = 1 := by
    calc
      _ = (sumC z).re := (Complex.reCLM.map_tsum (kernelC_summable hzn)).symm
      _ = 1 := by rw [he]; simp
  have hle (n : ℕ) : (kernelC z n).re ≤ kernel r n := by
    unfold kernelC kernel
    split_ifs
    · exact (Complex.re_le_norm _).trans (by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hz _)
    · simp
  have h3 : Nat.Prime 3 := by decide
  have hre : z.re = r := by
    by_contra! h
    have hlt : z.re < r := lt_of_le_of_ne ((Complex.re_le_norm z).trans hz) h
    have hh := Summable.tsum_lt_tsum (i := 0) hle
      (by simpa [kernelC, kernel, h3] using hlt) hs (kernel_summable hrn)
    rw [heq, ← sum, hroot] at hh
    exact (lt_irrefl _ hh)
  have hi : z.im = 0 := by
    have hsq : z.re^2 + z.im^2 ≤ r^2 := by
      simp only [pow_two z.re, pow_two z.im]
      rw [← Complex.normSq_apply, ← Complex.sq_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hz _
    rw [hre] at hsq
    nlinarith
  exact Complex.ext (by simpa using hre) (by simpa using hi)

end A307977

namespace A307977

/-- The single pole of the logarithmic derivative gives normalized limit (-1). -/
def H1 : Prop := ∀ r ∈ Set.Ioo (0 : ℝ) (3/4), sum r = 1 →
  Tendsto (fun n : ℕ => (a n : ℝ) * (-r)^(n+1)) atTop (nhds (-1))

theorem ratio_of_normalized {x : ℝ}
    (h : Tendsto (fun n : ℕ => (a n : ℝ) * x^(n+1)) atTop (nhds (-1)))
    (hx : x ≠ 0) : Tendsto (fun n : ℕ => (a n : ℝ) / (a (n+1) : ℝ)) atTop (nhds x) := by
  have hn := h.comp (tendsto_add_atTop_nat 1)
  have hd := (h.div hn (by norm_num)).const_mul x
  convert hd using 1
  · funext n
    change _ = x * ((a n : ℝ) * x^(n+1) / ((a (n+1) : ℝ) * x^(n+1+1)))
    rw [pow_succ x (n+1)]
    by_cases ha : a (n+1) = 0
    · simp [ha]
    · field_simp [hx, pow_ne_zero _ hx, Int.cast_ne_zero.mpr ha]
  · simp

end A307977

namespace A307977
open scoped NNReal
open FormalMultilinearSeries
noncomputable def shiftedC (z : ℂ) : ℂ := 1 - sumC (-z)

theorem sumC_hasDerivAt {R : ℝ} (hR : 0 < R) (hR' : R < 1) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt sumC (∑' n : ℕ, if (n+3).Prime then (n+1 : ℂ) * z^n else 0) z := by
  have hRS := summable_geometric_of_lt_one hR.le hR'
  have hdS := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R)
    (by rwa [Real.norm_of_nonneg hR.le])
  unfold sumC
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => kernelC z n)
    (g' := fun n z => if (n+3).Prime then (n+1 : ℂ) * z^n else 0)
    (u := fun n : ℕ => (n+1 : ℝ) * R^n) (t := Metric.ball (0 : ℂ) R)
    (y₀ := 0) (by
      simpa [Pi.add_apply, add_mul] using hdS.add hRS) Metric.isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_
    (by simpa [Metric.mem_ball] using hR) (kernelC_summable (z := 0) (by simp))
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  · intro n y hy
    unfold kernelC
    split_ifs
    · simpa [Nat.cast_add] using (hasDerivAt_pow (n+1) y)
    · exact hasDerivAt_const y 0
  · intro n y hy
    split_ifs
    · rw [norm_mul, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast, norm_pow]
      have hy' : ‖y‖ ≤ R := (show ‖y‖ < R by simpa [Metric.mem_ball, dist_zero_right] using hy).le
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' n) (by positivity : 0 ≤ (n+1 : ℝ))
    · simpa using mul_nonneg (by positivity : 0 ≤ (n+1 : ℝ)) (pow_nonneg hR.le n)

theorem sumC_analytic {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ sumC z := by
  have hd : DifferentiableOn ℂ sumC (Metric.ball 0 1) := by
    intro y hy
    have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    obtain ⟨R, hR, hR'⟩ := exists_between hy'
    exact (sumC_hasDerivAt ((norm_nonneg _).trans_lt hR) hR' hR).differentiableAt.differentiableWithinAt
  exact (hd.analyticOnNhd Metric.isOpen_ball) z (by simpa [Metric.mem_ball, dist_zero_right] using hz)

theorem shiftedC_analytic {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ shiftedC z := by
  apply analyticAt_const.sub
  exact (sumC_analytic (z := -z) (by simpa using hz)).comp (analyticAt_id.neg)

theorem shiftedC_simple {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : deriv shiftedC (-(r : ℂ)) ≠ 0 := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr.2
  have hRC : ‖(r : ℂ)‖ < R := by simpa [Complex.norm_real, abs_of_pos hr.1] using hR
  have hd := sumC_hasDerivAt (hr.1.trans hR) hR' hRC
  let v : ℂ := ∑' n : ℕ, if (n+3).Prime then (n+1 : ℂ) * (r : ℂ)^n else 0
  have hdNeg : HasDerivAt (fun z : ℂ => sumC (-z)) (v * (-1)) (-(r : ℂ)) := by
    have hi : HasDerivAt (fun z : ℂ => -z) (-1) (-(r : ℂ)) := (hasDerivAt_id _).neg
    have hc : HasDerivAt sumC v ((fun z : ℂ => -z) (-(r : ℂ))) := by simpa [v] using hd
    exact hc.comp (-(r : ℂ)) hi
  have hder : deriv shiftedC (-(r : ℂ)) = v := by
    unfold shiftedC
    rw [deriv_const_sub, hdNeg.deriv]
    ring
  rw [hder]
  dsimp only [v]
  have hrpos : 0 < r := hr.1
  have hr0 : 0 ≤ r := hr.1.le
  have hr1 : r < 1 := hr.2
  let u : ℕ → ℝ := fun n => if (n+3).Prime then (n+1 : ℝ)*r^n else 0
  have hsum : Summable u := by
    have hg := summable_geometric_of_lt_one hr.1.le hr.2
    have hd := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2)
    apply (hd.add hg).of_nonneg_of_le
    · intro n
      unfold u
      split_ifs <;> positivity
    · intro n
      unfold u
      split_ifs
      · simp [add_mul]
      · simp; positivity
  have hp3 : Nat.Prime 3 := by decide
  have hh := hsum.sum_le_tsum {0} (by intro n hn; dsimp [u]; split_ifs <;> positivity)
  simp [u, hp3] at hh
  have he : (∑' n : ℕ, if (n+3).Prime then (n+1 : ℂ) * (r : ℂ)^n else 0) =
      Complex.ofRealCLM (∑' n, u n) := by
    rw [Complex.ofRealCLM.map_tsum hsum]
    congr 1
    funext n
    simp [u, apply_ite Complex.ofReal]
  rw [he, Complex.ofRealCLM_apply]
  exact Complex.ofReal_ne_zero.mpr (by linarith)
end A307977

namespace A307977
theorem shiftedC_root {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (hroot : sum r = 1) :
    shiftedC (-(r : ℂ)) = 0 := by
  have hnr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2
  simp [shiftedC, sumC_real hnr, hroot]

theorem shiftedC_unique {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (hroot : sum r = 1) {z : ℂ}
    (hz : ‖z‖ ≤ r) (he : shiftedC z = 0) : z = -(r : ℂ) := by
  have hh : sumC (-z) = 1 := (sub_eq_zero.mp he).symm
  have hh' := sumC_unique hr hroot (show ‖-z‖ ≤ r by simpa using hz) hh
  simpa using congrArg Neg.neg hh'

theorem dslope_factor {f : ℂ → ℂ} {x : ℂ} (hx : f x = 0) (z : ℂ) :
    f z = (z-x) * dslope f x z := by
  by_cases hz : z = x
  · simp [hz, hx]
  · rw [dslope_of_ne _ hz, slope, hx, vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

theorem dslope_analytic {f : ℂ → ℂ} {x z : ℂ} (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (dslope f x) z := by
  by_cases hz : z = x
  · subst z
    obtain ⟨p, hp⟩ := h
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · apply ((h.fun_sub (analyticAt_const (v := f x))).fun_div (analyticAt_id.fun_sub (analyticAt_const (v := x))) (sub_ne_zero.mpr hz)).congr
    filter_upwards [eventually_ne_nhds hz] with y hy
    simp [dslope_of_ne _ hy, slope, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem analytic_log_deriv_remainder {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (hroot : sum r = 1) :
    ∃ R : ℝ, r < R ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) ∧
    (∀ᶠ z in nhds (0 : ℂ), deriv shiftedC z / shiftedC z =
        (z + (r : ℂ))⁻¹ + F z) := by
  let x : ℂ := -(r : ℂ)
  let H := dslope shiftedC x
  have hfac (z : ℂ) : shiftedC z = (z-x)*H z :=
    dslope_factor (shiftedC_root hr hroot) z
  have han {z : ℂ} (hz : ‖z‖ ≤ r) : AnalyticAt ℂ H z :=
    dslope_analytic (shiftedC_analytic (hz.trans_lt hr.2))
  have hne {z : ℂ} (hz : ‖z‖ ≤ r) : H z ≠ 0 := by
    intro h
    have hs : shiftedC z = 0 := by rw [hfac, h, mul_zero]
    have e := shiftedC_unique hr hroot hz hs
    subst z
    exact shiftedC_simple hr (by simpa [H,x,dslope] using h)
  let U := {z : ℂ | AnalyticAt ℂ H z ∧ H z ≠ 0}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact Filter.inter_mem ((isOpen_analyticAt ℂ H).mem_nhds hz.1) (hz.1.continuousAt.eventually_ne hz.2)
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ U := by
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact ⟨han hz', hne hz'⟩
  obtain ⟨ε, hε, hsub'⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hU hsub
  rw [thickening_closedBall hε hr.1.le, add_comm ε r] at hsub'
  refine ⟨r+ε, by linarith, fun z => deriv H z / H z, ?_, ?_⟩
  · intro z hz
    obtain ⟨ha,hz'⟩ := hsub' hz
    exact (ha.deriv.div ha hz').differentiableAt.differentiableWithinAt
  · have hx : (0 : ℂ) ≠ x := by simp [x, hr.1.ne']
    have hb : Metric.ball (0 : ℂ) (r+ε) ∈ nhds (0 : ℂ) :=
      Metric.ball_mem_nhds _ (by linarith [hr.1])
    filter_upwards [hb, eventually_ne_nhds hx] with z hz hzx
    obtain ⟨ha,hz'⟩ := hsub' hz
    have hprod : deriv shiftedC z = H z + (z-x)*deriv H z := by
      have hd := (((hasDerivAt_id z).sub_const x).fun_mul ha.differentiableAt.hasDerivAt).deriv
      simpa [funext hfac] using hd
    rw [hprod, hfac]
    rw [show z+(r:ℂ) = z-x by simp [x]]
    field_simp [hz', sub_ne_zero.mpr hzx]

end A307977


namespace A307977
open scoped NNReal ENNReal
open FormalMultilinearSeries PowerSeries

def sc (n : ℕ) : ℂ := if (n+2).Prime then 1 else 0

theorem shiftedC_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    shiftedC z = ∑' n, sc n * z^n := by
  have hs : Summable (fun n => sc n * z^n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
    intro n
    unfold sc
    split_ifs <;> simp [norm_pow]
  have ht (n : ℕ) : sc (n+1) * z^(n+1) = -kernelC (-z) n := by
    unfold sc kernelC
    have hn : n+1+2 = n+3 := by omega
    rw [hn]
    split_ifs with hp
    · have ho : Odd (n+1) := by
        have h := hp.odd_of_ne_two (by omega)
        rw [show n+3=n+1+2 by omega, Nat.odd_add] at h
        exact h.mpr (by decide)
      rw [ho.neg_pow]
      simp
    · simp
  have h := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  have hsc : sc 0 = 1 := by norm_num [sc, Nat.prime_two]
  rw [hsc] at h
  change 1 - sumC (-z) = _
  rw [← h]
  simp_rw [ht, tsum_neg, sumC, sub_eq_add_neg]

theorem absSummable_sc (z : ℂ) (hz : ‖z‖ < 1) :
    Summable fun n => ‖sc n * z^n‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  unfold sc
  split_ifs <;> simp [norm_pow]

theorem coeff_prod_hasSum {c d : ℕ → ℂ} {z u v : ℂ}
    (hc : HasSum (fun n => c n * z^n) u)
    (hd : HasSum (fun n => d n * z^n) v)
    (hcn : Summable (fun n => ‖c n * z^n‖))
    (hdn : Summable (fun n => ‖d n * z^n‖)) :
    HasSum (fun n => (∑ w ∈ Finset.HasAntidiagonal.antidiagonal n, c w.1 * d w.2) * z^n) (u*v) := by
  let f : ℕ → ℂ := fun n => c n * z^n
  let g : ℕ → ℂ := fun n => d n * z^n
  have hn : Summable (fun w : ℕ × ℕ => ‖f w.1 * g w.2‖) := hcn.mul_norm hdn
  have hs : Summable (fun n => ∑ w ∈ Finset.HasAntidiagonal.antidiagonal n, f w.1 * g w.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hn.of_norm
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hcn hdn
  rw [hc.tsum_eq, hd.tsum_eq] at he
  have hsum : HasSum (fun n => ∑ w ∈ Finset.HasAntidiagonal.antidiagonal n, f w.1 * g w.2) (u*v) :=
    he.symm ▸ hs.hasSum
  have hterm (n : ℕ) : (∑ w ∈ Finset.HasAntidiagonal.antidiagonal n, c w.1 * d w.2) * z^n =
      ∑ w ∈ Finset.HasAntidiagonal.antidiagonal n, f w.1 * g w.2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hw, pow_add]
    dsimp [f,g]
    ring
  simpa only [hterm] using hsum

end A307977

namespace A307977
open scoped NNReal ENNReal
open FormalMultilinearSeries PowerSeries

theorem shiftedC_deriv {z : ℂ} (hz : ‖z‖ < 1) :
    deriv shiftedC z = ∑' n : ℕ, (n+1 : ℂ) * sc (n+1) * z^n := by
  obtain ⟨R,hR,hR'⟩ := exists_between hz
  have hRz : ‖-z‖ < R := by simpa using hR
  have hd := sumC_hasDerivAt ((norm_nonneg _).trans_lt hR) hR' hRz
  have hi : HasDerivAt (fun z : ℂ => -z) (-1) z := (hasDerivAt_id _).neg
  have hdNeg := hd.comp z hi
  have he : deriv (fun z : ℂ => sumC (-z)) z = _ := hdNeg.deriv
  unfold shiftedC
  rw [deriv_const_sub, he, mul_neg_one, neg_neg]
  congr 1
  funext n
  unfold sc
  rw [show n+1+2=n+3 by omega]
  split_ifs with hp
  · have hn : Even n := by
      have h := hp.odd_of_ne_two (by omega)
      rw [show n+3=n+1+2 by omega, Nat.odd_add] at h
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (h.mpr (by decide)))
    rw [hn.neg_pow]
    simp
  · simp

theorem absSummable_derivSC (z : ℂ) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(n+1 : ℂ) * sc (n+1) * z^n‖ := by
  have hNonneg : 0 ≤ ‖z‖ := norm_nonneg z
  have hg := summable_geometric_of_lt_one hNonneg hz
  have hd := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖z‖) (by simpa using hz)
  apply (hd.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) _
  intro n
  unfold sc
  split_ifs
  · rw [mul_one, norm_mul, norm_pow, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
    push_cast
    simp [add_mul]
  · simp
    positivity

theorem hseries_of_absSummable {c : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ᶠ z in nhds (0 : ℂ), HasSum (fun n => c n * z^n) (f z)) :
    HasFPowerSeriesAt f (ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  simpa [coeff_ofScalars, smul_eq_mul, mul_comm] using h

theorem hasSum_tsum_of_summable_norm {c : ℕ → ℂ} {z : ℂ} (h : Summable fun n => ‖c n * z^n‖) :
    HasSum (fun n => c n * z^n) (∑' n, c n * z^n) :=
  h.of_norm.hasSum

end A307977

namespace A307977
open scoped NNReal ENNReal
open FormalMultilinearSeries PowerSeries

theorem pole_series {x z : ℂ} (hx : x ≠ 0) (hz : ‖z‖ < ‖x‖) :
    HasSum (fun n : ℕ => -(x⁻¹)^(n+1) * z^n) (z-x)⁻¹ ∧
      Summable (fun n : ℕ => ‖-(x⁻¹)^(n+1) * z^n‖) := by
  have hratio : ‖x⁻¹ * z‖ < 1 := by
    rw [norm_mul, norm_inv, inv_mul_eq_div]
    exact (div_lt_one (norm_pos_iff.mpr hx)).mpr hz
  have hseq (n : ℕ) : -(x⁻¹)^(n+1) * z^n = -x⁻¹ * (x⁻¹*z)^n := by
    rw [mul_pow, pow_succ]
    ring
  have hvalue : -x⁻¹ * (1-x⁻¹*z)⁻¹ = (z-x)⁻¹ := by
    have hxz : z ≠ x := fun h => by subst z; exact (lt_irrefl _ hz)
    have hg : 1-x⁻¹*z ≠ 0 := by
      intro h
      apply hxz
      have he := congrArg (x * ·) (sub_eq_zero.mp h)
      simpa [← mul_assoc, mul_inv_cancel₀ hx] using he.symm
    field_simp [hx, hg, sub_ne_zero.mpr hxz]
    ring
  refine ⟨?_,?_⟩
  · simpa only [hseq,hvalue] using (hasSum_geometric_of_norm_lt_one hratio).mul_left (-x⁻¹)
  · simp only [hseq, norm_mul, norm_pow]
    simpa only [norm_mul] using (summable_geometric_of_lt_one (norm_nonneg _) hratio).mul_left ‖-x⁻¹‖

theorem coeff_pole_add {p : FormalMultilinearSeries ℂ ℂ ℂ} {F : ℂ → ℂ} {R : ℝ≥0} {x : ℂ}
    (hx : x ≠ 0) (hp : HasFPowerSeriesOnBall F p 0 R) (hR : ‖x‖ < (R : ℝ)) :
    ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n => (-(x⁻¹)^(n+1) + p.coeff n) * z^n) ((z-x)⁻¹ + F z) ∧
        Summable (fun n => ‖(-(x⁻¹)^(n+1) + p.coeff n) * z^n‖) := by
  have hN : Metric.ball (0 : ℂ) ‖x‖ ∈ nhds (0 : ℂ) :=
    Metric.ball_mem_nhds _ (norm_pos_iff.mpr hx)
  filter_upwards [hN] with z hz
  have hzx : ‖z‖ < ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hZR : z ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    exact_mod_cast hzx.trans hR
  have hpz : HasSum (fun n => p.coeff n * z^n) (F z) := by
    simpa [apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hp.hasSum hZR
  have hpn : Summable (fun n => ‖p.coeff n * z^n‖) := by
    have hle : (‖z‖₊ : ℝ≥0∞) < (R : ℝ≥0∞) := by exact_mod_cast hzx.trans hR
    simpa [norm_mul, norm_pow, norm_apply_eq_norm_coef] using
      p.summable_norm_mul_pow (hle.trans_le hp.r_le)
  refine ⟨?_,?_⟩
  · simpa [add_mul] using (pole_series hx hzx).1.add hpz
  · apply ((pole_series hx hzx).2.add hpn).of_nonneg_of_le (fun _ => norm_nonneg _) _
    intro n
    rw [add_mul]
    exact norm_add_le _ _

end A307977

namespace A307977
open scoped NNReal ENNReal
open FormalMultilinearSeries

theorem formal_log_coeffs {x : ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {F : ℂ → ℂ} {R : ℝ≥0}
    (hx : x ≠ 0) (hp : HasFPowerSeriesOnBall F p 0 R) (hR : ‖x‖ < (R : ℝ))
    (hlog : ∀ᶠ z in nhds (0 : ℂ), deriv shiftedC z / shiftedC z = (z-x)⁻¹ + F z) :
    ∀ n : ℕ, (a n : ℂ) = -(x⁻¹)^(n+1) + p.coeff n := by
  let A := PowerSeries.map (Int.castRingHom ℂ) shifted
  let D := PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.derivative ℤ shifted)
  let C := PowerSeries.mk fun n => -(x⁻¹)^(n+1) + p.coeff n
  have hA (n : ℕ) : PowerSeries.coeff n A = sc n := by
    simp only [A, PowerSeries.coeff_map, shifted, PowerSeries.coeff_mk]
    unfold sc
    split_ifs <;> simp
  have hD (n : ℕ) : PowerSeries.coeff n D = (n+1 : ℂ) * sc (n+1) := by
    simp [D, PowerSeries.coeff_derivative, PowerSeries.coeff_map, shifted, sc, mul_comm]
  have hC (n : ℕ) : PowerSeries.coeff n C = -(x⁻¹)^(n+1) + p.coeff n :=
    PowerSeries.coeff_mk n _
  have h0 : shiftedC 0 ≠ 0 := by simp [shiftedC, sumC, kernelC]
  have hcont : ContinuousAt shiftedC (0 : ℂ) := (shiftedC_analytic (by simp)).continuousAt
  have hB : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ zero_lt_one
  have hAC : HasFPowerSeriesAt (deriv shiftedC)
      (ofScalars ℂ fun n => PowerSeries.coeff n (A*C)) 0 := by
    apply hseries_of_absSummable
    filter_upwards [hB, hlog, coeff_pole_add hx hp hR, hcont.eventually_ne h0] with z hz hl ⟨hc,hcn⟩ hn
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have han := absSummable_sc z hz'
    have ha := hasSum_tsum_of_summable_norm han
    rw [← shiftedC_tsum hz'] at ha
    have hprod := coeff_prod_hasSum ha hc han hcn
    have he : shiftedC z * ((z-x)⁻¹ + F z) = deriv shiftedC z := by
      rw [← hl]
      field_simp [hn]
    simpa only [PowerSeries.coeff_mul,hA,hC,he] using hprod
  have hDer : HasFPowerSeriesAt (deriv shiftedC)
      (ofScalars ℂ fun n => PowerSeries.coeff n D) 0 := by
    apply hseries_of_absSummable
    filter_upwards [hB] with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    simp only [hD, shiftedC_deriv hz']
    exact hasSum_tsum_of_summable_norm (absSummable_derivSC z hz')
  have hm : A*C = D := by
    have he := hAC.eq_formalMultilinearSeries hDer
    exact PowerSeries.ext (fun n => congrFun (ofScalars_series_injective ℂ ℂ he) n)
  have hi : shifted * PowerSeries.invOfUnit shifted 1 = 1 :=
    PowerSeries.mul_invOfUnit shifted 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      norm_num [shifted,Nat.prime_two])
  have hI : A * PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit shifted 1) = 1 := by
    rw [← map_mul, hi, map_one]
  have hA' : C = PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.derivative ℤ shifted * PowerSeries.invOfUnit shifted 1) := by
    rw [map_mul]
    calc
      C = (A*C) * PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit shifted 1) := by
        rw [mul_comm A C, mul_assoc, hI, mul_one]
      _ = _ := by rw [hm]
  intro n
  have he := congrArg (PowerSeries.coeff n) hA'.symm
  rw [PowerSeries.coeff_map, hC] at he
  change (Int.castRingHom ℂ) (a n) = _ at he
  exact he

end A307977

namespace A307977
open scoped NNReal ENNReal
open FormalMultilinearSeries

theorem normalized : H1 := by
  intro r hr hroot
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨R,hR,F,hF,hlog⟩ := analytic_log_deriv_remainder hr' hroot
  let R' : ℝ≥0 := ⟨(r+R)/2, by linarith [hr.1]⟩
  have hmid : r < (R' : ℝ) := by change _ < (r+R)/2; linarith
  have hlt : (R' : ℝ) < R := by change (r+R)/2 < _; linarith
  have hR' : 0 < R' := hr.1.trans hmid
  have hF' : DifferentiableOn ℂ F (Metric.closedBall 0 (R' : ℝ)) :=
    hF.mono (Metric.closedBall_subset_ball hlt)
  let p := cauchyPowerSeries F 0 (R' : ℝ)
  have hp : HasFPowerSeriesOnBall F p 0 R' := hF'.hasFPowerSeriesOnBall hR'
  let x : ℂ := -(r : ℂ)
  have hx : x ≠ 0 := by simp [x, hr.1.ne']
  have hnormx : ‖x‖ = r := by simp [x, Complex.norm_real, abs_of_pos hr.1]
  have hNR : ‖x‖ < (R' : ℝ) := hnormx ▸ hmid
  have hlog' : ∀ᶠ z in nhds (0 : ℂ), deriv shiftedC z / shiftedC z = (z-x)⁻¹ + F z := by
    simpa [x] using hlog
  have hcoeff := formal_log_coeffs hx hp hNR hlog'
  have hb : (‖x‖₊ : ℝ≥0∞) < (R' : ℝ≥0∞) := by exact_mod_cast hNR
  have hsum : Summable (fun n => ‖p.coeff n * x^n‖) := by
    simpa [norm_mul,norm_pow,norm_apply_eq_norm_coef] using
      p.summable_norm_mul_pow (hb.trans_le hp.r_le)
  have hz : Tendsto (fun n => p.coeff n * x^n) atTop (nhds 0) :=
    hsum.of_norm.tendsto_atTop_zero
  have hcx : Tendsto (fun n : ℕ => (a n : ℂ) * x^(n+1)) atTop (nhds (-1)) := by
    have h := (hz.mul_const x).const_add (-1 : ℂ)
    simp only [zero_mul, add_zero] at h
    apply h.congr
    intro n
    rw [hcoeff, add_mul, pow_succ x n, ← mul_assoc (p.coeff n), neg_mul]
    rw [← pow_succ x n, ← mul_pow, inv_mul_cancel₀ hx, one_pow]
  have hrx := (Complex.continuous_re.tendsto (-1 : ℂ)).comp hcx
  change Tendsto (fun n : ℕ => (a n : ℝ) * (-r)^(n+1)) atTop (nhds (-1))
  convert hrx using 1
  · funext n
    change _ = ((a n : ℂ) * x^(n+1)).re
    rw [show x = ((-r : ℝ) : ℂ) by simp [x]]
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp


theorem full : ∃ x ∈ Set.Ioo (-1 : ℝ) 0, primeSeries x = 0 ∧
    (∀ y ∈ Set.Ioo (-1 : ℝ) 0, primeSeries y = 0 → y = x) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n+1) : ℝ)) Filter.atTop (nhds x) ∧
    countingSeries x = 0 := by
  obtain ⟨r,hr,hs⟩ := exists_root
  obtain ⟨x,hx,hfx,huniq⟩ := unique_negative
  have hrr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1.le]; linarith [hr.2]
  have hrx : -r = x := huniq _ ⟨by linarith [hr.2], neg_neg_of_pos hr.1⟩ (by
    rw [primeSeries_neg _ hrr, hs]
    ring)
  subst x
  have hxnorm : ‖-r‖ < 1 := by simpa using hrr
  refine ⟨-r,hx,hfx,huniq,ratio_of_normalized (normalized r hr hs) (neg_ne_zero.mpr hr.1.ne'),?_⟩
  have hh := counting_eq (-r) hxnorm
  rw [hfx] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by linarith [hr.1])

end A307977


theorem OMA.solution : type_of% @OMA.S_oeis_a307977.main := A307977.full
