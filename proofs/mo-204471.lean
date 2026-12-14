import OMAStatements.S_mo_204471
import Mathlib
-- Credit: @pankajarm

open Real Set Filter Topology OMA.S_mo_204471 BoundedContinuousFunction

namespace OMA.X204471

theorem T_pos : 0 < T := by unfold T; positivity

instance factT : Fact (0 < T) := ⟨T_pos⟩

theorem cir_dist_le (t u : ℝ) : dist (t : AddCircle T) (u : AddCircle T) ≤ dist t u := by
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem cir_dist_eq (t u : ℝ) : ∃ k : ℤ, dist (t : AddCircle T) (u : AddCircle T) = |t - k * T - u| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  exact ⟨round (T⁻¹ * (t - u)), by ring_nf⟩

theorem cir_norm_le (a : AddCircle T) : ‖a‖ ≤ T / 2 := by
  have := AddCircle.norm_le_half_period (p := T) (x := a) T_pos.ne'
  rwa [abs_of_pos T_pos] at this

theorem lift_lip {n : ℕ} {w : ℝ → V n} {r : ℝ} (hp : Function.Periodic w T)
    (hl : ∀ t u, dist (w t) (w u) ≤ r * dist t u) (a b : AddCircle T) :
    dist (hp.lift a) (hp.lift b) ≤ r * dist a b := by
  induction a using QuotientAddGroup.induction_on with
  | H t =>
  induction b using QuotientAddGroup.induction_on with
  | H u =>
  obtain ⟨k, hk⟩ := cir_dist_eq t u
  have e1 : hp.lift (t : AddCircle T) = w t := rfl
  have e2 : hp.lift (u : AddCircle T) = w u := rfl
  have : (QuotientAddGroup.mk t : AddCircle T) = (t : AddCircle T) := rfl
  rw [this, hk, e1]
  have h3 : w t = w (t - k * T) := by
    have := hp.sub_zsmul_eq k (x := t)
    rw [zsmul_eq_mul] at this; exact this.symm
  rw [h3]
  have := hl (t - k * T) u
  rwa [Real.dist_eq] at this

theorem cont_of_lip {α : Type*} [PseudoMetricSpace α] {n : ℕ} {F : α → V n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a b, dist (F a) (F b) ≤ r * dist a b) : Continuous F := by
  apply LipschitzWith.continuous (K := r.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro a b; rw [Real.coe_toNNReal _ hr]; exact h a b


def Aset (n : ℕ) (r R : ℝ) : Set (AddCircle T →ᵇ V n) :=
  {f | (∀ a b, dist (f a) (f b) ≤ r * dist a b) ∧ ‖f 0‖ ≤ R}

theorem Aset_compact (n : ℕ) (r R : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) : IsCompact (Aset n r R) := by
  apply BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 (R + T))
    (isCompact_closedBall _ _)
  · have : Aset n r R = (⋂ a, ⋂ b, {f : AddCircle T →ᵇ V n | dist (f a) (f b) ≤ r * dist a b}) ∩
        {f | ‖f 0‖ ≤ R} := by
      ext f; simp [Aset]
    rw [this]
    apply IsClosed.inter
    · apply isClosed_iInter; intro a; apply isClosed_iInter; intro b
      apply isClosed_le
      · exact (continuous_eval_const a).dist
          (continuous_eval_const b)
      · exact continuous_const
    · exact isClosed_le (continuous_eval_const 0).norm continuous_const
  · intro f a hf
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hf.1 a 0
    have h2 : dist a 0 ≤ T / 2 := by rw [dist_zero_right]; exact cir_norm_le a
    have h3 : ‖f a‖ ≤ ‖f 0‖ + dist (f a) (f 0) := by
      have := norm_sub_norm_le (f a) (f 0); rw [dist_eq_norm]; linarith
    have := T_pos
    nlinarith [hf.2, dist_nonneg (x := a) (y := 0)]
  · apply Metric.equicontinuous_of_continuity_modulus (fun d => r * d)
    · have : Tendsto (fun d : ℝ => r * d) (𝓝 0) (𝓝 (r * 0)) := tendsto_id.const_mul r
      simpa using this
    · intro a b f; exact f.2.1 a b

noncomputable def J {n : ℕ} (x : ℝ → V n) (f : AddCircle T →ᵇ V n) : ℝ :=
  ∫ t in (0 : ℝ)..T, dist (x t) (f (t : AddCircle T)) ^ 2

theorem J_cont_integrand {n : ℕ} {x : ℝ → V n} (hx : Continuous x) (f : AddCircle T →ᵇ V n) :
    Continuous (fun t : ℝ => dist (x t) (f (t : AddCircle T)) ^ 2) := by
  have : Continuous (fun t : ℝ => f (t : AddCircle T)) :=
    f.continuous.comp (AddCircle.continuous_mk' T)
  exact (hx.dist this).pow 2

theorem sq_diff_le (a b d M : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 2 * M) (hb : b ≤ 2 * M)
    (hab : |a - b| ≤ d) : |a ^ 2 - b ^ 2| ≤ 4 * M * d := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ a + b)]
  have : 0 ≤ d := (abs_nonneg _).trans hab
  nlinarith [abs_nonneg (a - b)]

theorem J_lip {n : ℕ} {x : ℝ → V n} (hx : Continuous x) (M : ℝ)
    (hxM : ∀ t, ‖x t‖ ≤ M) (f g : AddCircle T →ᵇ V n) (hf : ∀ a, ‖f a‖ ≤ M) (hg : ∀ a, ‖g a‖ ≤ M) :
    |J x f - J x g| ≤ T * (4 * M) * dist f g := by
  unfold J
  rw [← intervalIntegral.integral_sub ((J_cont_integrand hx f).intervalIntegrable _ _)
    ((J_cont_integrand hx g).intervalIntegrable _ _)]
  have key : ∀ t : ℝ, ‖dist (x t) (f (t : AddCircle T)) ^ 2 - dist (x t) (g (t : AddCircle T)) ^ 2‖
      ≤ 4 * M * dist f g := by
    intro t
    rw [Real.norm_eq_abs]
    apply sq_diff_le _ _ _ _ dist_nonneg dist_nonneg
    · have := dist_le_norm_add_norm (x t) (f (t : AddCircle T))
      linarith [hxM t, hf (t : AddCircle T)]
    · have := dist_le_norm_add_norm (x t) (g (t : AddCircle T))
      linarith [hxM t, hg (t : AddCircle T)]
    · have h1 := abs_dist_sub_le (f (t : AddCircle T)) (g (t : AddCircle T)) (x t)
      have h2 := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (t : AddCircle T)
      rw [dist_comm (f _) (x t), dist_comm (g _) (x t)] at h1
      linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (C := 4 * M * dist f g) (fun t _ => key t)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos T_pos] at this
  linarith


theorem loop_lip {n : ℕ} {r : ℝ} {y : ℝ → V n} (hr : 0 ≤ r) (h : Loop r y) (t u : ℝ) :
    dist (y t) (y u) ≤ r * dist t u := by
  have := lipschitzWith_of_nnnorm_deriv_le (C := r.toNNReal) h.2.1 (fun t => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, h.2.2 t, Real.coe_toNNReal _ hr])
  have h2 := this.dist_le_mul t u
  rwa [Real.coe_toNNReal _ hr] at h2

theorem x_bound {n : ℕ} {x : ℝ → V n} (hx : Loop 1 x) (t : ℝ) : ‖x t‖ ≤ ‖x 0‖ + T / 2 := by
  have h := lift_lip hx.1 (loop_lip zero_le_one hx) (t : AddCircle T) ((0 : ℝ) : AddCircle T)
  have e1 : hx.1.lift (t : AddCircle T) = x t := rfl
  have e2 : hx.1.lift ((0 : ℝ) : AddCircle T) = x 0 := rfl
  rw [e1, e2, one_mul, AddCircle.coe_zero, dist_zero_right] at h
  have h3 := cir_norm_le (t : AddCircle T)
  have h4 := norm_sub_norm_le (x t) (x 0)
  rw [← dist_eq_norm] at h4
  linarith

theorem exists_min {n : ℕ} (x : ℝ → V n) (hx : Loop 1 x) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ y : ℝ → V n, Function.Periodic y T ∧ (∀ t u, dist (y t) (y u) ≤ r * dist t u) ∧
      ‖y 0‖ ≤ ‖x 0‖ + 3 * T ∧
      ∀ w : ℝ → V n, Function.Periodic w T → (∀ t u, dist (w t) (w u) ≤ r * dist t u) →
        cost x y ≤ cost x w := by
  have hT := T_pos
  have hxc : Continuous x := hx.2.1.continuous
  set Rp := ‖x 0‖ + 3 * T with hRp
  set M := Rp + T with hM
  have hxM : ∀ t, ‖x t‖ ≤ M := fun t => by
    have := x_bound hx t; have := norm_nonneg (x 0); linarith
  have hAM : ∀ f ∈ Aset n r Rp, ∀ a, ‖f a‖ ≤ M := by
    intro f hf a
    have h1 := hf.1 a 0
    have h2 : dist a 0 ≤ T / 2 := by rw [dist_zero_right]; exact cir_norm_le a
    have h3 : ‖f a‖ ≤ ‖f 0‖ + dist (f a) (f 0) := by
      have := norm_sub_norm_le (f a) (f 0); rw [dist_eq_norm]; linarith
    nlinarith [hf.2, dist_nonneg (x := a) (y := 0)]
  set c := BoundedContinuousFunction.const (AddCircle T) (x 0) with hc
  have hcA : c ∈ Aset n r Rp := by
    refine ⟨fun a b => ?_, ?_⟩
    · simp only [hc, BoundedContinuousFunction.const_apply, dist_self]; positivity
    · simp only [hc, BoundedContinuousFunction.const_apply]; linarith
  have hcont : ContinuousOn (J x) (Aset n r Rp) := by
    rw [Metric.continuousOn_iff]
    intro f hf ε hε
    refine ⟨ε / (T * (4 * M) + 1), by
      have : 0 ≤ M := (norm_nonneg _).trans (hxM 0)
      positivity, fun g hg hd => ?_⟩
    have h1 := J_lip hxc M hxM g f (hAM g hg) (hAM f hf)
    rw [Real.dist_eq]
    have : 0 ≤ M := (norm_nonneg _).trans (hxM 0)
    have hpos : 0 < T * (4 * M) + 1 := by positivity
    rw [lt_div_iff₀ hpos] at hd
    have : T * (4 * M) * dist g f ≤ dist g f * (T * (4 * M) + 1) := by
      nlinarith [dist_nonneg (x := g) (y := f)]
    linarith
  obtain ⟨f, hfA, hmin⟩ := (Aset_compact n r Rp hr0 hr1).exists_isMinOn ⟨c, hcA⟩ hcont
  refine ⟨fun t => f (t : AddCircle T), ?_, ?_, ?_, ?_⟩
  · intro t; simp only [AddCircle.coe_add_period]
  · intro t u
    exact (hfA.1 _ _).trans (mul_le_mul_of_nonneg_left (cir_dist_le t u) hr0)
  · simp only [AddCircle.coe_zero]; exact hfA.2
  · intro w hp hl
    have hJ : cost x (fun t => f (t : AddCircle T)) = J x f := rfl
    rw [hJ]
    by_cases hw0 : ‖w 0‖ ≤ Rp
    · set F := BoundedContinuousFunction.mkOfCompact
        ⟨hp.lift, cont_of_lip hr0 (lift_lip hp hl)⟩ with hF
      have hFA : F ∈ Aset n r Rp := ⟨fun a b => lift_lip hp hl a b, hw0⟩
      have : J x F = cost x w := rfl
      rw [← this]; exact hmin hFA
    · push Not at hw0
      have hwc : Continuous w := cont_of_lip hr0 hl
      have h1 : J x f ≤ J x c := hmin hcA
      have h2 : J x c ≤ ∫ t in (0:ℝ)..T, T ^ 2 := by
        unfold J
        apply intervalIntegral.integral_mono_on hT.le
          ((J_cont_integrand hxc c).intervalIntegrable _ _) intervalIntegrable_const
        intro t ht
        simp only [hc, BoundedContinuousFunction.const_apply]
        have := loop_lip zero_le_one hx t 0
        rw [one_mul, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at this
        have h0 : 0 ≤ dist (x t) (x 0) := dist_nonneg
        nlinarith [ht.2]
      have h3 : ∫ t in (0:ℝ)..T, T ^ 2 ≤ cost x w := by
        unfold cost
        apply intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
          (((hxc.dist hwc).pow 2).intervalIntegrable _ _)
        intro t ht
        have h4 := hl t 0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h4
        have h5 : ‖w 0‖ ≤ ‖w t‖ + dist (w t) (w 0) := by
          have := norm_sub_norm_le (w 0) (w t); rw [dist_comm, dist_eq_norm]; linarith
        have h6 := x_bound hx t
        have h7 : ‖w t‖ ≤ ‖x t‖ + dist (x t) (w t) := by
          have := norm_sub_norm_le (w t) (x t); rw [dist_comm, dist_eq_norm]; linarith
        have h8 : r * t ≤ T := by nlinarith [ht.2]
        have h9 : T ≤ dist (x t) (w t) := by linarith
        show T ^ 2 ≤ dist (x t) (w t) ^ 2
        nlinarith
      linarith


theorem threshold_pos (ε : ℝ) (hε : 0 < ε) : 0 < threshold ε := by
  unfold threshold
  have := T_pos
  have : 0 < min T (ε / 4) := lt_min this (by linarith)
  positivity

theorem mid_ineq {n : ℕ} (x y z : ℝ → V n) (hx : Continuous x) (hy : Continuous y)
    (hz : Continuous z)
    (hmin : cost x y ≤ cost x (fun t => (1/2 : ℝ) • (y t + z t))) :
    ∫ t in (0:ℝ)..T, dist (z t) (y t) ^ 2 ≤ 2 * (cost x z - cost x y) := by
  have hm : Continuous (fun t => (1/2 : ℝ) • (y t + z t)) := by fun_prop
  have key : ∀ t, dist (z t) (y t) ^ 2 =
      2 * dist (x t) (y t) ^ 2 + 2 * dist (x t) (z t) ^ 2 -
        4 * dist (x t) ((1/2 : ℝ) • (y t + z t)) ^ 2 := by
    intro t
    have := parallelogram_law_with_norm ℝ (x t - y t) (x t - z t)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have e1 : x t - y t + (x t - z t) = (2:ℝ) • (x t - (1/2 : ℝ) • (y t + z t)) := by
      rw [smul_sub, smul_smul]; norm_num; module
    have e2 : x t - y t - (x t - z t) = z t - y t := by abel
    rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_two] at this
    linear_combination this
  have i1 : IntervalIntegrable (fun t => 2 * dist (x t) (y t) ^ 2) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => 2 * dist (x t) (z t) ^ 2) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun t => 4 * dist (x t) ((1/2 : ℝ) • (y t + z t)) ^ 2)
    MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) _ _
  have : ∫ t in (0:ℝ)..T, dist (z t) (y t) ^ 2 = 2 * cost x y + 2 * cost x z - 4 * cost x
      (fun t => (1/2 : ℝ) • (y t + z t)) := by
    simp_rw [key]
    unfold cost
    rw [intervalIntegral.integral_sub (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [this]; linarith

theorem sep {n : ℕ} {y z : ℝ → V n} (hy : Function.Periodic y T) (hz : Function.Periodic z T)
    (hyl : ∀ t u, dist (y t) (y u) ≤ 1 * dist t u) (hzl : ∀ t u, dist (z t) (z u) ≤ 1 * dist t u)
    (ε : ℝ) (hε : 0 < ε) (t0 : ℝ) (h : ε ≤ dist (z t0) (y t0)) :
    4 * threshold ε ≤ ∫ t in (0:ℝ)..T, dist (z t) (y t) ^ 2 := by
  have hT := T_pos
  have hyc : Continuous y := cont_of_lip zero_le_one hyl
  have hzc : Continuous z := cont_of_lip zero_le_one hzl
  set φ := fun t => dist (z t) (y t) ^ 2 with hφ
  have hφc : Continuous φ := (hzc.dist hyc).pow 2
  have hφp : Function.Periodic φ T := by
    intro t; simp only [hφ, hy t, hz t]
  set δ := min T (ε / 4) / 2 with hδ
  have hδ0 : 0 < δ := by have : 0 < min T (ε / 4) := lt_min hT (by linarith); positivity
  have hδT : δ ≤ T := by have := min_le_left T (ε/4); linarith
  have hδε : δ ≤ ε / 8 := by have := min_le_right T (ε/4); linarith
  have e1 : ∫ t in (0:ℝ)..T, φ t = ∫ t in t0..t0 + T, φ t := by
    have := hφp.intervalIntegral_add_eq 0 t0
    rw [zero_add] at this; exact this
  have e2 : ∫ t in t0..t0 + δ, φ t ≤ ∫ t in t0..t0 + T, φ t := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun t => by positivity)
    · exact hφc.intervalIntegrable _ _
  have e3 : ∫ t in t0..t0 + δ, (ε / 2) ^ 2 ≤ ∫ t in t0..t0 + δ, φ t := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hφc.intervalIntegrable _ _)
    intro t ht
    have h1 := hyl t t0
    have h2 := hzl t t0
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])] at h1 h2
    have h3 : dist (z t0) (y t0) ≤ dist (z t0) (z t) + dist (z t) (y t) + dist (y t) (y t0) := by
      have := dist_triangle (z t0) (z t) (y t0)
      have := dist_triangle (z t) (y t) (y t0)
      linarith
    have h4 : ε / 2 ≤ dist (z t) (y t) := by
      linarith [ht.2, dist_comm (z t0) (z t), dist_comm (y t) (y t0)]
    simp only [hφ]
    have : 0 ≤ ε / 2 := by linarith
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at e3
  have : 4 * threshold ε = δ * (ε / 2) ^ 2 := by
    unfold threshold; rw [hδ]; ring
  rw [this]
  show δ * (ε / 2) ^ 2 ≤ ∫ t in (0:ℝ)..T, φ t
  linarith


theorem mesh_pos (N : ℕ) (hN : 0 < N) : 0 < mesh N := by
  unfold mesh; have := T_pos; positivity

theorem time_zero (N : ℕ) : time N 0 = 0 := by simp [time]

theorem time_N (N : ℕ) (hN : 0 < N) : time N N = T := by
  unfold time mesh; field_simp

theorem time_succ (N i : ℕ) : time N (i + 1) = time N i + mesh N := by
  unfold time; push_cast; ring

theorem riemann (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) (hN : 0 < N) (M : ℝ)
    (hb : ∀ i < N, ∀ t ∈ Icc (time N i) (time N (i + 1)), |f t - f (time N i)| ≤ M) :
    |(∫ t in (0:ℝ)..T, f t) - ∑ i ∈ Finset.range N, mesh N * f (time N i)| ≤ M * T := by
  have hm := mesh_pos N hN
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := f)
    (a := time N) (n := N) (fun k _ => hf.intervalIntegrable _ _)
  rw [time_zero, time_N N hN] at e
  rw [← e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.range N, |(∫ t in time N i..time N (i + 1), f t) - mesh N * f (time N i)|
      ≤ M * mesh N := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 : (∫ t in time N i..time N (i + 1), f t) - mesh N * f (time N i) =
        ∫ t in time N i..time N (i + 1), (f t - f (time N i)) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, time_succ, smul_eq_mul, add_sub_cancel_left]
    rw [h1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := time N i)
      (b := time N (i + 1)) (C := M) (f := fun t => f t - f (time N i)) (by
        intro t ht
        rw [Set.uIoc_of_le (by rw [time_succ]; linarith)] at ht
        exact hb i hi' t ⟨ht.1.le, ht.2⟩)
    rw [time_succ, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hm] at this
    rw [time_succ]; exact this
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold mesh; field_simp; rfl

theorem curve_riemann {n : ℕ} (x c : ℝ → V n) (hxl : ∀ t u, dist (x t) (x u) ≤ 1 * dist t u)
    (hcl : ∀ t u, dist (c t) (c u) ≤ 1 * dist t u) (B : ℝ)
    (hd : ∀ t ∈ Icc 0 T, dist (x t) (c t) ≤ 2 * B) (N : ℕ) (hN : 0 < N) :
    |cost x c - ∑ i ∈ Finset.range N, mesh N * dist (x (time N i)) (c (time N i)) ^ 2|
      ≤ 8 * B * mesh N * T := by
  have hxc : Continuous x := cont_of_lip zero_le_one hxl
  have hcc : Continuous c := cont_of_lip zero_le_one hcl
  unfold cost
  apply riemann _ ((hxc.dist hcc).pow 2) N hN
  intro i hi t ht
  have hm := mesh_pos N hN
  have h0 : 0 ≤ time N i := by unfold time; positivity
  have hiN : time N (i + 1) ≤ T := by
    rw [← time_N N hN]; unfold time; gcongr; exact_mod_cast hi
  rw [time_succ] at ht hiN
  have ht' : t ∈ Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hti : time N i ∈ Icc 0 T := ⟨h0, by linarith⟩
  have := sq_diff_le (dist (x t) (c t)) (dist (x (time N i)) (c (time N i))) (2 * mesh N) B
    dist_nonneg dist_nonneg (hd t ht') (hd _ hti) (by
      have h1 := dist_triangle4 (x t) (x (time N i)) (c (time N i)) (c t)
      have h2 := dist_triangle4 (x (time N i)) (x t) (c t) (c (time N i))
      have h3 := hxl t (time N i)
      have h4 := hcl (time N i) t
      have h5 : dist t (time N i) ≤ mesh N := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      rw [dist_comm (time N i) t] at h4
      rw [abs_le]; constructor
      · have := hxl (time N i) t; have := hcl t (time N i)
        rw [dist_comm (time N i) t] at *
        linarith [dist_comm (c (time N i)) (c t), dist_comm (x t) (x (time N i))]
      · linarith [dist_comm (c (time N i)) (c t)])
  calc _ ≤ 4 * B * (2 * mesh N) := this
    _ = 8 * B * mesh N := by ring


theorem nodes_bound {n : ℕ} {x : ℝ → V n} {r : ℝ} {N : ℕ} {p : ℕ → V n} (hN : 0 < N)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Nodes x r N p) (i : ℕ) (hi : i ≤ N) :
    ‖p i‖ ≤ box x + T := by
  have hm := mesh_pos N hN
  have key : ∀ i ≤ N, ‖p i‖ ≤ box x + i * (r * mesh N) := by
    intro i
    induction i with
    | zero => intro _; simpa using h.2.1
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h.2.2 k (by omega)
      have h3 : ‖p (k+1)‖ ≤ ‖p k‖ + dist (p (k+1)) (p k) := by
        have := norm_sub_norm_le (p (k+1)) (p k); rw [dist_eq_norm]; linarith
      push_cast; linarith
  have h1 := key i hi
  have h2 : (i : ℝ) * (r * mesh N) ≤ T := by
    have : (i : ℝ) * mesh N ≤ T := by
      rw [← time_N N hN]; unfold time; gcongr
    have : 0 ≤ (i : ℝ) * mesh N := by positivity
    nlinarith
  linarith

theorem key_err {n : ℕ} (x : ℝ → V n) (hx : Loop 1 x) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (y : ℝ → V n) (hyp : Function.Periodic y T) (hyl : ∀ t u, dist (y t) (y u) ≤ r * dist t u)
    (hy0 : ‖y 0‖ ≤ ‖x 0‖ + 3 * T) (N : ℕ) (hN : 0 < N) (p : ℕ → V n) (hfit : Fit x r N p)
    (z : ℝ → V n) (hz : Realizes r N p z) : cost x z ≤ cost x y + err x N := by
  have hT := T_pos
  have hm := mesh_pos N hN
  have hxl : ∀ t u, dist (x t) (x u) ≤ 1 * dist t u := loop_lip zero_le_one hx
  have hzl : ∀ t u, dist (z t) (z u) ≤ r * dist t u := loop_lip hr0 hz.1
  have hzl1 : ∀ t u, dist (z t) (z u) ≤ 1 * dist t u := fun t u =>
    (hzl t u).trans (mul_le_mul_of_nonneg_right hr1 dist_nonneg)
  have hyl1 : ∀ t u, dist (y t) (y u) ≤ 1 * dist t u := fun t u =>
    (hyl t u).trans (mul_le_mul_of_nonneg_right hr1 dist_nonneg)
  have hx0 := norm_nonneg (x 0)
  set BB := B x with hBB
  have hBBe : BB = 2 * (‖x 0‖ + T) + T + 1 + T := rfl
  have hboxe : box x = 2 * (‖x 0‖ + T) + T + 1 := rfl
  have hNinv : 0 ≤ 1 - (N : ℝ)⁻¹ := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  have hNinv1 : 1 - (N : ℝ)⁻¹ ≤ 1 := by have : 0 ≤ (N : ℝ)⁻¹ := by positivity
                                        linarith
  have hpb : ∀ i ≤ N, ‖p i‖ ≤ box x + T := nodes_bound hN hr0 hr1 hfit.1
  -- z bound
  have hz0 : ‖z 0‖ ≤ box x := by
    have := hz.2 0 (Nat.zero_le _)
    rw [time_zero] at this
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv]
    have := hpb 0 (Nat.zero_le _)
    have := hfit.1.2.1
    have : 0 ≤ ‖p 0‖ := norm_nonneg _
    nlinarith
  have hdz : ∀ t ∈ Icc 0 T, dist (x t) (z t) ≤ 2 * BB := by
    intro t ht
    have h1 := dist_le_norm_add_norm (x t) (z t)
    have h2 := x_bound hx t
    have h3 := hzl1 t 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h3
    have h4 : ‖z t‖ ≤ ‖z 0‖ + dist (z t) (z 0) := by
      have := norm_sub_norm_le (z t) (z 0); rw [dist_eq_norm]; linarith
    linarith [ht.2]
  have hdy : ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ 2 * BB := by
    intro t ht
    have h1 := dist_le_norm_add_norm (x t) (y t)
    have h2 := x_bound hx t
    have h3 := hyl1 t 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h3
    have h4 : ‖y t‖ ≤ ‖y 0‖ + dist (y t) (y 0) := by
      have := norm_sub_norm_le (y t) (y 0); rw [dist_eq_norm]; linarith
    linarith [ht.2]
  have R1 := curve_riemann x z hxl hzl1 BB hdz N hN
  have R2 := curve_riemann x y hxl hyl1 BB hdy N hN
  -- q nodes
  set q : ℕ → V n := fun i => y (time N i) with hq
  have hqN : Nodes x r N q := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hq, time_N N hN, time_zero]
      have := hyp 0; rwa [zero_add] at this
    · simp only [hq, time_zero]; rw [hboxe]; linarith
    · intro i _
      simp only [hq]
      have := hyl (time N (i+1)) (time N i)
      rw [time_succ, Real.dist_eq, add_sub_cancel_left, abs_of_pos hm] at this
      rw [time_succ]; exact this
  have hsc := hfit.2 q hqN
  have hSy : ∑ i ∈ Finset.range N, mesh N * dist (x (time N i)) (y (time N i)) ^ 2 = score x N q := rfl
  have hSz : |∑ i ∈ Finset.range N, mesh N * dist (x (time N i)) (z (time N i)) ^ 2 - score x N p|
      ≤ 4 * BB ^ 2 * mesh N := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.range N, |mesh N * dist (x (time N i)) (z (time N i)) ^ 2 -
        mesh N * dist (x (time N i)) (p i) ^ 2| ≤ mesh N * (4 * BB * (BB * (N:ℝ)⁻¹)) := by
      intro i hi
      have hi' : i ≤ N := (Finset.mem_range.mp hi).le
      rw [hz.2 i hi', ← mul_sub, abs_mul, abs_of_pos hm]
      apply mul_le_mul_of_nonneg_left _ hm.le
      have hpi := hpb i hi'
      have hxi := x_bound hx (time N i)
      apply sq_diff_le _ _ _ _ dist_nonneg dist_nonneg
      · have h1 := dist_le_norm_add_norm (x (time N i)) ((1 - (N:ℝ)⁻¹) • p i)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv] at h1
        have : (1 - (N:ℝ)⁻¹) * ‖p i‖ ≤ ‖p i‖ := by
          have := norm_nonneg (p i); nlinarith
        linarith
      · have h1 := dist_le_norm_add_norm (x (time N i)) (p i)
        linarith
      · have h1 := abs_dist_sub_le ((1 - (N:ℝ)⁻¹) • p i) (p i) (x (time N i))
        rw [dist_comm _ (x (time N i)), dist_comm (p i) (x (time N i))] at h1
        have h2 : dist ((1 - (N:ℝ)⁻¹) • p i) (p i) = (N:ℝ)⁻¹ * ‖p i‖ := by
          rw [dist_eq_norm, show (1 - (N:ℝ)⁻¹) • p i - p i = -((N:ℝ)⁻¹ • p i) by module,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [h2] at h1
        have : (N:ℝ)⁻¹ * ‖p i‖ ≤ BB * (N:ℝ)⁻¹ := by
          rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
        linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    rfl
  have herr : err x N = (16 * BB * T + 8 * BB ^ 2 + 1) * mesh N := by
    unfold err K; rw [← hBB]; field_simp; ring
  rw [herr]
  have hBB0 : 0 ≤ BB := by rw [hBBe]; positivity
  have : 0 ≤ BB ^ 2 * mesh N := by positivity
  rw [abs_le] at R1 R2 hSz
  nlinarith [R1.1, R1.2, R2.1, R2.2, hSz.1, hSz.2]


theorem loop_ge_two {n : ℕ} {x : ℝ → V n} (h : Loop 1 x) : 2 ≤ n := by
  by_contra hn
  push Not at hn
  interval_cases n
  · have := h.2.2 0
    have h0 : deriv x 0 = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at this; norm_num at this
  · set f : ℝ → ℝ := fun t => x t 0 with hf
    have hd : ∀ t, HasDerivAt f (deriv x t 0) t := by
      intro t
      have := (h.2.1 t).hasDerivAt
      have hl := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t this
      simpa [Function.comp_def] using hl
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_zero T_pos (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (by have := h.1 0; rw [zero_add] at this; simp only [hf, this]) (fun t _ => hd t)
    have := h.2.2 c
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, hc] at this
    simp at this

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  exact tendsto_const_div_atTop_nhds_zero_nat T

theorem err_tendsto {n : ℕ} (x : ℝ → V n) : Tendsto (err x) atTop (𝓝 0) := by
  have := mesh_tendsto.const_mul (2 * T * K x + 1)
  have h : err x = fun N => (2 * T * K x + 1) * mesh N := rfl
  rw [h]; simpa using this

theorem fit_exists {n : ℕ} (x : ℝ → V n) (r : ℝ) (hr : 0 ≤ r) (N : ℕ) (hN : 0 < N) :
    ∃ p, Fit x r N p := by
  have hm := mesh_pos N hN
  have hbox : 0 ≤ box x := by unfold box; have := T_pos; positivity
  set S := (fun q => score x N q) '' {q | Nodes x r N q} with hS
  have hne : S.Nonempty := ⟨_, ⟨fun _ => 0, ⟨rfl, by simpa using hbox,
    fun i _ => by simp; positivity⟩, rfl⟩⟩
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨q, _, rfl⟩
    unfold score
    exact Finset.sum_nonneg (fun i _ => by positivity)⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hm)
  refine ⟨p, hp, fun q hq => ?_⟩
  have : sInf S ≤ score x N q := csInf_le hbdd ⟨q, hq, rfl⟩
  linarith

theorem norm_comb {n : ℕ} (e f : V n) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0)
    (a b : ℝ) : ‖a • e + b • f‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he, hf, inner_smul_left, inner_smul_right, hef]
  simp [Real.norm_eq_abs, sq_abs]

theorem rot_integral {n : ℕ} (e f : V n) (r ω c0 α β : ℝ) (hω : ω ≠ 0) :
    ∫ s in α..β, r • (cos (ω * (s - c0)) • e + sin (ω * (s - c0)) • f) =
      (r / ω) • ((sin (ω * (β - c0)) - sin (ω * (α - c0))) • e -
        (cos (ω * (β - c0)) - cos (ω * (α - c0))) • f) := by
  have hd : ∀ s, HasDerivAt (fun s => (r / ω) • (sin (ω * (s - c0)) • e - cos (ω * (s - c0)) • f))
      (r • (cos (ω * (s - c0)) • e + sin (ω * (s - c0)) • f)) s := by
    intro s
    have h1 : HasDerivAt (fun s => ω * (s - c0)) ω s := by
      simpa using ((hasDerivAt_id s).sub_const c0).const_mul ω
    have hs := (h1.sin).smul_const e
    have hc := (h1.cos).smul_const f
    have := (hs.sub hc).const_smul (r / ω)
    refine this.congr_deriv ?_
    match_scalars <;> field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [← smul_sub]; congr 1; module


theorem core {n : ℕ} (e1 e2 : V n) (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (h12 : inner ℝ e1 e2 = 0)
    (r H : ℝ) (hr : 0 < r) (w : V n) (hw : ‖w‖ < r * H) :
    ∃ v : ℝ → V n, Continuous v ∧ (∀ s, ‖v s‖ = r) ∧ (∀ s ≤ 0, v s = r • e1) ∧
      (∀ s, H ≤ s → v s = r • e1) ∧ ∫ s in (0:ℝ)..H, v s = w := by
  set L := ‖w‖ / r with hL
  have hL0 : 0 ≤ L := by positivity
  have hLH : L < H := by rw [hL, div_lt_iff₀ hr]; linarith
  set d : V n := if w = 0 then e1 else ‖w‖⁻¹ • w with hd
  have hd1 : ‖d‖ = 1 := by
    by_cases hw0 : w = 0
    · simp [hd, hw0, he1]
    · simp only [hd, hw0, if_false]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hdw : (r * L) • d = w := by
    have : r * L = ‖w‖ := by rw [hL]; field_simp
    rw [this]
    by_cases hw0 : w = 0
    · simp [hw0]
    · simp only [hd, hw0, if_false]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
  set c := inner ℝ d e1 with hc
  set g := d - c • e1 with hg
  set f : V n := if g = 0 then e2 else ‖g‖⁻¹ • g with hf
  have hf1 : ‖f‖ = 1 := by
    by_cases hg0 : g = 0
    · simp [hf, hg0, he2]
    · simp only [hf, hg0, if_false]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
  have he1e1 : inner ℝ e1 e1 = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have heg : inner ℝ e1 g = (0:ℝ) := by
    rw [hg, inner_sub_right, inner_smul_right, he1e1, real_inner_comm, ← hc]; ring
  have hef : inner ℝ e1 f = (0:ℝ) := by
    by_cases hg0 : g = 0
    · simp only [hf, hg0, if_true]; exact h12
    · simp only [hf, hg0, if_false]; rw [inner_smul_right, heg, mul_zero]
  have hcabs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm d e1
    rwa [hd1, he1, one_mul] at this
  have hg2 : ‖g‖ ^ 2 = 1 - c ^ 2 := by
    rw [hg, norm_sub_sq_real, norm_smul, he1, inner_smul_right, hd1, ← hc, Real.norm_eq_abs]
    rw [mul_one, sq_abs]; ring
  set φ := arccos c with hφ
  have hφ0 : 0 ≤ φ := arccos_nonneg c
  have hφπ : φ ≤ π := arccos_le_pi c
  have hcos : cos φ = c := cos_arccos (abs_le.mp hcabs).1 (abs_le.mp hcabs).2
  have hsin : sin φ = ‖g‖ := by
    rw [hφ, sin_arccos, ← hg2, Real.sqrt_sq (norm_nonneg _)]
  have hgf : ‖g‖ • f = g := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · simp only [hf, hg0, if_false]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg0), one_smul]
  have hU : cos φ • e1 + sin φ • f = d := by
    rw [hcos, hsin, hgf, hg]; abel
  set ω := 2 * π / (H - L) with hω
  have hHL : 0 < H - L := by linarith
  have hω0 : 0 < ω := by positivity
  have hωHL : ω * (H - L) = 2 * π := by rw [hω]; field_simp
  set s0 := φ / ω with hs0
  have hs00 : 0 ≤ s0 := by positivity
  have hωs0 : ω * s0 = φ := by rw [hs0]; field_simp
  set s1 := (2 * π - φ) / ω with hs1
  have hs10 : 0 ≤ s1 := by
    have : 0 ≤ 2 * π - φ := by linarith [pi_pos]
    positivity
  have hs01 : s0 + s1 = H - L := by
    rw [hs0, hs1, ← add_div, show φ + (2 * π - φ) = 2 * π by ring, ← hωHL]
    field_simp
  set θ : ℝ → ℝ := fun s => ω * (max 0 (min s s0) + max 0 (min (s - s0 - L) s1)) with hθ
  set v : ℝ → V n := fun s => r • (cos (θ s) • e1 + sin (θ s) • f) with hv
  have hvc : Continuous v := by
    simp only [hv, hθ]; fun_prop
  refine ⟨v, hvc, ?_, ?_, ?_, ?_⟩
  · intro s
    simp only [hv]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have := norm_comb e1 f he1 hf1 hef (cos (θ s)) (sin (θ s))
    rw [cos_sq_add_sin_sq] at this
    have h2 : ‖cos (θ s) • e1 + sin (θ s) • f‖ = 1 := by
      have h0 := norm_nonneg (cos (θ s) • e1 + sin (θ s) • f)
      nlinarith
    rw [h2, mul_one]
  · intro s hs
    have : θ s = 0 := by
      simp only [hθ]
      rw [max_eq_left (by have := min_le_left s s0; linarith),
        max_eq_left (by have := min_le_left (s - s0 - L) s1; linarith)]; ring
    simp only [hv, this, cos_zero, sin_zero, one_smul, zero_smul, add_zero]
  · intro s hs
    have : θ s = 2 * π := by
      simp only [hθ]
      rw [min_eq_right (by linarith), max_eq_right hs00,
        min_eq_right (by linarith), max_eq_right hs10, mul_add, hωs0, hs1]
      field_simp; ring
    simp only [hv, this, cos_two_pi, sin_two_pi, one_smul, zero_smul, add_zero]
  · have hi : ∀ a b, IntervalIntegrable v MeasureTheory.volume a b :=
      fun a b => hvc.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s0) (hi s0 H),
      ← intervalIntegral.integral_add_adjacent_intervals (hi s0 (s0 + L)) (hi (s0 + L) H)]
    have p1 : ∫ s in (0:ℝ)..s0, v s =
        ∫ s in (0:ℝ)..s0, r • (cos (ω * (s - 0)) • e1 + sin (ω * (s - 0)) • f) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hs00] at hs
      have : θ s = ω * (s - 0) := by
        simp only [hθ]
        rw [min_eq_left hs.2, max_eq_right hs.1, max_eq_left (by
          have := min_le_left (s - s0 - L) s1; linarith [hs.2])]; ring
      simp only [hv, this]
    have p2 : ∫ s in s0..s0 + L, v s = ∫ s in s0..s0 + L, r • d := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have : θ s = φ := by
        simp only [hθ]
        rw [min_eq_right hs.1, max_eq_right hs00, max_eq_left (by
          have := min_le_left (s - s0 - L) s1; linarith [hs.2]), add_zero, hωs0]
      simp only [hv, this, hU]
    have p3 : ∫ s in s0 + L..H, v s =
        ∫ s in s0 + L..H, r • (cos (ω * (s - L)) • e1 + sin (ω * (s - L)) • f) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have : θ s = ω * (s - L) := by
        simp only [hθ]
        rw [min_eq_right (by linarith [hs.1]), max_eq_right hs00,
          min_eq_left (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]; ring
      simp only [hv, this]
    rw [p1, p2, p3, rot_integral e1 f r ω 0 0 s0 hω0.ne', rot_integral e1 f r ω L (s0 + L) H hω0.ne',
      intervalIntegral.integral_const]
    rw [show ω * (s0 - 0) = φ by rw [sub_zero, hωs0], show ω * (0 - 0) = 0 by ring,
      show ω * (s0 + L - L) = φ by rw [add_sub_cancel_right, hωs0], hωHL, sin_two_pi, cos_two_pi,
      sin_zero, cos_zero, show s0 + L - s0 = L by ring, ← hdw, smul_smul, mul_comm L r]
    module




theorem basis2 {n : ℕ} (hn : 2 ≤ n) : ∃ e1 e2 : V n, ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = (0:ℝ) := by
  refine ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1:ℝ),
    EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1:ℝ), by simp, by simp, ?_⟩
  rw [EuclideanSpace.inner_single_left]
  simp

theorem segment {n : ℕ} (e1 e2 : V n) (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (h12 : inner ℝ e1 e2 = 0)
    (r h δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδh : 2 * δ ≤ h) (w : V n)
    (hw : ‖w - (2 * r * δ) • e1‖ < r * (h - 2 * δ)) :
    ∃ u : ℝ → V n, Continuous u ∧ (∀ s, ‖u s‖ = r) ∧ (∀ s ≤ δ, u s = r • e1) ∧
      (∀ s, h - δ ≤ s → u s = r • e1) ∧ ∫ s in (0:ℝ)..h, u s = w := by
  obtain ⟨v, hvc, hvn, hv0, hvH, hvi⟩ := core e1 e2 he1 he2 h12 r (h - 2 * δ) hr _ hw
  refine ⟨fun s => v (s - δ), hvc.comp (continuous_id.sub continuous_const), fun s => hvn _,
    fun s hs => hv0 _ (by linarith), fun s hs => hvH _ (by linarith), ?_⟩
  have hc : Continuous (fun s => v (s - δ)) := hvc.comp (continuous_id.sub continuous_const)
  have hi : ∀ a b, IntervalIntegrable (fun s => v (s - δ)) MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ h),
    ← intervalIntegral.integral_add_adjacent_intervals (hi δ (h - δ)) (hi (h - δ) h)]
  have p1 : ∫ s in (0:ℝ)..δ, v (s - δ) = ∫ s in (0:ℝ)..δ, r • e1 := by
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le hδ.le] at hs
    exact hv0 _ (by linarith [hs.2])
  have p3 : ∫ s in (h - δ)..h, v (s - δ) = ∫ s in (h - δ)..h, r • e1 := by
    apply intervalIntegral.integral_congr
    intro s hs; rw [uIcc_of_le (by linarith)] at hs
    exact hvH _ (by linarith [hs.1])
  rw [p1, p3, intervalIntegral.integral_comp_sub_right (fun s => v s) δ, sub_self,
    show h - δ - δ = h - 2 * δ by ring, hvi, intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  rw [smul_smul, smul_smul]
  module


theorem interp {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (hr0 : 0 ≤ r) (N : ℕ) (hN : 0 < N) (a : ℕ → V n)
    (hclose : a N = a 0)
    (hstep : ∀ i < N, dist (a (i+1)) (a i) ≤ (1 - (N:ℝ)⁻¹) * (r * mesh N)) :
    ∃ z, Loop r z ∧ ∀ i ≤ N, z (time N i) = a i := by
  rcases hr0.eq_or_lt with hr | hr
  · have hall : ∀ i ≤ N, a i = a 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have := hstep k (by omega)
        rw [← hr, zero_mul, mul_zero] at this
        rw [dist_le_zero.mp this, ih (by omega)]
    refine ⟨fun _ => a 0, ⟨fun t => rfl, fun t => differentiableAt_const _, fun t => ?_⟩,
      fun i hi => (hall i hi).symm⟩
    simp [← hr]
  obtain ⟨e1, e2, he1, he2, h12⟩ := basis2 hn
  have hT := T_pos
  set h := mesh N with hhdef
  have hh : 0 < h := mesh_pos N hN
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hTh : T = N * h := by rw [hhdef]; unfold mesh; field_simp
  set δ := h / (8 * N) with hδdef
  have hδ : 0 < δ := by positivity
  have hδh8 : δ ≤ h / 8 := by
    rw [hδdef]; apply div_le_div_of_nonneg_left hh.le (by norm_num); linarith
  have hδh : 2 * δ ≤ h := by linarith
  set wv : ℕ → V n := fun i => if i < N then a (i+1) - a i else (2 * r * δ) • e1 with hwv
  have hbd : ∀ i, ‖wv i - (2 * r * δ) • e1‖ < r * (h - 2 * δ) := by
    intro i
    by_cases hi : i < N
    · simp only [hwv, hi, if_true]
      have h1 := norm_sub_le (a (i+1) - a i) ((2 * r * δ) • e1)
      rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
      have h0 := dist_eq_norm (a (i+1)) (a i)
      have h2 := hstep i hi
      have h3 : (1 - (N:ℝ)⁻¹) * (r * h) + 2 * r * δ < r * (h - 2 * δ) := by
        have : 4 * δ * N = h / 2 := by rw [hδdef]; field_simp; ring
        have h4 : (N:ℝ)⁻¹ * h = 8 * δ := by rw [hδdef]; field_simp
        nlinarith
      linarith
    · simp only [hwv, hi, if_false, sub_self, norm_zero]
      have : 0 < h - 2 * δ := by linarith
      positivity
  choose u hu using fun i => segment e1 e2 he1 he2 h12 r h δ hr hδ hδh (wv i) (hbd i)
  set Vel : ℝ → V n := fun t => u ((⌊t / h⌋ % (N:ℤ)).toNat) (t - ⌊t / h⌋ * h) with hVel
  -- floor characterization
  have hfl : ∀ (k : ℤ) (t : ℝ), k * h ≤ t → t < (k + 1) * h → ⌊t / h⌋ = k := by
    intro k t h1 h2
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hh]; exact h1
    · rw [div_lt_iff₀ hh]; exact h2
  have node : ∀ (k : ℤ) (t : ℝ), |t - k * h| < δ → Vel t = r • e1 := by
    intro k t ht
    rw [abs_lt] at ht
    by_cases hk : k * h ≤ t
    · have := hfl k t hk (by linarith)
      simp only [hVel, this]
      exact (hu _).2.2.1 _ (by linarith)
    · push Not at hk
      have := hfl (k - 1) t (by push_cast; linarith) (by push_cast; linarith)
      simp only [hVel, this]
      exact (hu _).2.2.2.1 _ (by push_cast; linarith)
  have hVn : ∀ t, ‖Vel t‖ = r := fun t => (hu _).2.1 _
  have hVc : Continuous Vel := by
    rw [continuous_iff_continuousAt]
    intro t
    set k := ⌊t / h⌋ with hk
    have h1 : k * h ≤ t := by
      have := Int.floor_le (t / h); rw [le_div_iff₀ hh] at this; exact this
    have h2 : t < (k + 1) * h := by
      have := Int.lt_floor_add_one (t / h); rw [div_lt_iff₀ hh] at this; exact this
    rcases h1.eq_or_lt with heq | hlt
    · apply (continuousAt_const (y := r • e1)).congr
      have : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
      filter_upwards [this] with t' ht'
      rw [Metric.mem_ball, Real.dist_eq, ← heq] at ht'
      exact (node k t' ht').symm
    · have hc : ContinuousAt (fun t' => u ((k % (N:ℤ)).toNat) (t' - k * h)) t :=
        ((hu _).1.comp (continuous_id.sub continuous_const)).continuousAt
      apply hc.congr
      have : Ioo (k * h) ((k + 1) * h) ∈ 𝓝 t := Ioo_mem_nhds hlt h2
      filter_upwards [this] with t' ht'
      have := hfl k t' ht'.1.le ht'.2
      simp only [hVel, this]
  have hVi : ∀ a b, IntervalIntegrable Vel MeasureTheory.volume a b :=
    fun a b => hVc.intervalIntegrable a b
  -- cell integrals
  have cell : ∀ i < N, ∫ t in (i * h)..((i + 1 : ℕ) * h), Vel t = a (i + 1) - a i := by
    intro i hi
    have e : ∫ t in (i * h)..((i + 1 : ℕ) * h), Vel t =
        ∫ t in (i * h)..((i + 1 : ℕ) * h), u i (t - i * h) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by push_cast; nlinarith)] at ht
      rcases (ht.2).lt_or_eq with hlt | heq
      · have := hfl (i : ℤ) t (by exact_mod_cast ht.1) (by push_cast at hlt ⊢; exact hlt)
        simp only [hVel, this]
        have hmod : ((i : ℤ) % (N : ℤ)).toNat = i := by
          rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)]; simp
        rw [hmod]; rfl
      · rw [heq]
        have h1 := node ((i + 1 : ℕ) : ℤ) ((i + 1 : ℕ) * h) (by simp [hδ])
        rw [h1]
        symm
        apply (hu i).2.2.2.1
        push_cast; nlinarith
    rw [e, intervalIntegral.integral_comp_sub_right (fun s => u i s), sub_self,
      show ((i + 1 : ℕ) : ℝ) * h - i * h = h by push_cast; ring, (hu i).2.2.2.2]
    simp only [hwv, hi, if_true]
  set z : ℝ → V n := fun t => a 0 + ∫ s in (0:ℝ)..t, Vel s with hz
  have hzd : ∀ t, HasDerivAt z (Vel t) t := fun t =>
    ((hVc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (a 0)
  have hnodes : ∀ i ≤ N, z (i * h) = a i := by
    intro i
    induction i with
    | zero => intro _; simp [hz]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      simp only [hz] at h1 ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals (hVi 0 (k * h)) (hVi _ _),
        cell k (by omega), ← add_assoc, h1]
      abel
  have hVp : Function.Periodic Vel T := by
    intro t
    have e1' : (t + T) / h = t / h + (N : ℤ) := by
      rw [hTh]; field_simp; push_cast; ring
    simp only [hVel]
    rw [e1', Int.floor_add_intCast, Int.add_emod_right]
    congr 1
    rw [hTh]; push_cast; ring
  have hzp : Function.Periodic z T := by
    intro t
    simp only [hz]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hVi 0 t) (hVi t (t + T)),
      hVp.intervalIntegral_add_eq t 0, zero_add]
    have := hnodes N le_rfl
    rw [← hTh] at this
    simp only [hz, hclose] at this
    have h0 : ∫ s in (0:ℝ)..T, Vel s = 0 := by
      have := congrArg (fun v => v - a 0) this; simpa using this
    rw [h0, add_zero]
  refine ⟨z, ⟨hzp, fun t => (hzd t).differentiableAt, fun t => ?_⟩, fun i hi => ?_⟩
  · rw [(hzd t).deriv]; exact hVn t
  · have : time N i = i * h := rfl
    rw [this]; exact hnodes i hi

theorem realize {n : ℕ} (hn : 2 ≤ n) {x : ℝ → V n} (r : ℝ) (hr0 : 0 ≤ r) (N : ℕ) (hN : 0 < N)
    (p : ℕ → V n) (hp : Fit x r N p) : ∃ z, Realizes r N p z := by
  have hNinv : 0 ≤ 1 - (N : ℝ)⁻¹ := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  obtain ⟨z, hz, hzi⟩ := interp hn r hr0 N hN (fun i => (1 - (N:ℝ)⁻¹) • p i)
    (by simp only [hp.1.1]) (by
      intro i hi
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hNinv]
      exact mul_le_mul_of_nonneg_left (hp.1.2.2 i hi) hNinv)
  exact ⟨z, hz, hzi⟩

theorem tangents_iff {n : ℕ} (r : ℝ) (y : ℝ → V n) (hy : Function.Periodic y T) :
    Tangents r y ↔ Loop r y := by
  constructor
  · intro h
    have hd : ∀ t, HasDerivAt y (h t).choose t := fun t =>
      hasDerivAt_iff_tendsto_slope_zero.mpr (h t).choose_spec.2
    refine ⟨hy, fun t => (hd t).differentiableAt, fun t => ?_⟩
    rw [(hd t).deriv]; exact (h t).choose_spec.1
  · intro h t
    exact ⟨deriv y t, h.2.2 t, hasDerivAt_iff_tendsto_slope_zero.mp (h.2.1 t).hasDerivAt⟩

theorem solution_aux : ∀ (n : ℕ) (s : ℝ) (x : ℝ → V n), s ∈ Icc 0 T → Loop 1 x →
    let r := 1 - s / T
    (∀ N > 0, ∃ p, Fit x r N p) ∧
    (∀ N > 0, ∀ p, Fit x r N p → ∃ z, Realizes r N p z) ∧
    (∀ ε > 0, 0 < threshold ε) ∧ Tendsto mesh atTop (𝓝 0) ∧
    Tendsto (err x) atTop (𝓝 0) ∧
    ∃ y : ℝ → V n, Function.Periodic y T ∧
      (∀ t u, dist (y t) (y u) ≤ r * dist t u) ∧
      (∀ N > 0, ∀ p, Fit x r N p → ∀ z, Realizes r N p z →
        cost x y ≤ cost x z ∧ cost x z ≤ cost x y + err x N) ∧
      (∀ ε > 0, ∀ N > 0, mesh N < ε/2 → err x N < threshold (ε/2) →
        ∀ p, Fit x r N p →
        (∀ t ∈ Icc 0 T, dist (readNode N p t) (y t) < ε) ∧
        ∀ z, Realizes r N p z → ∀ t, dist (z t) (y t) < ε) ∧
      (∀ w, Loop r w → cost x y ≤ cost x w) ∧
      ((∃ w, Optimal x r w) ↔ Tangents r y) ∧
      ∀ w, Optimal x r w ↔ w = y ∧ Tangents r y := by
  intro n s x hs hx r
  have hT := T_pos
  have hr0 : 0 ≤ r := by
    show 0 ≤ 1 - s / T
    have : s / T ≤ 1 := (div_le_one hT).mpr hs.2
    linarith
  have hr1 : r ≤ 1 := by
    show 1 - s / T ≤ 1
    have : 0 ≤ s / T := div_nonneg hs.1 hT.le
    linarith
  have hn := loop_ge_two hx
  have hxc : Continuous x := hx.2.1.continuous
  obtain ⟨y, hyp, hyl, hy0, hymin⟩ := exists_min x hx r hr0 hr1
  have hyc : Continuous y := cont_of_lip hr0 hyl
  have hymin' : ∀ w, Loop r w → cost x y ≤ cost x w := fun w hw =>
    hymin w hw.1 (loop_lip hr0 hw)
  have hyl1 : ∀ t u, dist (y t) (y u) ≤ 1 * dist t u := fun t u =>
    (hyl t u).trans (mul_le_mul_of_nonneg_right hr1 dist_nonneg)
  -- strong convexity
  have conv : ∀ z : ℝ → V n, Function.Periodic z T → (∀ t u, dist (z t) (z u) ≤ r * dist t u) →
      ∫ t in (0:ℝ)..T, dist (z t) (y t) ^ 2 ≤ 2 * (cost x z - cost x y) := by
    intro z hzp hzl
    apply mid_ineq x y z hxc hyc (cont_of_lip hr0 hzl)
    apply hymin
    · intro t; simp only [hyp t, hzp t]
    · intro t u
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        show y t + z t - (y u + z u) = (y t - y u) + (z t - z u) by abel]
      have := norm_add_le (y t - y u) (z t - z u)
      rw [← dist_eq_norm, ← dist_eq_norm] at this
      have := hyl t u; have := hzl t u
      linarith
  have uniq : ∀ w, Loop r w → cost x w ≤ cost x y → w = y := by
    intro w hw hc
    funext t0
    by_contra hne
    have hpos : 0 < dist (w t0) (y t0) := dist_pos.mpr hne
    have hwl := loop_lip hr0 hw
    have h1 := sep hyp hw.1 hyl1 (fun t u => (hwl t u).trans
      (mul_le_mul_of_nonneg_right hr1 dist_nonneg)) _ hpos t0 le_rfl
    have h2 := conv w hw.1 hwl
    have h3 := threshold_pos _ hpos
    linarith
  have hreal : ∀ N > 0, ∀ p, Fit x r N p → ∃ z, Realizes r N p z :=
    fun N hN p hp => realize hn r hr0 N hN p hp
  have hbound : ∀ N > 0, ∀ p, Fit x r N p → ∀ z, Realizes r N p z →
      cost x y ≤ cost x z ∧ cost x z ≤ cost x y + err x N := fun N hN p hp z hz =>
    ⟨hymin' z hz.1, key_err x hx r hr0 hr1 y hyp hyl hy0 N hN p hp z hz⟩
  have hTan := tangents_iff r y hyp
  -- optimal w has cost ≤ cost y
  have optle : ∀ w, Optimal x r w → cost x w ≤ cost x y := by
    intro w hw
    apply le_of_forall_pos_lt_add
    intro ε hε
    have := (err_tendsto x).eventually (gt_mem_nhds hε)
    obtain ⟨N0, hN0⟩ := this.exists_forall_of_atTop
    set N := N0 + 1
    have hN : 0 < N := Nat.succ_pos _
    obtain ⟨p, hp⟩ := fit_exists x r hr0 N hN
    obtain ⟨z, hz⟩ := hreal N hN p hp
    have h1 := hw.2 z hz.1
    have h2 := (hbound N hN p hp z hz).2
    have h3 := hN0 N (Nat.le_succ _)
    linarith
  refine ⟨fun N hN => fit_exists x r hr0 N hN, hreal, threshold_pos, mesh_tendsto,
    err_tendsto x, y, hyp, hyl, hbound, ?_, hymin', ?_, ?_⟩
  · intro ε hε N hN hmesh herr p hp
    have hm := mesh_pos N hN
    have close : ∀ z, Realizes r N p z → ∀ t, dist (z t) (y t) < ε / 2 := by
      intro z hz t
      by_contra hc
      push Not at hc
      have hzl := loop_lip hr0 hz.1
      have h1 := sep hyp hz.1.1 hyl1 (fun t u => (hzl t u).trans
        (mul_le_mul_of_nonneg_right hr1 dist_nonneg)) (ε/2) (by linarith) t hc
      have h2 := conv z hz.1.1 hzl
      have h3 := (hbound N hN p hp z hz).2
      have h4 := threshold_pos (ε/2) (by linarith)
      linarith
    obtain ⟨z, hz⟩ := hreal N hN p hp
    refine ⟨fun t ht => ?_, fun z hz t => (close z hz t).trans (by linarith)⟩
    set i := ⌊t / mesh N⌋₊ with hi
    have hi1 : (i : ℝ) ≤ t / mesh N := Nat.floor_le (div_nonneg ht.1 hm.le)
    have hi2 : t / mesh N < i + 1 := Nat.lt_floor_add_one _
    have hiN : i ≤ N := by
      apply Nat.floor_le_of_le
      rw [div_le_iff₀ hm]; unfold mesh; field_simp; exact ht.2
    have e : readNode N p t = z (time N i) := by
      unfold readNode; rw [hz.2 i hiN]
    rw [e]
    have h1 : time N i ≤ t := by unfold time; rwa [le_div_iff₀ hm] at hi1
    have h2 : t < time N i + mesh N := by
      unfold time; rw [div_lt_iff₀ hm] at hi2; linarith
    have h3 := loop_lip hr0 hz.1 (time N i) t
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at h3
    have h4 := close z hz t
    have h5 := dist_triangle (z (time N i)) (z t) (y t)
    have : r * -(time N i - t) ≤ mesh N := by nlinarith
    linarith
  · constructor
    · rintro ⟨w, hw⟩
      have := uniq w hw.1 (optle w hw)
      rw [hTan, ← this]; exact hw.1
    · intro h
      exact ⟨y, hTan.mp h, hymin'⟩
  · intro w
    constructor
    · intro hw
      have := uniq w hw.1 (optle w hw)
      refine ⟨this, ?_⟩
      rw [hTan, ← this]; exact hw.1
    · rintro ⟨rfl, h⟩
      exact ⟨hTan.mp h, hymin'⟩

end OMA.X204471

theorem OMA.solution : type_of% @OMA.S_mo_204471.main := OMA.X204471.solution_aux
