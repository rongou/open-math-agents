import OMAReductions.R_mo_277035_R1
import Mathlib

namespace OMA.P_mo_277035_R1_H1

open OMA.S_mo_277035 Set Filter MeasureTheory
open scoped Topology

private lemma heron_comm12 (a b c : ℝ) : heron a b c = heron b a c := by
  unfold heron
  congr 2
  ring

private lemma heron_comm23 (a b c : ℝ) : heron a b c = heron a c b := by
  unfold heron
  congr 2
  ring

private lemma heron_comm13 (a b c : ℝ) : heron a b c = heron c b a := by
  unfold heron
  congr 2
  ring

private lemma heron_scale (t a b c : ℝ) :
    heron (t * a) (t * b) (t * c) = t ^ 2 * heron a b c := by
  unfold heron
  have hrad : (t * a + t * b + t * c) * (-(t * a) + t * b + t * c) *
      (t * a - t * b + t * c) * (t * a + t * b - t * c) =
      (t ^ 2) ^ 2 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg (t ^ 2)), Real.sqrt_sq (sq_nonneg t)]
  ring

private lemma continuous_heron :
    Continuous (fun p : ℝ × ℝ × ℝ => heron p.1 p.2.1 p.2.2) := by
  unfold heron
  have ha : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hb : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have hpoly : Continuous (fun p : ℝ × ℝ × ℝ =>
      (p.1 + p.2.1 + p.2.2) * (-p.1 + p.2.1 + p.2.2) *
      (p.1 - p.2.1 + p.2.2) * (p.1 + p.2.1 - p.2.2)) :=
    ((((ha.add hb).add hc).mul (((ha.neg.add hb).add hc))).mul
      (((ha.sub hb).add hc))).mul ((ha.add hb).sub hc)
  exact (Real.continuous_sqrt.comp hpoly).div_const 4

private lemma continuous_param_integral {X : Type*} [MetricSpace X] [ProperSpace X]
    (f : X → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (l r : X → ℝ) (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun x : X => ∫ t in l x..r x, f x t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := min (l x₀ - 1) (r x₀ - 1)
  let R : ℝ := max (l x₀ + 1) (r x₀ + 1)
  let K : Set (X × ℝ) := Metric.closedBall x₀ 1 ×ˢ Icc L R
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have huc := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf.continuousOn)
  let W : ℝ := |r x₀ - l x₀| + 1
  have hW_pos : 0 < W := by dsimp [W]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (3 * W)) (by positivity)
  have hl_cont := Metric.continuousAt_iff.mp (hl.continuousAt (x := x₀))
    (min 1 (ε / (3 * M))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hl_cont
  have hr_cont := Metric.continuousAt_iff.mp (hr.continuousAt (x := x₀))
    (min 1 (ε / (3 * M))) (by positivity)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hr_cont
  refine ⟨min (min 1 δ₁) (min δ₂ δ₃), by positivity, ?_⟩
  intro x hx
  have hx1 : dist x x₀ < 1 := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
  have hxδ₁ : dist x x₀ < δ₁ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
  have hxδ₂ : dist x x₀ < δ₂ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hxδ₃ : dist x x₀ < δ₃ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hlx : |l x - l x₀| < min 1 (ε / (3 * M)) := by simpa [Real.dist_eq] using hδ₂ hxδ₂
  have hrx : |r x - r x₀| < min 1 (ε / (3 * M)) := by simpa [Real.dist_eq] using hδ₃ hxδ₃
  have hlx1 : |l x - l x₀| < 1 := lt_of_lt_of_le hlx (min_le_left _ _)
  have hrx1 : |r x - r x₀| < 1 := lt_of_lt_of_le hrx (min_le_left _ _)
  have hlxε : |l x - l x₀| < ε / (3 * M) := lt_of_lt_of_le hlx (min_le_right _ _)
  have hrxε : |r x - r x₀| < ε / (3 * M) := lt_of_lt_of_le hrx (min_le_right _ _)
  have hl0_mem : l x₀ ∈ Icc L R :=
    ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
  have hr0_mem : r x₀ ∈ Icc L R :=
    ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  have hl_mem : l x ∈ Icc L R := by
    rw [abs_lt] at hlx1
    exact ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
  have hr_mem : r x ∈ Icc L R := by
    rw [abs_lt] at hrx1
    exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  have hfx_cont : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hfx0_cont : Continuous (f x₀) := hf.comp (continuous_const.prodMk continuous_id)
  have hsplit : (∫ t in l x..r x, f x t) - (∫ t in l x₀..r x₀, f x₀ t) =
      (∫ t in l x..l x₀, f x t) + (∫ t in l x₀..r x₀, (f x t - f x₀ t)) +
      (∫ t in r x₀..r x, f x t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hfx_cont.intervalIntegrable (μ := volume) (l x) (l x₀))
      (hfx_cont.intervalIntegrable (μ := volume) (l x₀) (r x))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hfx_cont.intervalIntegrable (μ := volume) (l x₀) (r x₀))
      (hfx_cont.intervalIntegrable (μ := volume) (r x₀) (r x))
    have h3 := intervalIntegral.integral_sub
      (hfx_cont.intervalIntegrable (μ := volume) (l x₀) (r x₀))
      (hfx0_cont.intervalIntegrable (μ := volume) (l x₀) (r x₀))
    linarith
  have hbound_x : ∀ {a b : ℝ}, a ∈ Icc L R → b ∈ Icc L R →
      ∀ t ∈ uIoc a b, ‖f x t‖ ≤ M := by
    intro a b ha hb t ht
    have ht_mem : t ∈ Icc L R :=
      (Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)) (uIoc_subset_uIcc ht)
    have hK_mem : (x, t) ∈ K := ⟨Metric.mem_closedBall.mpr hx1.le, ht_mem⟩
    exact (hM₀ (x, t) hK_mem).trans (le_max_left M₀ 1)
  have hI1 : ‖∫ t in l x..l x₀, f x t‖ < ε / 3 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (hbound_x hl_mem hl0_mem)
    calc ‖∫ t in l x..l x₀, f x t‖ ≤ M * |l x₀ - l x| := hle
      _ = M * |l x - l x₀| := by rw [abs_sub_comm]
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hlxε hM_pos
      _ = ε / 3 := by field_simp
  have hI3 : ‖∫ t in r x₀..r x, f x t‖ < ε / 3 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (hbound_x hr0_mem hr_mem)
    calc ‖∫ t in r x₀..r x, f x t‖ ≤ M * |r x - r x₀| := hle
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hrxε hM_pos
      _ = ε / 3 := by field_simp
  have hI2 : ‖∫ t in l x₀..r x₀, (f x t - f x₀ t)‖ < ε / 3 := by
    have hdiff_le : ∀ t ∈ uIoc (l x₀) (r x₀), ‖f x t - f x₀ t‖ ≤ ε / (3 * W) := by
      intro t ht
      have ht_mem : t ∈ Icc L R :=
        (Icc_subset_Icc (le_min hl0_mem.1 hr0_mem.1) (max_le hl0_mem.2 hr0_mem.2))
          (uIoc_subset_uIcc ht)
      have hK1 : (x, t) ∈ K := ⟨Metric.mem_closedBall.mpr hx1.le, ht_mem⟩
      have hK2 : (x₀, t) ∈ K := ⟨Metric.mem_closedBall_self zero_le_one, ht_mem⟩
      have hd : dist (x, t) (x₀, t) < δ₁ := by
        simpa [Prod.dist_eq] using hxδ₁
      exact (hδ₁ (x, t) hK1 (x₀, t) hK2 hd).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hdiff_le
    calc ‖∫ t in l x₀..r x₀, (f x t - f x₀ t)‖
        ≤ (ε / (3 * W)) * |r x₀ - l x₀| := hle
      _ < (ε / (3 * W)) * W := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          dsimp [W]
          linarith
      _ = ε / 3 := by field_simp
  rw [dist_eq_norm, hsplit]
  calc ‖(∫ t in l x..l x₀, f x t) + (∫ t in l x₀..r x₀, (f x t - f x₀ t)) +
        (∫ t in r x₀..r x, f x t)‖
      ≤ ‖(∫ t in l x..l x₀, f x t) + (∫ t in l x₀..r x₀, (f x t - f x₀ t))‖ +
        ‖∫ t in r x₀..r x, f x t‖ := norm_add_le _ _
    _ ≤ ‖∫ t in l x..l x₀, f x t‖ + ‖∫ t in l x₀..r x₀, (f x t - f x₀ t)‖ +
        ‖∫ t in r x₀..r x, f x t‖ := by
          have hna := norm_add_le
            (∫ t in l x..l x₀, f x t) (∫ t in l x₀..r x₀, (f x t - f x₀ t))
          linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma swap_continuous_integrals (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  have hK : IsCompact (uIcc a b ×ˢ uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  exact (hf.continuousOn.integrableOn_compact hK).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma tendsto_div_integral_mul (Ψ : ℝ → ℝ → ℝ)
    (hΨ : Continuous (Function.uncurry Ψ)) (c : ℝ) :
    Tendsto (fun t : ℝ => (∫ a in c..(c * t), Ψ t a) / (t - 1))
      (𝓝[≠] 1) (𝓝 (c * Ψ 1 c)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let C : ℝ := |c| + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hcont := Metric.continuousAt_iff.mp (hΨ.continuousAt (x := (1, c)))
    (ε / C) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont
  refine ⟨δ / C, by positivity, ?_⟩
  intro t ht_ne ht_dist
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht_ne
  have ht_abs : |t - 1| < δ / C := by simpa [Real.dist_eq] using ht_dist
  have hPsi_cont : Continuous (Ψ t) := hΨ.comp (continuous_const.prodMk continuous_id)
  have hconst_int : (∫ _ in c..(c * t), Ψ 1 c) = (t - 1) * (c * Ψ 1 c) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hdiff : (∫ a in c..(c * t), Ψ t a) / (t - 1) - c * Ψ 1 c =
      (∫ a in c..(c * t), (Ψ t a - Ψ 1 c)) / (t - 1) := by
    have hsub := intervalIntegral.integral_sub
      (hPsi_cont.intervalIntegrable (μ := volume) c (c * t))
      (intervalIntegrable_const (μ := volume) (c := Ψ 1 c))
    rw [hsub, hconst_int]
    field_simp
  have hbound : ∀ a ∈ uIoc c (c * t), ‖Ψ t a - Ψ 1 c‖ ≤ ε / C := by
    intro a ha
    have ha_uIcc : a ∈ uIcc c (c * t) := uIoc_subset_uIcc ha
    have hac : |a - c| ≤ |c * t - c| := by
      rcases ha_uIcc with ⟨h1, h2⟩
      rw [abs_le]
      constructor
      · have hmin : min c (c * t) - c ≤ a - c := by linarith
        have : -|c * t - c| ≤ min c (c * t) - c := by
          rcases le_total c (c * t) with hle | hle
          · rw [min_eq_left hle]; linarith [abs_nonneg (c * t - c)]
          · rw [min_eq_right hle, abs_of_nonpos (by linarith)]; linarith
        linarith
      · have hmax : a - c ≤ max c (c * t) - c := by linarith
        have : max c (c * t) - c ≤ |c * t - c| := by
          rcases le_total c (c * t) with hle | hle
          · rw [max_eq_right hle, abs_of_nonneg (by linarith)]
          · rw [max_eq_left hle]; linarith [abs_nonneg (c * t - c)]
        linarith
    have hac_lt : |a - c| < δ := by
      have h1 : |c * t - c| = |c| * |t - 1| := by
        rw [show c * t - c = c * (t - 1) by ring, abs_mul]
      calc |a - c| ≤ |c| * |t - 1| := hac.trans_eq h1
        _ ≤ C * |t - 1| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
        _ < C * (δ / C) := mul_lt_mul_of_pos_left ht_abs hC_pos
        _ = δ := by field_simp
    have ht_lt : |t - 1| < δ := by
      calc |t - 1| < δ / C := ht_abs
        _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ_pos.le zero_lt_one
            (by dsimp [C]; linarith [abs_nonneg c])
        _ = δ := div_one δ
    have hd : dist (t, a) (1, c) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using ht_lt, by simpa [Real.dist_eq] using hac_lt⟩
    simpa [Real.dist_eq] using (hδ hd).le
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.dist_eq, hdiff, abs_div]
  have hnum : |∫ a in c..(c * t), (Ψ t a - Ψ 1 c)| ≤ (ε / C) * (|c| * |t - 1|) := by
    have h1 : |c * t - c| = |c| * |t - 1| := by
      rw [show c * t - c = c * (t - 1) by ring, abs_mul]
    simpa [Real.norm_eq_abs, h1] using hint_le
  rw [div_lt_iff₀ (abs_pos.mpr hne)]
  calc |∫ a in c..(c * t), (Ψ t a - Ψ 1 c)|
      ≤ (ε / C) * |c| * |t - 1| := by linarith
    _ < (ε / C) * C * |t - 1| := by
        apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hne)
        apply mul_lt_mul_of_pos_left _ (by positivity)
        dsimp [C]
        linarith
    _ = ε * |t - 1| := by field_simp

private noncomputable def Φ (n u v a : ℝ) : ℝ :=
  ∫ b in u..(n * u), ∫ c in v..(n * v), heron a b c

private noncomputable def boxH (n u v w : ℝ) : ℝ :=
  ∫ a in u..(n * u), Φ n v w a

private lemma continuous_inner (n : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ c in p.1.1..(n * p.1.1), heron p.1.2 p.2 c) := by
  refine continuous_param_integral
    (fun q : (ℝ × ℝ) × ℝ => fun c : ℝ => heron q.1.2 q.2 c) ?_
    (fun q => q.1.1) (fun q => n * q.1.1)
    (continuous_fst.comp continuous_fst)
    (continuous_const.mul (continuous_fst.comp continuous_fst))
  have h1 : Continuous (fun r : ((ℝ × ℝ) × ℝ) × ℝ => (r.1.1.2, r.1.2, r.2)) :=
    (continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact continuous_heron.comp h1

private lemma continuous_Φ (n : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => Φ n p.1.1 p.1.2 p.2) := by
  refine continuous_param_integral
    (fun q : (ℝ × ℝ) × ℝ => fun b : ℝ => ∫ c in q.1.2..(n * q.1.2), heron q.2 b c) ?_
    (fun q => q.1.1) (fun q => n * q.1.1)
    (continuous_fst.comp continuous_fst)
    (continuous_const.mul (continuous_fst.comp continuous_fst))
  have h1 : Continuous (fun r : ((ℝ × ℝ) × ℝ) × ℝ => ((r.1.1.2, r.1.2), r.2)) :=
    ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  exact (continuous_inner n).comp h1

private lemma boxH_comm12 (n u v w : ℝ) : boxH n u v w = boxH n v u w := by
  unfold boxH Φ
  have hcont : Continuous (Function.uncurry
      (fun a b : ℝ => ∫ c in w..(n * w), heron a b c)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((w, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (continuous_inner n).comp h1
  rw [swap_continuous_integrals _ hcont]
  apply intervalIntegral.integral_congr
  intro b _
  apply intervalIntegral.integral_congr
  intro a _
  apply intervalIntegral.integral_congr
  intro c _
  exact heron_comm12 a b c

private lemma Φ_comm (n v w a : ℝ) : Φ n v w a = Φ n w v a := by
  unfold Φ
  have hcont : Continuous (Function.uncurry (fun b c : ℝ => heron a b c)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (a, p.1, p.2)) :=
      continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
    exact continuous_heron.comp h1
  rw [swap_continuous_integrals _ hcont]
  apply intervalIntegral.integral_congr
  intro c _
  apply intervalIntegral.integral_congr
  intro b _
  exact heron_comm23 a b c

private lemma boxH_comm23 (n u v w : ℝ) : boxH n u v w = boxH n u w v := by
  unfold boxH
  apply intervalIntegral.integral_congr
  intro a _
  exact Φ_comm n v w a

private lemma integral_mul_scale (f : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) (n : ℝ) :
    (∫ x in t..(n * t), f x) = t * ∫ u in (1 : ℝ)..n, f (t * u) := by
  have h := intervalIntegral.integral_comp_mul_left (a := (1 : ℝ)) (b := n) f ht
  simp only [mul_one, mul_comm t n, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

private lemma boxH_scale (n : ℝ) {t : ℝ} (ht : 0 < t) :
    boxH n t t t = t ^ 5 * boxH n 1 1 1 := by
  have hne : t ≠ 0 := ht.ne'
  unfold boxH Φ
  rw [integral_mul_scale _ hne n]
  have h1 : ∀ a : ℝ,
      (∫ b in t..(n * t), ∫ c in t..(n * t), heron (t * a) b c) =
      t ^ 4 * (∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c) := by
    intro a
    rw [integral_mul_scale _ hne n]
    have h2 : ∀ b : ℝ,
        (∫ c in t..(n * t), heron (t * a) (t * b) c) =
        t ^ 3 * (∫ c in (1 : ℝ)..n, heron a b c) := by
      intro b
      rw [integral_mul_scale _ hne n]
      have h3 : (fun c : ℝ => heron (t * a) (t * b) (t * c)) =
          fun c : ℝ => t ^ 2 * heron a b c := by
        funext c
        exact heron_scale t a b c
      rw [h3, intervalIntegral.integral_const_mul]
      ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    ring
  simp_rw [h1, intervalIntegral.integral_const_mul]
  have h11 : n * 1 = n := mul_one n
  simp only [h11]
  ring

private lemma Φ_symm_arg (n z : ℝ) :
    Φ n 1 1 z = ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b z := by
  unfold Φ
  simp only [mul_one]
  apply intervalIntegral.integral_congr
  intro a _
  apply intervalIntegral.integral_congr
  intro b _
  rw [heron_comm13, heron_comm12]

private lemma step_tendsto (n : ℝ) (u v : ℝ → ℝ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : u 1 = 1) (hv1 : v 1 = 1) :
    Tendsto (fun t : ℝ => (boxH n t (u t) (v t) - boxH n 1 (u t) (v t)) / (t - 1))
      (𝓝[≠] 1) (𝓝 (n * Φ n 1 1 n - Φ n 1 1 1)) := by
  let Ψ : ℝ → ℝ → ℝ := fun t a => Φ n (u t) (v t) a
  have hΨ : Continuous (Function.uncurry Ψ) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((u p.1, v p.1), p.2)) :=
      ((hu.comp continuous_fst).prodMk (hv.comp continuous_fst)).prodMk continuous_snd
    exact (continuous_Φ n).comp h1
  have hsplit : ∀ t : ℝ,
      (boxH n t (u t) (v t) - boxH n 1 (u t) (v t)) / (t - 1) =
        (∫ a in n..(n * t), Ψ t a) / (t - 1) - (∫ a in (1 : ℝ)..t, Ψ t a) / (t - 1) := by
    intro t
    have hPsi_t : Continuous (Ψ t) := hΨ.comp (continuous_const.prodMk continuous_id)
    unfold boxH
    simp only [mul_one]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hPsi_t.intervalIntegrable (μ := volume) 1 t)
      (hPsi_t.intervalIntegrable (μ := volume) t (n * t))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hPsi_t.intervalIntegrable (μ := volume) 1 n)
      (hPsi_t.intervalIntegrable (μ := volume) n (n * t))
    have heq : (∫ a in t..(n * t), Ψ t a) - (∫ a in (1 : ℝ)..n, Ψ t a) =
        (∫ a in n..(n * t), Ψ t a) - (∫ a in (1 : ℝ)..t, Ψ t a) := by linarith
    change ((∫ a in t..(n * t), Ψ t a) - (∫ a in (1 : ℝ)..n, Ψ t a)) / (t - 1) = _
    rw [heq, sub_div]
  simp_rw [hsplit]
  have hlim_n := tendsto_div_integral_mul Ψ hΨ n
  have hlim_1 := tendsto_div_integral_mul Ψ hΨ 1
  simp only [one_mul, Ψ, hu1, hv1] at hlim_n hlim_1
  exact hlim_n.sub hlim_1

private lemma heron_homogeneous_volume (n : ℝ) (_hn : 1 < n) :
    5 * (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c) =
      3 * (n * (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b n) -
        (∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, heron a b 1)) := by
  let V : ℝ := boxH n 1 1 1
  have hV_eq : V = ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n, heron a b c := by
    unfold V boxH Φ
    simp only [mul_one]
  have hlhs : Tendsto (fun t : ℝ => (boxH n t t t - boxH n 1 1 1) / (t - 1))
      (𝓝[≠] 1) (𝓝 (5 * V)) := by
    have hpoly : Tendsto (fun t : ℝ => (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) * V)
        (𝓝[≠] 1) (𝓝 (5 * V)) := by
      have hc : Continuous (fun t : ℝ => (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) * V) := by fun_prop
      have hval : ((1 : ℝ) ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1) * V = 5 * V := by ring
      rw [← hval]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hpoly.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht ht_ne
    have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht_ne
    rw [boxH_scale n ht]
    change (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) * V = (t ^ 5 * V - V) / (t - 1)
    rw [eq_div_iff hne]
    ring
  have hrhs : Tendsto (fun t : ℝ => (boxH n t t t - boxH n 1 1 1) / (t - 1))
      (𝓝[≠] 1) (𝓝 (3 * (n * Φ n 1 1 n - Φ n 1 1 1))) := by
    have ht1 := step_tendsto n id id continuous_id continuous_id rfl rfl
    have ht2 := step_tendsto n (fun _ => 1) id continuous_const continuous_id rfl rfl
    have ht3 := step_tendsto n (fun _ => 1) (fun _ => 1) continuous_const continuous_const rfl rfl
    have hsum := (ht1.add ht2).add ht3
    have h3 : (n * Φ n 1 1 n - Φ n 1 1 1) + (n * Φ n 1 1 n - Φ n 1 1 1) +
        (n * Φ n 1 1 n - Φ n 1 1 1) = 3 * (n * Φ n 1 1 n - Φ n 1 1 1) := by ring
    rw [h3] at hsum
    refine hsum.congr fun t => ?_
    dsimp only [id_eq]
    have hswap1 : boxH n 1 t t = boxH n t 1 t := boxH_comm12 n 1 t t
    have hswap2 : boxH n 1 1 t = boxH n t 1 1 :=
      (boxH_comm23 n 1 1 t).trans (boxH_comm12 n 1 t 1)
    rw [← hswap1, ← hswap2]
    ring
  have heq := tendsto_nhds_unique hlhs hrhs
  rwa [hV_eq, Φ_symm_arg n n, Φ_symm_arg n 1] at heq

end OMA.P_mo_277035_R1_H1

theorem OMA.solution : OMA.R_mo_277035_R1.H1 :=
  OMA.P_mo_277035_R1_H1.heron_homogeneous_volume
