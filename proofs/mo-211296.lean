import OMAStatements.S_mo_211296
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_211296

private theorem one_sub_cos_eq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
  rw [h1, Real.cos_two_mul]
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  linarith

private theorem abs_one_sub_cos_le (x : ℝ) :
    |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  rw [one_sub_cos_eq]
  have hnn : 0 ≤ 2 * Real.sin (x / 2) ^ 2 := by positivity
  rw [abs_of_nonneg hnn]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)),
      abs_nonneg (x / 2)]
  nlinarith

private theorem tendsto_sin_div_nhdsWithin :
    Filter.Tendsto (fun ε : ℝ => Real.sin ε / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
  have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)
  have h1 := hd.mono_left hsub
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h1
  convert h1 using 1
  ext ε
  ring

theorem OMA.solution : type_of% @OMA.S_mo_211296.main := by
  have hS2 : ∀ t s : ℝ, normSq3 (F t s) = 1 ∧ normSq3 (G t s) = 1 := by
    intro t s
    constructor
    · unfold normSq3 F
      have ht := Real.sin_sq_add_cos_sq t
      have hs := Real.sin_sq_add_cos_sq s
      nlinarith
    · unfold normSq3 G
      have ht := Real.sin_sq_add_cos_sq t
      have hs := Real.sin_sq_add_cos_sq s
      nlinarith
  have hF0 : ∀ t : ℝ, F t 0 = G t 0 := by
    intro t; simp [F, G]
  have h0G : ∀ s : ℝ, F 0 s = G 0 s := by
    intro s; simp [F, G]
  have hdist : ∀ t s : ℝ,
      dist3 (F t s) (G t s) =
        Real.sqrt ((Real.sin t * (1 - Real.cos s)) ^ 2 +
                   (Real.sin s * (1 - Real.cos t)) ^ 2) := by
    intro t s
    unfold dist3 normSq3 F G
    congr 1
    ring
  have hbound : ∀ t s : ℝ,
      dist3 (F t s) (G t s) ≤ (1 / 2 : ℝ) * |s * t| * (|s| + |t|) := by
    intro t s
    rw [hdist]
    have hnn : 0 ≤ (1 / 2 : ℝ) * |s * t| * (|s| + |t|) := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hnn, ?_⟩
    have h1 : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
    have h2 : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
    have h3 : |1 - Real.cos s| ≤ s ^ 2 / 2 := abs_one_sub_cos_le s
    have h4 : |1 - Real.cos t| ≤ t ^ 2 / 2 := abs_one_sub_cos_le t
    have hsq1 : (Real.sin t * (1 - Real.cos s)) ^ 2 ≤ (|t| * (s ^ 2 / 2)) ^ 2 := by
      have ha : |Real.sin t * (1 - Real.cos s)| ≤ |t| * (s ^ 2 / 2) := by
        rw [abs_mul]
        exact mul_le_mul h1 h3 (abs_nonneg _) (abs_nonneg _)
      nlinarith [sq_abs (Real.sin t * (1 - Real.cos s)),
        abs_nonneg (Real.sin t * (1 - Real.cos s))]
    have hsq2 : (Real.sin s * (1 - Real.cos t)) ^ 2 ≤ (|s| * (t ^ 2 / 2)) ^ 2 := by
      have ha : |Real.sin s * (1 - Real.cos t)| ≤ |s| * (t ^ 2 / 2) := by
        rw [abs_mul]
        exact mul_le_mul h2 h4 (abs_nonneg _) (abs_nonneg _)
      nlinarith [sq_abs (Real.sin s * (1 - Real.cos t)),
        abs_nonneg (Real.sin s * (1 - Real.cos t))]
    have hexp : ((1 / 2 : ℝ) * |s * t| * (|s| + |t|)) ^ 2 =
        (|t| * (s ^ 2 / 2)) ^ 2 + (|s| * (t ^ 2 / 2)) ^ 2 +
          (1 / 2 : ℝ) * (s ^ 2 * t ^ 2 * (|s| * |t|)) := by
      have hst : |s * t| ^ 2 = s ^ 2 * t ^ 2 := by rw [sq_abs]; ring
      have hss : |s| ^ 2 = s ^ 2 := sq_abs s
      have htt : |t| ^ 2 = t ^ 2 := sq_abs t
      calc ((1 / 2 : ℝ) * |s * t| * (|s| + |t|)) ^ 2
          = (1 / 4 : ℝ) * |s * t| ^ 2 * (|s| ^ 2 + 2 * (|s| * |t|) + |t| ^ 2) := by ring
        _ = (1 / 4 : ℝ) * (s ^ 2 * t ^ 2) * (s ^ 2 + 2 * (|s| * |t|) + t ^ 2) := by
            rw [hst, hss, htt]
        _ = (1 / 4 : ℝ) * (|t| ^ 2 * s ^ 4 + |s| ^ 2 * t ^ 4) +
            (1 / 2 : ℝ) * (s ^ 2 * t ^ 2 * (|s| * |t|)) := by rw [hss, htt]; ring
        _ = (|t| * (s ^ 2 / 2)) ^ 2 + (|s| * (t ^ 2 / 2)) ^ 2 +
            (1 / 2 : ℝ) * (s ^ 2 * t ^ 2 * (|s| * |t|)) := by ring
    have hrem : 0 ≤ (1 / 2 : ℝ) * (s ^ 2 * t ^ 2 * (|s| * |t|)) := by positivity
    linarith
  have hlim : Filter.Tendsto (fun ε : ℝ => dist3 (F ε ε) (G ε ε) / ε ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt 2)) := by
    have hsin1 := tendsto_sin_div_nhdsWithin
    have hhalf : Filter.Tendsto (fun ε : ℝ => ε / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun ε : ℝ => ε / 2) := continuous_id.div_const 2
        have h1 : Filter.Tendsto (fun ε : ℝ => ε / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) / 2)) :=
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact half_pos (Set.mem_Ioi.mp hε)
    have hsin2 : Filter.Tendsto (fun ε : ℝ => Real.sin (ε / 2) / (ε / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := hsin1.comp hhalf
    have hprod : Filter.Tendsto
        (fun ε : ℝ => Real.sqrt 2 * (|Real.sin ε / ε| * ((1 / 2 : ℝ) * (Real.sin (ε / 2) / (ε / 2)) ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.sqrt 2 * (|(1 : ℝ)| * ((1 / 2 : ℝ) * (1 : ℝ) ^ 2)))) := by
      refine Filter.Tendsto.const_mul (Real.sqrt 2) ?_
      exact (continuous_abs.continuousAt.tendsto.comp hsin1).mul
        ((hsin2.pow 2).const_mul (1 / 2 : ℝ))
    have htarget : Real.sqrt 2 * (|(1 : ℝ)| * ((1 / 2 : ℝ) * (1 : ℝ) ^ 2)) = 1 / Real.sqrt 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      rw [abs_one]
      field_simp
      linarith
    rw [htarget] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hεne : ε ≠ 0 := hε0.ne'
    rw [hdist]
    have hinner : (Real.sin ε * (1 - Real.cos ε)) ^ 2 + (Real.sin ε * (1 - Real.cos ε)) ^ 2 =
        2 * (Real.sin ε * (1 - Real.cos ε)) ^ 2 := by ring
    rw [hinner, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, abs_mul]
    rw [one_sub_cos_eq]
    have hnn : 0 ≤ 2 * Real.sin (ε / 2) ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    rw [abs_div, abs_of_pos hε0]
    field_simp
  exact ⟨hS2, hF0, h0G, hdist, hbound, hlim⟩
