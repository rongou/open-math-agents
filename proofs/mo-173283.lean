import OMAStatements.S_mo_173283
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_173283.main := by
  intro T f φ hf hpos hφ hineq t0 ht0
  have hT : 0 ≤ T := ht0.1.trans ht0.2
  set F : ℝ → ℝ := fun s => sSup (f '' Icc 0 s) with hFdef
  have hbdd : ∀ s ∈ Icc 0 T, BddAbove (f '' Icc 0 s) := fun s hs =>
    (isCompact_Icc.bddAbove_image (hf.mono (Icc_subset_Icc le_rfl hs.2)))
  have hle : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 s, f u ≤ F s := fun s hs u hu =>
    le_csSup (hbdd s hs) (mem_image_of_mem f hu)
  have hFnn : ∀ s ∈ Icc 0 T, 0 ≤ F s := fun s hs =>
    (hpos 0 ⟨le_rfl, hT⟩).trans (hle s hs 0 ⟨le_rfl, hs.1⟩)
  have hmono : MonotoneOn F (Icc 0 T) := by
    intro a ha b hb hab
    exact csSup_le_csSup (hbdd b hb) ⟨f 0, mem_image_of_mem f ⟨le_rfl, ha.1⟩⟩
      (image_mono (Icc_subset_Icc le_rfl hab))
  have hFT : ∀ s ∈ Icc 0 T, F s ≤ F T := fun s hs =>
    hmono hs ⟨hT, le_rfl⟩ hs.2
  have hFint : IntegrableOn F (Icc 0 T) := hmono.integrableOn_isCompact isCompact_Icc
  have hbound : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ‖F s‖ ≤ F T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn s hs)]
    exact hFT s hs
  have hint1 : IntegrableOn (fun s => φ s * F s) (Icc 0 T) :=
    Integrable.mul_bdd hφ hFint.aestronglyMeasurable hbound
  have hint2 : IntegrableOn (fun s => |φ s| * F s) (Icc 0 T) :=
    Integrable.mul_bdd hφ.abs hFint.aestronglyMeasurable hbound
  have hφabs : IntegrableOn (fun s => |φ s|) (Icc 0 T) := hφ.abs
  -- interval integrability on subintervals
  have ii : ∀ {g : ℝ → ℝ}, IntegrableOn g (Icc 0 T) → ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T →
      IntervalIntegrable g volume a b := by
    intro g hg a b ha hb
    refine (hg.mono_set ?_).intervalIntegrable
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with hx | hx
    · exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    · exact ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩
  -- key inequality
  have hkey : ∀ t ∈ Icc 0 T, F t ≤ ∫ s in (0)..t, |φ s| * F s := by
    intro t ht
    refine csSup_le ⟨f 0, mem_image_of_mem f ⟨le_rfl, ht.1⟩⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    calc f u ≤ ∫ s in (0)..u, φ s * F s := hineq u huT
      _ ≤ ∫ s in (0)..u, |φ s| * F s := by
          apply intervalIntegral.integral_mono_on hu.1 (ii hint1 0 u h0 huT)
            (ii hint2 0 u h0 huT)
          intro s hs
          exact mul_le_mul_of_nonneg_right (le_abs_self _)
            (hFnn s ⟨hs.1, hs.2.trans huT.2⟩)
      _ ≤ ∫ s in (0)..t, |φ s| * F s := by
          apply intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
          · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
            refine Filter.Eventually.of_forall (fun s hs => ?_)
            exact mul_nonneg (abs_nonneg _) (hFnn s ⟨hs.1.le, hs.2.trans ht.2⟩)
          · exact ii hint2 0 t h0 ht
  -- one step
  have hstep : ∀ a ∈ Icc 0 T, F a = 0 → ∀ t ∈ Icc a T,
      ∫ s in a..t, |φ s| ≤ 1 / 2 → F t = 0 := by
    intro a ha hFa t ht hsmall
    have htT : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2⟩
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hz : ∫ s in (0)..a, |φ s| * F s = 0 := by
      have : ∫ s in (0)..a, |φ s| * F s = ∫ s in (0)..a, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ha.1] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ha.2⟩
        have : F s = 0 := le_antisymm (hFa ▸ hmono hsT ha hs.2) (hFnn s hsT)
        simp [this]
      rw [this, intervalIntegral.integral_zero]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (ii hint2 0 a h0 ha) (ii hint2 a t ha htT)
    have hub : ∫ s in a..t, |φ s| * F s ≤ ∫ s in a..t, |φ s| * F t := by
      apply intervalIntegral.integral_mono_on ht.1 (ii hint2 a t ha htT)
        ((ii hφabs a t ha htT).mul_const _)
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨ha.1.trans hs.1, hs.2.trans ht.2⟩
      exact mul_le_mul_of_nonneg_left (hmono hsT htT hs.2) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const] at hub
    have hk := hkey t htT
    have hFt := hFnn t htT
    have : (∫ s in a..t, |φ s|) * F t ≤ 1 / 2 * F t := mul_le_mul_of_nonneg_right hsmall hFt
    linarith
  -- uniform continuity of the primitive of |φ|
  have hcont : ContinuousOn (fun x => ∫ s in (0)..x, |φ s|) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
      (μ := volume) (f := fun s => |φ s|) (by rw [uIcc_of_le hT]; exact hφabs)
    rwa [uIcc_of_le hT] at this
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (1 / 2) (by norm_num)
  have hind : ∀ n : ℕ, F (min (n * (δ / 2)) T) = 0 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT]
      have h1 := hkey 0 ⟨le_rfl, hT⟩
      simp at h1
      exact le_antisymm h1 (hFnn 0 ⟨le_rfl, hT⟩)
    | succ n ih =>
      have hmem : ∀ x : ℝ, 0 ≤ x → min x T ∈ Icc 0 T := fun x hx =>
        ⟨le_min hx hT, min_le_right _ _⟩
      have hn0 : (0:ℝ) ≤ n * (δ / 2) := by positivity
      have hn1 : (0:ℝ) ≤ (n + 1 : ℕ) * (δ / 2) := by positivity
      apply hstep _ (hmem _ hn0) ih
      · refine ⟨min_le_min_right _ ?_, min_le_right _ _⟩
        push_cast; nlinarith
      · have hd := hδ' _ (hmem _ hn1) _ (hmem _ hn0) (by
          rw [Real.dist_eq]
          have h1 : min ((n + 1 : ℕ) * (δ / 2)) T - min (n * (δ / 2)) T ≤ δ / 2 := by
            push_cast
            rcases le_total ((n + 1) * (δ / 2)) T with h | h
            · rw [min_eq_left h, min_eq_left (by nlinarith)]; nlinarith
            · rw [min_eq_right h]
              rcases le_total (n * (δ / 2)) T with h' | h'
              · rw [min_eq_left h']; nlinarith
              · rw [min_eq_right h']; linarith
          have h2 : min (n * (δ / 2)) T ≤ min ((n + 1 : ℕ) * (δ / 2)) T := by
            apply min_le_min_right; push_cast; nlinarith
          rw [abs_of_nonneg (by linarith)]
          linarith)
        rw [Real.dist_eq] at hd
        rw [intervalIntegral.integral_interval_sub_left] at hd
        · exact (le_abs_self _).trans hd.le
        · exact ii hφabs 0 _ ⟨le_rfl, hT⟩ (hmem _ hn1)
        · exact ii hφabs 0 _ ⟨le_rfl, hT⟩ (hmem _ hn0)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / (δ / 2))
  have hnT : T ≤ n * (δ / 2) := by
    rwa [div_le_iff₀ (by positivity)] at hn
  have hF0 := hind n
  rw [min_eq_right hnT] at hF0
  have := hle T ⟨hT, le_rfl⟩ t0 ht0
  exact le_antisymm (hF0 ▸ this) (hpos t0 ht0)
