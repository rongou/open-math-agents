import OMAStatements.S_mo_392819
import Mathlib

open Filter Topology MeasureTheory

theorem OMA.S_mo_392819.key {𝕜 : Type} [RCLike 𝕜] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A S B R : H →L[𝕜] H) (q : ℝ)
    (hA : ‖A‖ ≤ 1) (hq : ‖B‖ ≤ q) (hq1 : q ≤ 1) :
    (1 - q ^ 2) * ‖S - R‖ ≤
      ‖S - R + A * S * ContinuousLinearMap.adjoint A - B * R * ContinuousLinearMap.adjoint B‖
        + 2 * ‖S‖ * ‖B - A‖ := by
  have hq0 : 0 ≤ q := le_trans (norm_nonneg _) hq
  have hid : S - R = (S - R + A * S * ContinuousLinearMap.adjoint A
        - B * R * ContinuousLinearMap.adjoint B)
      - B * (S - R) * ContinuousLinearMap.adjoint B
      - (A - B) * S * ContinuousLinearMap.adjoint A
      - B * S * ContinuousLinearMap.adjoint (A - B) := by
    rw [map_sub]
    noncomm_ring
  have hadj : ∀ X : H →L[𝕜] H, ‖ContinuousLinearMap.adjoint X‖ = ‖X‖ := fun X =>
    LinearIsometryEquiv.norm_map _ X
  have hAB : ‖A - B‖ = ‖B - A‖ := norm_sub_rev A B
  have h1 : ‖B * (S - R) * ContinuousLinearMap.adjoint B‖ ≤ q ^ 2 * ‖S - R‖ := by
    calc ‖B * (S - R) * ContinuousLinearMap.adjoint B‖
        ≤ ‖B‖ * ‖S - R‖ * ‖ContinuousLinearMap.adjoint B‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖B‖ * ‖B‖ * ‖S - R‖ := by rw [hadj]; ring
      _ ≤ q * q * ‖S - R‖ := by
          have := mul_le_mul hq hq (norm_nonneg _) hq0
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = q ^ 2 * ‖S - R‖ := by ring
  have h2 : ‖(A - B) * S * ContinuousLinearMap.adjoint A‖ ≤ ‖S‖ * ‖B - A‖ := by
    calc ‖(A - B) * S * ContinuousLinearMap.adjoint A‖
        ≤ ‖A - B‖ * ‖S‖ * ‖ContinuousLinearMap.adjoint A‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖S‖ * ‖B - A‖) * ‖A‖ := by rw [hadj, hAB]; ring
      _ ≤ (‖S‖ * ‖B - A‖) * 1 :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖S‖ * ‖B - A‖ := by ring
  have h3 : ‖B * S * ContinuousLinearMap.adjoint (A - B)‖ ≤ ‖S‖ * ‖B - A‖ := by
    calc ‖B * S * ContinuousLinearMap.adjoint (A - B)‖
        ≤ ‖B‖ * ‖S‖ * ‖ContinuousLinearMap.adjoint (A - B)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖B‖ * (‖S‖ * ‖B - A‖) := by rw [hadj, hAB]; ring
      _ ≤ 1 * (‖S‖ * ‖B - A‖) :=
          mul_le_mul_of_nonneg_right (hq.trans hq1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖S‖ * ‖B - A‖ := by ring
  have h4 : ‖S - R‖ ≤ ‖S - R + A * S * ContinuousLinearMap.adjoint A
        - B * R * ContinuousLinearMap.adjoint B‖
      + ‖B * (S - R) * ContinuousLinearMap.adjoint B‖
      + ‖(A - B) * S * ContinuousLinearMap.adjoint A‖
      + ‖B * S * ContinuousLinearMap.adjoint (A - B)‖ := by
    have n1 := norm_sub_le (S - R + A * S * ContinuousLinearMap.adjoint A
        - B * R * ContinuousLinearMap.adjoint B
      - B * (S - R) * ContinuousLinearMap.adjoint B
      - (A - B) * S * ContinuousLinearMap.adjoint A) (B * S * ContinuousLinearMap.adjoint (A - B))
    have n2 := norm_sub_le (S - R + A * S * ContinuousLinearMap.adjoint A
        - B * R * ContinuousLinearMap.adjoint B
      - B * (S - R) * ContinuousLinearMap.adjoint B) ((A - B) * S * ContinuousLinearMap.adjoint A)
    have n3 := norm_sub_le (S - R + A * S * ContinuousLinearMap.adjoint A
        - B * R * ContinuousLinearMap.adjoint B) (B * (S - R) * ContinuousLinearMap.adjoint B)
    rw [← hid] at n1
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_392819.main := by
  intro 𝕜 _ H _ _ _ Ω _ μ _ A S Ah St hA h1 h2 ε hε
  set a : ℝ := ‖A‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set q : ℝ := (1 + a) / 2 with hq
  have hq1 : q < 1 := by rw [hq]; linarith
  have hqa : a < q := by rw [hq]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hc : 0 < 1 - q ^ 2 := by nlinarith
  set η : ℝ := (1 - q ^ 2) * ε / 2 with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  set δ : ℝ := min (q - a) (η / (2 * ‖S‖ + 1)) with hδ
  have hS : 0 < 2 * ‖S‖ + 1 := by positivity
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (by linarith) (div_pos hη0 hS)
  have hsub : ∀ T, {ω | ε ≤ ‖S - St T ω‖} ⊆ {ω | δ ≤ ‖Ah T ω - A‖} ∪ {ω | η ≤
        ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} := by
    intro T ω hω
    have hω' : ε ≤ ‖S - St T ω‖ := hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have hc1 : ‖Ah T ω - A‖ < δ := not_le.mp hcon.1
    have hc2 : ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖ < η := not_le.mp hcon.2
    have hB : ‖Ah T ω‖ ≤ q := by
      have : ‖Ah T ω‖ ≤ ‖Ah T ω - A‖ + ‖A‖ := by
        simpa using norm_add_le (Ah T ω - A) A
      have h3 : δ ≤ q - a := min_le_left _ _
      linarith
    have hkey := OMA.S_mo_392819.key A S (Ah T ω) (St T ω) q hA.le hB hq1.le
    have h4 : δ ≤ η / (2 * ‖S‖ + 1) := min_le_right _ _
    have h5 : 2 * ‖S‖ * ‖Ah T ω - A‖ ≤ η := by
      have h6 : ‖Ah T ω - A‖ * (2 * ‖S‖ + 1) ≤ η := by
        have := (le_div_iff₀ hS).mp (hc1.le.trans h4)
        exact this
      nlinarith [norm_nonneg (Ah T ω - A), norm_nonneg S]
    have h7 : (1 - q ^ 2) * ε ≤ (1 - q ^ 2) * ‖S - St T ω‖ :=
      mul_le_mul_of_nonneg_left hω' hc.le
    have h8 : 2 * η = (1 - q ^ 2) * ε := by rw [hη]; ring
    linarith
  have hlim := (h1 δ hδ0).add (h2 η hη0)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun T => by simp) (fun T => ?_)
  exact (measure_mono (hsub T)).trans (measure_union_le _ _)
