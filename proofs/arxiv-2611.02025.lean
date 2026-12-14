import OMAStatements.S_arxiv_2611_02025
import Mathlib

theorem opus41_a2611_lower (a z₁ z₂ : ℝ) (ha : 0 < a) (hz1 : 0 < z₁) (hz1a : z₁ < a)
    (hsq : z₁ ^ 2 = a ^ 2 / 2) (hz2 : 0 ≤ z₂) :
    2 * z₁ ≤ OMA.S_arxiv_2611_02025.F a z₁ z₂ := by
  unfold OMA.S_arxiv_2611_02025.F
  rcases le_or_gt (a ^ 2 - z₁ ^ 2 - z₂ ^ 2) 0 with h | h
  · rw [max_eq_right h, zero_div]
    have : z₁ ≤ z₂ := by nlinarith
    linarith
  · rw [max_eq_left h.le]
    have hz21 : z₂ < z₁ := by nlinarith
    rcases le_or_gt (a / 2) z₂ with h2 | h2
    · rw [max_eq_left h2]
      have hz2p : 0 < z₂ := by linarith
      have : z₁ ≤ z₂ + (a ^ 2 - z₁ ^ 2 - z₂ ^ 2) / z₂ := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hz2p]
        nlinarith
      linarith
    · rw [max_eq_right h2.le]
      have : z₁ ≤ z₂ + (a ^ 2 - z₁ ^ 2 - z₂ ^ 2) / (a / 2) := by
        rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg hz2 (sub_nonneg.mpr h2.le)]
      linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε a
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  set s := Real.sqrt 2 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hss : s ^ 2 = 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by nlinarith
  set z₁ := a / s with hz
  have hz1 : 0 < z₁ := div_pos ha hs0
  have hzs : z₁ * s = a := by rw [hz]; field_simp
  have hsq : z₁ ^ 2 = a ^ 2 / 2 := by
    rw [← hzs]
    nlinarith [hss]
  have hz1a : z₁ < a := by rw [← hzs]; nlinarith
  have htwo : s * a = 2 * z₁ := by rw [← hzs]; nlinarith [hss]
  have hF : OMA.S_arxiv_2611_02025.F a z₁ z₁ = s * a := by
    unfold OMA.S_arxiv_2611_02025.F
    have : a ^ 2 - z₁ ^ 2 - z₁ ^ 2 = 0 := by rw [hsq]; ring
    rw [this, max_self, zero_div, htwo]
    ring
  have hΦ : OMA.S_arxiv_2611_02025.Φ₁ a z₁ = s * a := by
    unfold OMA.S_arxiv_2611_02025.Φ₁
    have : a ^ 2 - z₁ ^ 2 = z₁ ^ 2 := by rw [hsq]; ring
    rw [this, Real.sqrt_sq hz1.le, htwo]
    ring
  refine ⟨⟨⟨z₁, Set.mem_Ici.mpr hz1.le, hF⟩, ?_⟩, hF, ⟨⟨z₁, ⟨hz1.le, hz1a.le⟩, hΦ⟩, ?_⟩, hΦ⟩
  · rintro y ⟨z₂, hz2, rfl⟩
    rw [htwo]
    exact opus41_a2611_lower a z₁ z₂ ha hz1 hz1a hsq hz2
  · rintro y ⟨z, ⟨hz0, hza⟩, rfl⟩
    unfold OMA.S_arxiv_2611_02025.Φ₁
    set w := Real.sqrt (a ^ 2 - z ^ 2) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hww : w ^ 2 = a ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    rw [htwo]
    nlinarith [sq_nonneg (z - w), sq_nonneg (z + w - 2 * z₁)]
