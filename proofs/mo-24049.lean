import OMAStatements.S_mo_24049
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hswap hneg hS hN hβ u hint a
  have hu : ∀ z : ℝ, u z + u (-z) = (1 - β) * z ^ 2 := by
    intro z
    simp only [u]
    rcases lt_trichotomy z 0 with hz | hz | hz
    · have h1 : ¬ (0 < z) := not_lt.2 hz.le
      have h2 : 0 < -z := by linarith
      rw [if_neg h1, if_pos h2]; ring
    · subst hz; simp
    · have h1 : ¬ (0 < -z) := by linarith
      rw [if_pos hz, if_neg h1]; ring
  have key : ∀ b : ℝ, ∃ G : Ω → ℝ, Integrable G μ ∧
      ∫ w, G w ∂μ = 4 * ∫ w, u (b * X w + (1 - b) * Y w) ∂μ ∧
      ∀ w, G w = (1 - β) * ((b * X w + (1 - b) * Y w) ^ 2 + (b * Y w + (1 - b) * X w) ^ 2) := by
    intro b
    have i1 := hint b
    have i2 : Integrable (fun w => u (b * X (neg w) + (1 - b) * Y (neg w))) μ :=
      (hneg.integrable_comp_emb neg.measurableEmbedding).2 i1
    have i3 : Integrable (fun w => u (b * X (swap w) + (1 - b) * Y (swap w))) μ :=
      (hswap.integrable_comp_emb swap.measurableEmbedding).2 i1
    have i4 : Integrable (fun w => u (b * X (swap (neg w)) + (1 - b) * Y (swap (neg w)))) μ :=
      (hneg.integrable_comp_emb neg.measurableEmbedding).2 i3
    have e2 : ∫ w, u (b * X (neg w) + (1 - b) * Y (neg w)) ∂μ
        = ∫ w, u (b * X w + (1 - b) * Y w) ∂μ :=
      hneg.integral_comp' (fun w => u (b * X w + (1 - b) * Y w))
    have e3 : ∫ w, u (b * X (swap w) + (1 - b) * Y (swap w)) ∂μ
        = ∫ w, u (b * X w + (1 - b) * Y w) ∂μ :=
      hswap.integral_comp' (fun w => u (b * X w + (1 - b) * Y w))
    have e4 : ∫ w, u (b * X (swap (neg w)) + (1 - b) * Y (swap (neg w))) ∂μ
        = ∫ w, u (b * X w + (1 - b) * Y w) ∂μ := by
      rw [hneg.integral_comp' (fun w => u (b * X (swap w) + (1 - b) * Y (swap w))), e3]
    refine ⟨_, (i1.add i2).add (i3.add i4), ?_, ?_⟩
    · have s0 := integral_add (i1.add i2) (i3.add i4)
      have s1 := integral_add i1 i2
      have s2 := integral_add i3 i4
      simp only [Pi.add_apply] at s0 ⊢
      rw [s0, s1, s2, e2, e3, e4]; ring
    · intro w
      simp only [Pi.add_apply]
      rw [(hS (neg w)).1, (hS (neg w)).2, (hN w).1, (hN w).2, (hS w).1, (hS w).2]
      have A := hu (b * X w + (1 - b) * Y w)
      have B := hu (b * Y w + (1 - b) * X w)
      have e1 : b * -X w + (1 - b) * -Y w = -(b * X w + (1 - b) * Y w) := by ring
      have e2 : b * -Y w + (1 - b) * -X w = -(b * Y w + (1 - b) * X w) := by ring
      rw [e1, e2]; linarith
  obtain ⟨G, hGi, hGe, hGf⟩ := key a
  obtain ⟨H, hHi, hHe, hHf⟩ := key (1 / 2)
  have hmono : ∫ w, G w ∂μ ≤ ∫ w, H w ∂μ := by
    refine integral_mono hGi hHi fun w => ?_
    rw [hGf w, hHf w]
    have h1 : ((a * X w + (1 - a) * Y w) ^ 2 + (a * Y w + (1 - a) * X w) ^ 2)
        - (((1 / 2 : ℝ) * X w + (1 - 1 / 2) * Y w) ^ 2 + ((1 / 2 : ℝ) * Y w + (1 - 1 / 2) * X w) ^ 2)
        = (2 * a - 1) ^ 2 * (X w - Y w) ^ 2 / 2 := by ring
    have h2 : 0 ≤ (2 * a - 1) ^ 2 * (X w - Y w) ^ 2 / 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hβ) h2]
  rw [hGe, hHe] at hmono
  linarith
