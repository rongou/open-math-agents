import OMAStatements.S_mo_461291
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461291.main) := by
  intro h
  have hI : ∀ t : ℝ, t ∈ OMA.S_mo_461291.I ↔ 0 ≤ t ∧ t ≤ 1 := fun t => Iff.rfl
  obtain ⟨n, g, γ, hg, hgI, hγ, hγ1, hl⟩ := h (fun x y => x * (1 - y)) 0
    ((hI 0).2 ⟨le_refl _, zero_le_one⟩)
    (by
      intro x hx y hy
      rw [hI] at hx hy ⊢
      constructor <;> nlinarith)
    (by fun_prop)
    (by intro y _; apply ContDiff.contDiffOn; fun_prop)
    (by
      intro x _
      exact ⟨∅, by apply ContDiff.contDiffOn; fun_prop⟩)
    (by intro x _; exact ⟨1, (hI 1).2 ⟨zero_le_one, le_refl _⟩, by ring⟩)
    (by intro y _; ring)
  have hx : (1 / 2 : ℝ) ∈ OMA.S_mo_461291.I := (hI _).2 ⟨by norm_num, by norm_num⟩
  have e := hl (1 / 2) hx
  have hG : ∀ i, 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), g i t := by
    intro i
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact ((hI _).1 (hgI i t ((hI t).2 ⟨ht.1, by linarith [ht.2]⟩))).1
  have key : ∀ i, (∫ t in (0 : ℝ)..(1 / 2), g i t) + (1 - 1 / 2) * ((1 / 2) *
      (1 - (∫ t in (0 : ℝ)..(1 / 2), g i t) / (1 / 2))) =
      1 / 4 + (∫ t in (0 : ℝ)..(1 / 2), g i t) / 2 := by
    intro i; ring
  simp only [key] at e
  have : ∑ i, γ i * (1 / 4 + (∫ t in (0 : ℝ)..(1 / 2), g i t) / 2) ≥ ∑ i, γ i * (1 / 4) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hG i]) (hγ i)
  rw [← Finset.sum_mul, hγ1] at this
  linarith
