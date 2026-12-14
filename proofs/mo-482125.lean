import OMAStatements.S_mo_482125
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 one_pos
  have hd : ∀ θ : ℝ, 0 ≤ θ → HasDerivAt (fun y : ℝ => (1 + y)⁻¹) (-1 / (1 + θ) ^ 2) θ := by
    intro θ hθ
    have h1 : (1 + θ) ≠ 0 := by positivity
    have := ((hasDerivAt_id θ).const_add 1).inv h1
    exact this
  refine ⟨fun y => (1 + y)⁻¹, fun θ hθ => ⟨(hd θ hθ).differentiableAt, ?_⟩, by norm_num, ?_⟩
  · rw [(hd θ hθ).deriv]
    have h1 : (1 + θ) ≠ 0 := by positivity
    field_simp
    ring
  · rw [(hd 0 le_rfl).deriv]
    norm_num
