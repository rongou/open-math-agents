import OMAStatements.S_mo_158415
import Mathlib

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_158415.main := by
  intro L W ι _ _ _ _ _ _ _ B hB hInv b ρ hρ H
  have key : ∀ (x : L) (u v : W), ⟪ρ x (ρ x u), v⟫ = -⟪ρ x u, ρ x v⟫ := by
    intro x u v
    rw [hρ x (ρ x u) v, real_inner_comm]
  have hH : ∀ u, H u = ∑ i, ρ (b i) (ρ (b i) u) := by
    intro u
    simp only [H, LinearMap.sum_apply, LinearMap.comp_apply]
  have inner_left : ∀ u v, ⟪H u, v⟫ = -∑ i, ⟪ρ (b i) u, ρ (b i) v⟫ := by
    intro u v
    rw [hH, sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => key _ _ _)
  have quad : ∀ w, ⟪H w, w⟫ = -∑ i, ‖ρ (b i) w‖ ^ 2 := by
    intro w
    rw [inner_left]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => real_inner_self_eq_norm_sq _)
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rw [inner_left, real_inner_comm, inner_left]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
  · intro μ w hw hμ
    have h1 := quad w
    rw [hμ, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    have hS : 0 ≤ ∑ i, ‖ρ (b i) w‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    constructor
    · rw [eq_div_iff hpos.ne']
      exact h1
    · nlinarith
  · intro w
    constructor
    · intro h0
      have h1 := quad w
      rw [h0, inner_zero_left] at h1
      have hS : ∑ i, ‖ρ (b i) w‖ ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at hS
      have hb : ∀ i, ρ (b i) w = 0 := by
        intro i
        have := hS i (Finset.mem_univ i)
        simpa using this
      let φ : L →ₗ[ℝ] W := (LinearMap.applyₗ w).comp (ρ : L →ₗ[ℝ] Module.End ℝ W)
      have hφ : φ = 0 := b.ext (fun i => by simpa [φ] using hb i)
      intro x
      have := LinearMap.congr_fun hφ x
      simpa [φ] using this
    · intro h0
      rw [hH]
      exact Finset.sum_eq_zero (fun i _ => by rw [h0 (b i), map_zero])
