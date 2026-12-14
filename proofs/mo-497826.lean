import OMAStatements.S_mo_497826
import Mathlib

/-!
Take the adjoint of evaluation at the chosen vector. Differentiate the squared norm and use nondegeneracy to check equivariance and vanishing.
-/

open OMA.S_mo_497826 in
theorem OMA.solution : type_of% @OMA.S_mo_497826.main := by
  intro G V _ _ _ _ _ _ ρ
  let μ (v : V) := LinearMap.adjoint (ρ.flip v)
  have he (v : V) (x : G) (w : V) : inner ℝ x (μ v w) = inner ℝ (ρ x v) w :=
    LinearMap.adjoint_inner_right _ _ _
  refine ⟨μ, he, ?_, ?_, ?_, ?_⟩
  · intro v m h
    ext w
    exact ext_inner_left ℝ fun x => (h x w).trans (he v x w).symm
  · intro v w x
    have h : HasDerivAt (fun t : ℝ => w + t • ρ x v) (ρ x v) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (ρ x v)).const_add w
    rw [he, real_inner_comm]
    have hh := h.norm_sq.const_mul (1 / 2 : ℝ)
    rw [zero_smul, add_zero, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at hh
    exact hh
  · intro U W h v w
    apply ext_inner_left ℝ
    intro x
    obtain ⟨y, rfl⟩ := U.surjective x
    rw [he, h, W.inner_map_map, U.inner_map_map, he]
  · intro h v
    apply ext_inner_left ℝ
    intro x
    rw [he, inner_zero_right]
    have hh := h x v v
    rw [real_inner_comm v] at hh ⊢
    linarith
