import OMAStatements.S_mo_323628

open OMA.S_mo_323628

namespace OMA.P_mo_323628

lemma jac_sub (u z : Vec → Vec) (x : Vec) (hu : DifferentiableAt ℝ u x)
    (hz : DifferentiableAt ℝ z x) :
    jacobian (u - z) x = jacobian u x - jacobian z x := by
  ext i j
  simp [jacobian, fderiv_sub hu hz]

lemma navier_sub (α : ℝ) (u z : Vec → Vec) (x n τ : Vec) (hu : DifferentiableAt ℝ u x)
    (hz : DifferentiableAt ℝ z x) :
    navier α (u - z) x n τ = navier α u x n τ - navier α z x n τ := by
  unfold navier strain
  rw [jac_sub u z x hu hz]
  simp only [Matrix.transpose_sub, Pi.sub_apply, sub_dotProduct, Matrix.add_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

end OMA.P_mo_323628

theorem OMA.solution : type_of% @OMA.S_mo_323628.main := by
  intro Ω α n τ u z _ hu hz hU
  have key : ∀ x ∈ frontier Ω,
      (u - z) x ⬝ᵥ n x = -(z x ⬝ᵥ n x) ∧
      navier α (u - z) x (n x) (τ x) = -navier α z x (n x) (τ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hU x hx
    refine ⟨?_, ?_⟩
    · rw [Pi.sub_apply, sub_dotProduct, h1]; ring
    · rw [OMA.P_mo_323628.navier_sub α u z x _ _ (hu x hx) (hz x hx), h2]; ring
  refine ⟨key, ?_⟩
  constructor
  · intro h x hx
    obtain ⟨a, b⟩ := h x hx
    obtain ⟨c, d⟩ := key x hx
    constructor <;> linarith
  · intro h x hx
    obtain ⟨a, b⟩ := h x hx
    obtain ⟨c, d⟩ := key x hx
    constructor <;> linarith
