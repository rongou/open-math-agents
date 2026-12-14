import OMAStatements.S_mo_361175

open OMA.S_mo_361175

namespace OMA.P_mo_361175

open scoped TensorProduct

theorem step (A : V) (s : Site) (t : List Site)
    (D : chain s.2 t →ₗ[ℝ] s.2 →ₗ[ℝ] physical t) (hD : contracts s.2 t D) :
    ∃ C, contracts A (s :: t) C := by
  let G : s.1 →ₗ[ℝ] s.2 →ₗ[ℝ] chain s.2 t →ₗ[ℝ] (s.1 ⊗[ℝ] physical t) :=
    LinearMap.mk₂ ℝ (fun x b => (TensorProduct.mk ℝ s.1 (physical t) x).comp (D.flip b))
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp [TensorProduct.tmul_add])
      (by intros; ext; simp)
  let H : (s.1 ⊗[ℝ] s.2) →ₗ[ℝ] chain s.2 t →ₗ[ℝ] (s.1 ⊗[ℝ] physical t) := TensorProduct.lift G
  let F : (A →ₗ[ℝ] ℝ) →ₗ[ℝ] (s.1 ⊗[ℝ] s.2) →ₗ[ℝ] chain s.2 t →ₗ[ℝ] A →ₗ[ℝ]
      (s.1 ⊗[ℝ] physical t) :=
    LinearMap.mk₂ ℝ (fun f w => (LinearMap.smulRightₗ f).comp (H w))
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp)
  refine ⟨TensorProduct.lift (TensorProduct.lift F), D, hD, ?_⟩
  intro f x b z a
  erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  first
  | rfl
  | (erw [LinearMap.mk₂_apply, TensorProduct.lift.tmul]; rfl)
  | (simp only [F, H, G, LinearMap.mk₂_apply]; erw [TensorProduct.lift.tmul]; rfl)

end OMA.P_mo_361175

theorem OMA.solution : type_of% @OMA.S_mo_361175.main := by
  intro A t
  induction t generalizing A with
  | nil => exact ⟨LinearMap.id, fun f a => rfl⟩
  | cons s t ih =>
    obtain ⟨D, hD⟩ := ih s.2
    exact OMA.P_mo_361175.step A s t D hD
