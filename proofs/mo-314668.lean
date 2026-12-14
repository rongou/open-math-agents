import OMAStatements.S_mo_314668
import Mathlib
open OMA.S_mo_314668

theorem OMA.solution : type_of% @OMA.S_mo_314668.main := by
  intro K G _ _ _
  have hj (x y z : G) : ⁅x,⁅y,z⁆⁆ + ⁅y,⁅z,x⁆⁆ + ⁅z,⁅x,y⁆⁆ = 0 := by
    rw [leibniz_lie x y z, ← lie_skew x z, lie_neg, ← lie_skew ⁅x,y⁆ z]
    abel
  have h1 : ∀ w : G →ₗ[K] G →ₗ[K] K, (∀ x, w x x = 0) → Closed w →
      ∃ b, IsExtension b ∧ ∀ x y, b x y = extBracket w x y := by
    intro w ha hc
    let b : (G × K) →ₗ[K] (G × K) →ₗ[K] (G × K) :=
      LinearMap.mk₂ K (extBracket w)
        (by intros; ext <;> simp [extBracket, add_lie])
        (by intros; ext <;> simp [extBracket, smul_lie])
        (by intros; ext <;> simp [extBracket, lie_add])
        (by intros; ext <;> simp [extBracket, lie_smul])
    refine ⟨b, ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro a y; change extBracket w (0,a) y = 0; ext <;> simp [extBracket]
    · intro a y; change extBracket w y (0,a) = 0; ext <;> simp [extBracket]
    · intro x; change extBracket w x x = 0; ext <;> simp [extBracket, ha]
    · intro x y z
      change extBracket w x (extBracket w y z) + extBracket w y (extBracket w z x) + extBracket w z (extBracket w x y) = 0
      exact Prod.ext (hj _ _ _) (hc _ _ _)
  refine ⟨h1, ?_, ?_, fun w a c n => n (h1 w a c)⟩
  · intro b ⟨hp, hl, hr, ha, hjb⟩
    let i : G →ₗ[K] G × K := (LinearMap.id : G →ₗ[K] G).prod 0
    let w : G →ₗ[K] G →ₗ[K] K :=
      LinearMap.mk₂ K (fun x y => (b (i x) (i y)).2)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    have hw (x y : G × K) : b x y = extBracket w x y := by
      have hx : x = i x.1 + (0,x.2) := by ext <;> simp [i]
      have hy : y = i y.1 + (0,y.2) := by ext <;> simp [i]
      apply Prod.ext (hp x y)
      change (b x y).2 = (b (i x.1) (i y.1)).2
      conv_lhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply, hl, hr, add_zero, zero_add]
    refine ⟨w, ⟨?_, ?_, hw⟩, ?_⟩
    · intro x; exact congrArg Prod.snd (ha (i x))
    · intro x y z
      have h := hjb (i x) (i y) (i z)
      simp only [hw] at h
      exact congrArg Prod.snd h
    · intro v hv; ext x y
      exact congrArg Prod.snd ((hv.2.2 (i x) (i y)).symm.trans (hw (i x) (i y)))
  · intro w v f; constructor
    · intro h x y; exact (congrArg Prod.snd (h (x,0) (y,0))).symm
    · intro h x y; exact Prod.ext rfl (h x.1 y.1).symm
