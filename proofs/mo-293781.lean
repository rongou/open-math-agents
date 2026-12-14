import OMAStatements.S_mo_293781
import Mathlib
open OMA.S_mo_293781
private noncomputable def shear {n : ℕ} (t : A n →ₗ[ℝ] A n) : (A n × A n) ≃ₗ[ℝ] (A n × A n) where
  toFun p := (p.1,p.2 + t p.1)
  invFun p := (p.1,p.2 - t p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by intro p q; ext <;> simp <;> abel
  map_smul' := by intro r p; ext <;> simp [smul_add]
theorem OMA.solution : type_of% @OMA.S_mo_293781.main := by
  intro n hn c d hc hd
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨shear t, ?_, ?_, ?_⟩
    · intro u; simp [shear]
    · intro p; rfl
    · rintro ⟨x,u⟩ ⟨y,v⟩
      apply Prod.ext
      · rfl
      · change ⁅x,v⁆ + ⁅u,y⁆ + val₂ c x y + t ⁅x,y⁆ =
          ⁅x,v + t y⁆ + ⁅u + t x,y⁆ + val₂ d x y
        rw [lie_add x v (t y), add_lie u (t x) y]
        specialize ht x y
        linear_combination (norm := abel) ht
  · rintro ⟨e,hi,hp,he⟩
    let t := (LinearMap.snd ℝ (A n) (A n)).comp
      (e.toLinearMap.comp (LinearMap.inl ℝ (A n) (A n)))
    refine ⟨t, ?_⟩
    intro x y
    have form (x u : A n) : e (x,u) = (x,t x + u) := by
      have h : (x,u) = (x,0) + (0,u) := by simp
      rw [h, map_add, hi]
      apply Prod.ext
      · simpa using hp (x,0)
      · rfl
    specialize he (x,0) (y,0)
    rw [form, form, form] at he
    dsimp [bracket₂] at he
    have h := congrArg Prod.snd he
    dsimp at h
    rw [lie_zero x, zero_lie y] at h
    simp only [zero_add, add_zero] at h
    change val₂ c x y - val₂ d x y = _
    linear_combination (norm := abel) h
