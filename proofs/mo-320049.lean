import OMAStatements.S_mo_320049

namespace OMA.S_mo_320049

lemma supercommute_to_identity {R : Type} [Ring R] (τ : R ≃+* R)
    (hτ : ∀ x, τ (τ x) = x) (hinj : Function.Injective (fun a : R => a + a))
    (h : EigenspacesSupercommute τ) (x y : R) :
    (x * y - y * x) + (x * y - y * x) = (x - τ x) * (y - τ y) := by
  have he (a : R) : τ (a + τ a) = a + τ a := by
    rw [map_add, hτ, add_comm]
  have ho (a : R) : τ (a - τ a) = -(a - τ a) := by
    rw [map_sub, hτ]
    abel
  have h₁ := h.1 (x + τ x) y (he x)
  have h₂ := h.1 (y + τ y) (x - τ x) (he y)
  have h₃ := h.2 (x - τ x) (y - τ y) (ho x) (ho y)
  apply hinj
  linear_combination (norm := noncomm_ring) h₁ + h₁ - h₂ - h₃

lemma supercommute_of_identity {R : Type} [Ring R] (τ : R ≃+* R)
    (hinj : Function.Injective (fun a : R => a + a))
    (h : ∀ x y, (x * y - y * x) + (x * y - y * x) = (x - τ x) * (y - τ y)) :
    EigenspacesSupercommute τ := by
  constructor
  · intro x y hx
    apply sub_eq_zero.mp
    apply hinj
    simpa [hx] using h x y
  · intro x y hx hy
    have hh := h x y
    rw [hx, hy] at hh
    apply hinj
    linear_combination (norm := noncomm_ring) -hh

end OMA.S_mo_320049

open OMA.S_mo_320049

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hinj
  exact ⟨supercommute_to_identity τ hτ hinj, supercommute_of_identity τ hinj⟩
