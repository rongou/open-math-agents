import Mathlib

/-! # Variant of Leray-Hirsch for complex-oriented cohomology theory
https://mathoverflow.net/questions/469834

Counterexample in ordinary integral cohomology, on finite discrete CW complexes
(all cells in dimension zero). For such X the whole cohomology ring is the
ring of integer-valued functions on X, concentrated in degree zero. We use the
product bundle F × B → B. The question does not assume B connected: a splitting
at one fiber need not give a splitting on another component. -/
namespace OMA.S_mo_469834

abbrev H (X : Type) := X → ℤ

def restrict (F B : Type) (b : B) : H (F × B) →ₗ[ℤ] H F where
  toFun h f := h (f,b)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def leray {F B : Type} (s : H F →ₗ[ℤ] H (F × B)) : TensorProduct ℤ (H F) (H B) →ₗ[ℤ] H (F × B) :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y p => s x p * y p.2)
    (by intros; ext; simp [add_mul])
    (by intro c m n; funext p; rw [map_smul]; change (c * s m p) * n p.2 = c * (s m p * n p.2); ring)
    (by intros; ext; simp [mul_add])
    (by intro c m n; funext p; change s m p * (c * n p.2) = c * (s m p * n p.2); ring))

theorem main : ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (b : B) (s : H F →ₗ[ℤ] H (F × B)),
    (restrict F B b).comp s = LinearMap.id ∧ ¬ Function.Bijective (leray s) := by sorry

end OMA.S_mo_469834
