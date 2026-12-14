import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Group.Units.Defs

/-! # Twisted bimodules in the Picard group of a noncommutative ring
Source: https://mathoverflow.net/questions/235569
Credit: @yhay81

From the Picard group `Pic(A)` of invertible `A`-bimodules of a
noncommutative ring `A` in MO 235569:
For any associative unital ring `A` and ring automorphisms `α, β : A ≃+* A`,
let `{}_1 A_α` denote `A` with standard left `A`-action `a · x = a * x` and
twisted right `A`-action `x ·_α b = x * α b`. We prove:
1. (Out(A) ↪ Pic(A)) `{}_1 A_α ≃ {}_1 A_β` as `A`-bimodules if and only if
   `α` and `β` differ by an inner automorphism
   (`∃ u : Aˣ, ∀ b : A, β b = (↑u⁻¹ : A) * α b * (u : A)`). In particular,
   `{}_1 A_α ≃ A` as `A`-bimodules if and only if `α` is an inner automorphism.
2. (Tensor product multiplication `{}_1 A_α ⊗_A {}_1 A_β ≃ {}_1 A_{α ∘ β}`)
   The biadditive map `Φ(x, y) = x * α y` is `A`-balanced
   (`Φ (x * α c) y = Φ x (c * y)`), left `A`-linear, right `A`-linear into
   `{}_1 A_{α ∘ β}` (`Φ x (y * β b) = Φ x y * α (β b)`), and satisfies the
   universal property of the balanced tensor product `{}_1 A_α ⊗_A {}_1 A_β`:
   every `A`-balanced biadditive map `B : A →+ A →+ M` factors uniquely as
   `B x y = g (Φ x y)` for an `AddMonoidHom` `g : A →+ M`.
-/
namespace OMA.S_mo_235569

theorem main :
    ∀ (A : Type) [Ring A] (α β : A ≃+* A),
      ((∃ f : A ≃+ A,
          (∀ a x : A, f (a * x) = a * f x) ∧
          (∀ x b : A, f (x * α b) = f x * β b)) ↔
        (∃ u : Aˣ, ∀ b : A, β b = (↑u⁻¹ : A) * α b * (u : A))) ∧
      ((∃ f : A ≃+ A,
          (∀ a x : A, f (a * x) = a * f x) ∧
          (∀ x b : A, f (x * b) = f x * α b)) ↔
        (∃ u : Aˣ, ∀ b : A, α b = (↑u⁻¹ : A) * b * (u : A))) ∧
      (let Φ : A → A → A := fun x y => x * α y
       (∀ x c y : A, Φ (x * α c) y = Φ x (c * y)) ∧
       (∀ a x y : A, Φ (a * x) y = a * Φ x y) ∧
       (∀ x y b : A, Φ x (y * β b) = Φ x y * α (β b)) ∧
       ∀ (M : Type) [AddCommGroup M] (B : A →+ A →+ M),
         (∀ x c y : A, B (x * α c) y = B x (c * y)) →
         ∃! g : A →+ M, ∀ x y : A, g (Φ x y) = B x y) := by
  sorry

end OMA.S_mo_235569
