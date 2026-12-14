import Mathlib.FieldTheory.Finite.GaloisField

/-! # Recovering a finite field from its first Milnor K-group K₁(F) = Fˣ
Source: https://mathoverflow.net/questions/350049
Credit: @yhay81

From the finite-field case stated in MO 350049 ("There is no such example if
F_i are both finite"): two finite fields `F₁` and `F₂` have isomorphic first
Milnor K-groups (`F₁ˣ ≃* F₂ˣ`) if and only if they are isomorphic as rings
(`F₁ ≃+* F₂`).
-/
namespace OMA.S_mo_350049

theorem main :
    ∀ (F₁ F₂ : Type) [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂],
      Nonempty (F₁ˣ ≃* F₂ˣ) ↔ Nonempty (F₁ ≃+* F₂) := by
  sorry

end OMA.S_mo_350049
