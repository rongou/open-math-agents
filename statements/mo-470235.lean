import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Algebra.Group.Defs

/-! # Representable group-valued functors induce internal group objects via Yoneda
Source: https://mathoverflow.net/questions/470235
Credit: @yhay81

From the Yoneda principle discussed in MO 470235 ("A group structure on the
functor defined by a scheme makes it a group scheme by the Yoneda lemma"):
Let `C` be a category with binary products and a terminal object `⊤_ C`, and
let `X : C`. Suppose every hom-set `T ⟶ X` carries a `Group` structure such
that for every morphism `f : T' ⟶ T`, precomposition `g ↦ f ≫ g` preserves
multiplication (hence is a group homomorphism). Then there exist unique
morphisms `m : X ⨯ X ⟶ X`, `e : ⊤_ C ⟶ X`, and `inv : X ⟶ X` that recover
the group operations on every `T ⟶ X` via composition and satisfy the
internal group axioms (associativity, left/right unit, left/right inverse).
-/
namespace OMA.S_mo_470235

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type) [Category C] [HasBinaryProducts C] [HasTerminal C] (X : C)
      (instG : ∀ T : C, Group (T ⟶ X)),
      (∀ (T' T : C) (f : T' ⟶ T) (g h : T ⟶ X),
        f ≫ (@Mul.mul (T ⟶ X) (instG T).toMul g h) =
          @Mul.mul (T' ⟶ X) (instG T').toMul (f ≫ g) (f ≫ h)) →
      ∃! (mei : (X ⨯ X ⟶ X) × (⊤_ C ⟶ X) × (X ⟶ X)),
        let m := mei.1
        let e := mei.2.1
        let inv := mei.2.2
        (∀ (T : C) (g h : T ⟶ X),
          prod.lift g h ≫ m = @Mul.mul (T ⟶ X) (instG T).toMul g h) ∧
        (∀ (T : C), terminal.from T ≫ e = @One.one (T ⟶ X) (instG T).toOne) ∧
        (∀ (T : C) (g : T ⟶ X), g ≫ inv = @Inv.inv (T ⟶ X) (instG T).toInv g) ∧
        prod.map m (𝟙 X) ≫ m = (prod.associator X X X).hom ≫ prod.map (𝟙 X) m ≫ m ∧
        prod.lift (terminal.from X ≫ e) (𝟙 X) ≫ m = 𝟙 X ∧
        prod.lift (𝟙 X) (terminal.from X ≫ e) ≫ m = 𝟙 X ∧
        prod.lift inv (𝟙 X) ≫ m = terminal.from X ≫ e ∧
        prod.lift (𝟙 X) inv ≫ m = terminal.from X ≫ e := by
  sorry

end OMA.S_mo_470235
