import Mathlib.Logic.Equiv.Defs

/-!
# Left adjoint `(-)^-` to the free pointed set functor `(-)^+` on active pointed sets

Source: https://mathoverflow.net/questions/482270 (question body, first two bullets).
The question defines the category `Sets_*^{actv}` of pointed sets `(X, x0)` and active pointed
morphisms `f : (X, x0) → (Y, y0)` satisfying `f⁻¹({y0}) = {x0}`, and states that the free
pointed set functor `(-)^+ : Sets → Sets_*^{actv}` sending `Y ↦ (Option Y, none)` admits a left
adjoint `(-)^- : Sets_*^{actv} → Sets` sending `(X, x0) ↦ {x : X // x ≠ x0}`. We formalize
this adjunction via the natural bijection
`e X Y x0 : ActiveMap X (Option Y) x0 none ≃ ({x : X // x ≠ x0} → Y)` natural in both the
active pointed set `(X, x0)` and the set `Y`.
Credit: @yhay81

Not stated here: taking monoids with respect to the smash product, group completion, or the
open question on the group completion of the underlying multiplicative `E_∞`-monoid of the
sphere spectrum.
-/

namespace OMA.S_mo_482270

structure ActiveMap (X Y : Type) (x0 : X) (y0 : Y) where
  toFun : X → Y
  map_pt : toFun x0 = y0
  active : ∀ x : X, toFun x = y0 → x = x0

def compActive {X Y Z : Type} {x0 : X} {y0 : Y} {z0 : Z}
    (g : ActiveMap Y Z y0 z0) (f : ActiveMap X Y x0 y0) : ActiveMap X Z x0 z0 where
  toFun := fun x => g.toFun (f.toFun x)
  map_pt := by rw [f.map_pt, g.map_pt]
  active := fun x hx => f.active x (g.active (f.toFun x) hx)

def optionMapActive {Y Z : Type} (g : Y → Z) :
    ActiveMap (Option Y) (Option Z) none none where
  toFun := Option.map g
  map_pt := rfl
  active := fun o ho => by
    cases o with
    | none => rfl
    | some y => exact absurd ho (by simp)

def restrictActive {X₁ X₂ : Type} {x₁ : X₁} {x₂ : X₂}
    (h : ActiveMap X₁ X₂ x₁ x₂) (x : {x : X₁ // x ≠ x₁}) : {y : X₂ // y ≠ x₂} :=
  ⟨h.toFun x.1, fun hEq => x.2 (h.active x.1 hEq)⟩

theorem main :
    ∃ e : ∀ (X Y : Type) (x0 : X),
        ActiveMap X (Option Y) x0 none ≃ ({x : X // x ≠ x0} → Y),
      (∀ (X Y : Type) (x0 : X) (f : ActiveMap X (Option Y) x0 none) (x : {x : X // x ≠ x0}),
        f.toFun x.1 = some (e X Y x0 f x)) ∧
      (∀ (X Y Z : Type) (x0 : X) (g : Y → Z) (f : ActiveMap X (Option Y) x0 none),
        e X Z x0 (compActive (optionMapActive g) f) = g ∘ e X Y x0 f) ∧
      (∀ (X₁ X₂ Y : Type) (x₁ : X₁) (x₂ : X₂)
        (h : ActiveMap X₁ X₂ x₁ x₂) (f : ActiveMap X₂ (Option Y) x₂ none),
        e X₁ Y x₁ (compActive f h) = e X₂ Y x₂ f ∘ restrictActive h) := by
  sorry

end OMA.S_mo_482270
