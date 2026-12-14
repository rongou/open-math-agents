import Mathlib
/-! # Simplicial covering map
Source: https://mathoverflow.net/questions/36576

A simplexwise covering has discrete sheets over each standard simplex: the lifts of a base simplex index, by restriction, the lifts of each of its generalized faces (including degeneracies). The equivalent vertex test gives a purely combinatorial criterion. Empty fibers are allowed; surjectivity on vertices can be imposed separately.
-/
namespace OMA.S_mo_36576
open CategoryTheory Simplicial Opposite
universe u
variable {X Y : SSet.{u}}
abbrev Fiber (p : X ⟶ Y) {b : SimplexCategory} (y : Y.obj (op b)) := {x : X.obj (op b) // p.app _ x = y}
def restrict (p : X ⟶ Y) {a b : SimplexCategory} (f : a ⟶ b) {y : Y.obj (op b)} (x : Fiber p y) : Fiber p (Y.map f.op y) := ⟨X.map f.op x.val, (p.naturality_apply f.op _).trans (congrArg _ x.property)⟩
theorem main : ∀ {X Y : SSet.{u}} (p : X ⟶ Y),
    (∀ {a b : SimplexCategory} (f : a ⟶ b) (y : Y.obj (op b)), Function.Bijective (restrict p f (y := y))) ↔
    (∀ (b : SimplexCategory) (y : Y.obj (op b)) (i : Fin (b.len+1)), Function.Bijective (restrict p (SimplexCategory.const ⦋0⦌ b i) (y := y))) := by sorry
end OMA.S_mo_36576
