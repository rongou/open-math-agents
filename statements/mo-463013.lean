import Mathlib
/-! # Existence of wide trees with many maximal branches
https://mathoverflow.net/questions/463013 -/
namespace OMA.S_mo_463013
open Cardinal Set
universe u
structure Graded (I T : Type u) [LinearOrder I] [PartialOrder T] where
  level : T → I
  onto : Function.Surjective level
  strict : StrictMono level
  ancestor : ∀ x i, i < level x → ∃! y, y < x ∧ level y = i
  comparable : ∀ x y z : T, x < z → y < z → x ≤ y ∨ y ≤ x

theorem main : ∀ (κ l : Cardinal.{u}), ℵ₀ ≤ κ → κ ≤ l → l < aleph (Ordinal.omega 1) → l < 2 ^ κ → (∀ μ < κ, (2 : Cardinal) ^ μ ≤ l) → ∃ (T : Type u) (_ : PartialOrder T) (g : Graded κ.ord.ToType T), (∀ i, #({x : T // g.level x = i}) ≤ l) ∧ Order.succ l ≤ #({s : Set T // IsMaxChain (· ≤ ·) s}) := by sorry
end OMA.S_mo_463013
