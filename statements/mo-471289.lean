import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal

universe u

namespace OMA.S_mo_471289

noncomputable def iterSUnion : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, x => x
  | n + 1, x => ZFSet.sUnion (iterSUnion n x)

noncomputable def transitiveClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (fun n : ℕ => iterSUnion n x)

def HStar (x : ZFSet.{u}) : Set ZFSet.{u} :=
  {y | ∀ z ∈ transitiveClosure ({y} : ZFSet.{u}), Nonempty (z.toSet ↪ x.toSet)}

def HStarTC (x : ZFSet.{u}) : Set ZFSet.{u} :=
  {y | Nonempty ((transitiveClosure ({y} : ZFSet.{u})).toSet ↪ x.toSet)}

theorem main :
    (∀ x : ZFSet.{u},
      x ⊆ transitiveClosure x ∧
      (transitiveClosure x).IsTransitive ∧
      (∀ t : ZFSet.{u}, x ⊆ t → t.IsTransitive → transitiveClosure x ⊆ t)) ∧
    (∀ x : ZFSet.{u}, HStarTC x ⊆ HStar x) ∧
    (∀ x : ZFSet.{u}, x.toSet.Infinite →
      HStar x = HStarTC x ∧
      Nonempty (HStar x ≃ x.powerset.toSet)) ∧
    (HStar (∅ : ZFSet.{u}) = {∅} ∧ HStarTC (∅ : ZFSet.{u}) = ∅) ∧
    ((HStar ({∅} : ZFSet.{u})).Infinite ∧ HStarTC ({∅} : ZFSet.{u}) = {∅}) := by
  sorry

end OMA.S_mo_471289
