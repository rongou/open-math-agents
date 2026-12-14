import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace OMA.S_mo_65381

open Cardinal

/-- A cardinal `lam` admits a `lam`-indexed family of functions `lam → kap` with pairwise finite
agreement (i.e. `f_α ∩ f_β` is finite for all `α ≠ β`). -/
def HasAlmostDisjointFamily (lam kap : Cardinal.{0}) : Prop :=
  ∃ f : lam.out → lam.out → kap.out,
    ∀ α β : lam.out, α ≠ β → {x : lam.out | f α x = f β x}.Finite

/-- Complete ZFC characterization of the maximal cardinal `lam` admitting a `lam`-indexed
family of functions `lam → kap` with pairwise finite intersections:
1. `lam = kap` always works (and the property is downward closed in `lam`);
2. For every infinite cardinal `kap`, `lam = kap⁺⁺` is impossible in ZFC;
3. For every infinite cardinal `kap` and every `lam > kap^ℵ₀`, no such family exists
   (in particular, `kap^ℵ₀ = kap` forces `lam = kap` to be optimal);
4. The `kap^ℵ₀ = kap` hypothesis is necessary and the `kap⁺⁺` bound is sharp in ZFC:
   for `kap = ℵ₀`, `lam = ℵ₀⁺ = ℵ₁` admits such a family. -/
theorem main :
    (∀ kap : Cardinal.{0}, HasAlmostDisjointFamily kap kap) ∧
    (∀ mu lam kap : Cardinal.{0}, mu ≤ lam →
      HasAlmostDisjointFamily lam kap → HasAlmostDisjointFamily mu kap) ∧
    (∀ kap : Cardinal.{0}, ℵ₀ ≤ kap →
      ¬ HasAlmostDisjointFamily (Order.succ (Order.succ kap)) kap) ∧
    (∀ kap lam : Cardinal.{0}, ℵ₀ ≤ kap → kap ^ ℵ₀ < lam →
      ¬ HasAlmostDisjointFamily lam kap) ∧
    HasAlmostDisjointFamily (Order.succ ℵ₀) ℵ₀ := by
  sorry

end OMA.S_mo_65381
