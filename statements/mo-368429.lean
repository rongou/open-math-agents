import Mathlib
/-! # When does a group and its pro-algebraic completion have equivalent categories of arbitrary representations?
https://mathoverflow.net/questions/368429

We use the concrete Ind-model of rational representations: under the defining
finite-dimensional equivalence, filtered unions of finite-dimensional objects
are realized as the full subcategory of locally finite discrete-group modules.
Restriction in this presentation is the full-subcategory inclusion.
-/
namespace OMA.S_mo_368429
open CategoryTheory
universe u
variable (k G : Type u) [Field k] [Group G]
def rational : ObjectProperty (Rep.{u} k G) := fun V => ∀ v : V, Module.Finite k (Submodule.span k (Set.range fun g : G => V.ρ g v))
theorem main : (rational k G).ι.IsEquivalence ↔ Finite G := by sorry
end OMA.S_mo_368429
