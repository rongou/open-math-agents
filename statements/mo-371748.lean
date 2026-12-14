import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Equivalence between k-linear group representations and k[G]-modules

Source: https://mathoverflow.net/questions/371748 (question body, opening paragraph).
Credit: @yhay81

The question recalls that for a group `G`, its category of linear representations is
equivalent to the category of modules over the group algebra `k[G]`.

Here we state this correspondence for any commutative ring `k`, group `G`, and `k`-modules
`V` and `W`:
1. There is a canonical bijection between group representations `ρ : G →* (V →ₗ[k] V)` and
   `k`-algebra homomorphisms `MonoidAlgebra k G →ₐ[k] (V →ₗ[k] V)` (i.e., `k[G]`-module
   structures extending the `k`-module structure on `V`), realized by `MonoidAlgebra.lift`.
2. A `k`-linear map `f : V →ₗ[k] W` is `G`-equivariant (`∀ g, f ∘ₗ ρV g = ρW g ∘ₗ f`) if
   and only if it is `k[G]`-equivariant for the lifted algebra actions.

Not stated here: the open questions on representations and quantum/Drinfeld doubles of
2-groups.
-/

namespace OMA.S_mo_371748

theorem main :
    (∀ (k G V : Type) [CommRing k] [Group G] [AddCommGroup V] [Module k V],
      Nonempty ((G →* (V →ₗ[k] V)) ≃ (MonoidAlgebra k G →ₐ[k] (V →ₗ[k] V)))) ∧
    (∀ (k G V W : Type) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
        [AddCommGroup W] [Module k W]
        (ρV : G →* (V →ₗ[k] V)) (ρW : G →* (W →ₗ[k] W)) (f : V →ₗ[k] W),
      (∀ g : G, f ∘ₗ ρV g = ρW g ∘ₗ f) ↔
      (∀ a : MonoidAlgebra k G,
        f ∘ₗ MonoidAlgebra.lift k (V →ₗ[k] V) G ρV a =
        MonoidAlgebra.lift k (W →ₗ[k] W) G ρW a ∘ₗ f)) := by
  sorry

end OMA.S_mo_371748
