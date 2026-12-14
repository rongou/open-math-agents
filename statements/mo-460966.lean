import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-! # Fullness and subrepresentation closure of pullback along a quotient group
Source: https://mathoverflow.net/questions/460966 (question body, first bullet example)

The question asks for the precise definition of a Tannakian subcategory and
states as a baseline example that for a surjective group homomorphism
`q : G →* H`, the pullback of `H`-representations to `G`-representations forms
a full subcategory closed under subrepresentations (and hence exact sequences).

We model a linear representation of a group `H` on a `k`-module `V` as a monoid
homomorphism `H →* (V →ₗ[k] V)`, with pullback along `q : G →* H` given by
composition `ρ.comp q`. For any surjective `q : G →* H`, a `k`-linear map
between `H`-representations is `G`-equivariant iff it is `H`-equivariant, and a
`k`-submodule is `G`-invariant iff it is `H`-invariant.

Credit: @yhay81

Not stated: pro-algebraic group structure, tensor products, duals, or the
open-ended definitional question about general Tannakian subcategories.
-/
namespace OMA.S_mo_460966

theorem main :
    ∀ (k G H V W : Type) [CommRing k] [Group G] [Group H]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (q : G →* H), Function.Surjective q →
      ∀ (ρV : H →* Module.End k V) (ρW : H →* Module.End k W),
        (∀ (f : V →ₗ[k] W),
          (∀ (g : G) (v : V), f (ρV (q g) v) = ρW (q g) (f v)) ↔
          (∀ (h : H) (v : V), f (ρV h v) = ρW h (f v))) ∧
        (∀ (S : Submodule k V),
          (∀ (g : G) (v : V), v ∈ S → ρV (q g) v ∈ S) ↔
          (∀ (h : H) (v : V), v ∈ S → ρV h v ∈ S)) := by
  sorry

end OMA.S_mo_460966
