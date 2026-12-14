import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Normal subgroup with a nonzero fixed vector in an irreducible representation acts trivially

Source: https://mathoverflow.net/questions/177534, first comment on the question
("If `V` is an irreducible mod `p` representation of `D*` it has a fixed vector under `U_D^1`.
Since `U_D^1` is normal, `V` may be viewed as a representation of `D* / U_D^1`").

We formalize this general representation-theoretic step: let `G` be a group, `N : Subgroup G`
a normal subgroup, `k` a field, and `ρ : G →* (V →ₗ[k] V)` an irreducible `k`-linear
representation of `G` (every `ρ`-invariant `k`-subspace of `V` is `⊥` or `⊤`). If there
exists a nonzero `N`-fixed vector `v : V` (`v ≠ 0 ∧ ∀ n ∈ N, ρ n v = v`), then:
1. `N` acts trivially on all of `V`: `∀ n ∈ N, ∀ v : V, ρ n v = v`.
2. `ρ` factors through the quotient group `G ⧸ N`: there exists
   `ρbar : (G ⧸ N) →* (V →ₗ[k] V)` such that `∀ g : G, ρbar (g : G ⧸ N) = ρ g`.

Credit: @yhay81

Not stated here: pro-`p` groups, division algebras `D*`, the semidirect product structure of
`D* / U_D^1`, and the mod `p` Jacquet-Langlands correspondence.
-/

namespace OMA.S_mo_177534

/-- If an irreducible `k`-linear representation `ρ : G →* (V →ₗ[k] V)` has a nonzero vector
fixed by a normal subgroup `N`, then `N` acts trivially on `V` and `ρ` factors through `G ⧸ N`. -/
theorem main :
    ∀ {G k V : Type} [Group G] (N : Subgroup G) [N.Normal]
      [Field k] [AddCommGroup V] [Module k V] (ρ : G →* (V →ₗ[k] V)),
      (∀ W : Submodule k V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ v : V, v ≠ 0 ∧ ∀ n ∈ N, ρ n v = v) →
      (∀ n ∈ N, ∀ v : V, ρ n v = v) ∧
      (∃ ρbar : (G ⧸ N) →* (V →ₗ[k] V), ∀ g : G, ρbar (g : G ⧸ N) = ρ g) := by
  sorry

end OMA.S_mo_177534
