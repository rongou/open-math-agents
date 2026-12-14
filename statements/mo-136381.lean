import Mathlib.GroupTheory.SemidirectProduct

/-!
# Internal semidirect product from a normal subgroup with trivial intersection

Source: https://mathoverflow.net/questions/136381 (question body).
The question observes that since `G_r` is normal in `G` (hence normalized by `G^{F^r}`) and
`G^{F^r} ∩ G_r = {1}`, the product subgroup `G^{F^r} G_r` in `G` is a semidirect product.
We formalize this standard group-theoretic fact: for any group `G` and subgroups `N, H : Subgroup G`
with `N` normal in `G` and `N ⊓ H = ⊥`, there is a conjugation action `φ : H →* MulAut N`
(`(φ h n : G) = h * n * h⁻¹`) and a group isomorphism
`e : SemidirectProduct N H φ ≃* (N ⊔ H : Subgroup G)` given by multiplication `(n, h) ↦ n * h`.
Credit: @yhay81

Not stated here: the open question of studying irreducible representations of the subgroup
`G^{F^r} G_r` for a reductive algebraic group `G` in positive characteristic.
-/

namespace OMA.S_mo_136381

theorem main :
    ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal],
      N ⊓ H = ⊥ →
      ∃ (φ : H →* MulAut N) (e : SemidirectProduct N H φ ≃* ↥(N ⊔ H)),
        (∀ (h : H) (n : N), ((φ h n : N) : G) = (h : G) * (n : G) * (h : G)⁻¹) ∧
        (∀ (n : N) (h : H), (e ⟨n, h⟩ : G) = (n : G) * (h : G)) := by
  sorry

end OMA.S_mo_136381
