import Mathlib.GroupTheory.Sylow

/-! # Sylow p-subgroups are p-radical (contain every p-subgroup of their normalizer)
Source: https://mathoverflow.net/questions/322175 (question body)

Let `G` be a finite group, `p` a prime, and `P : Sylow p G` a Sylow `p`-subgroup of `G`.
Then every `p`-subgroup `Q : Subgroup G` (`IsPGroup p Q`) contained in the normalizer
`P.toSubgroup.normalizer` is contained in `P` (so in particular `P` equals `O_p(N_G(P))`,
the largest normal `p`-subgroup of its normalizer, i.e. `P` is `p`-radical).

Credit: @yhay81

This formalizes the basic `p`-radicality property of Sylow `p`-subgroups in the Bouc
poset `ℬ_p(G) = {Q ∈ 𝒮_p(G) : Q = O_p(N_G(Q))}` from the question body; it does not
address the question's main problem on the relationship between `p`-radical subgroups
and parabolic subgroups in BN-pairs.
-/

namespace OMA.S_mo_322175

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
      (P : Sylow p G) (Q : Subgroup G),
      IsPGroup p Q → Q ≤ Subgroup.normalizer (P.toSubgroup : Set G) → Q ≤ P.toSubgroup := by
  sorry

end OMA.S_mo_322175
