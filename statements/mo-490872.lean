import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Injectivity of the equivariant coset map G / (G ∩ L) → H / L

Source: https://mathoverflow.net/questions/490872 (question body).

In studying the natural `S_n`-equivariant map `ι : S_n / S_{μ[n]} → S_{n+1} / S_{μ[n+1]}`
sending `σ S_{μ[n]} ↦ σ S_{μ[n+1]}`, the question uses that `ι` is an injective
`S_n`-equivariant map of coset spaces. This holds generally for any subgroup `G ≤ H` and
subgroup `L ≤ H` with `K = L.subgroupOf G` (representing `G ∩ L` inside `G`): there is a
unique map `ι : G ⧸ K → H ⧸ L` sending `(g : G) ↦ ((g : H) : H ⧸ L)`, and it is
`G`-equivariant and injective.

Credit: @yhay81

Not stated: the main question asking whether Specht module multiplicities
`[V^{λ[n]}, W]_{S_n} ≤ [V^{λ[n+1]}, S_{n+1} · ι(W)]_{S_{n+1}}` are non-decreasing.
-/

namespace OMA.S_mo_490872

/-- For any group `H` and subgroups `G, L : Subgroup H`, the canonical coset map
`G ⧸ L.subgroupOf G → H ⧸ L` sending `g (G ∩ L) ↦ g L` exists uniquely, is `G`-equivariant,
and is injective. -/
theorem main :
    ∀ (H : Type) [Group H] (G L : Subgroup H),
      ∃! ι : G ⧸ L.subgroupOf G → H ⧸ L,
        (∀ g : G, ι (g : G ⧸ L.subgroupOf G) = ((g : H) : H ⧸ L)) ∧
        (∀ (g : G) (q : G ⧸ L.subgroupOf G), ι (g • q) = (g : H) • ι q) ∧
        Function.Injective ι := by
  sorry

end OMA.S_mo_490872
