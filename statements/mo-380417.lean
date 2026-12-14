import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Possible Galois groups of residue fields of ramification points of a Galois branched cover of curves

Source: https://mathoverflow.net/questions/380417 (question body).
Credit: @yhay81

In the question, for a `G`-Galois branched cover and a geometric ramification point `z̄` with
(abelian) inertia/stabilizer subgroup `G_z̄ ≤ G`, the author states that the residue field
Galois group embeds into the quotient `C_G(G_z̄) / G_z̄`, where `C_G` denotes the centralizer.

We state the underlying group-theoretic facts making this quotient well-defined and embedding
into the normalizer quotient `N_G(H) / H`: for any group `G` and abelian subgroup `H ≤ G`,
1. `H ≤ C_G(H)` and `C_G(H) ≤ N_G(H)`;
2. `H` is a normal subgroup of `C_G(H)` (and of `N_G(H)`);
3. there is an injective group homomorphism
   `(C_G(H) ⧸ H.subgroupOf C_G(H)) →* (N_G(H) ⧸ H.subgroupOf N_G(H))`.

Not stated here: classifying which subgroups of `C_G(G_z̄) / G_z̄` actually occur as residue
field Galois groups of branched covers of elliptic curves.
-/

namespace OMA.S_mo_380417

/-- For any abelian subgroup `H ≤ G`, `H ≤ C_G(H) ≤ N_G(H)`, `H` is normal in `C_G(H)` and
in `N_G(H)`, and `C_G(H) / H` embeds injectively into `N_G(H) / H`. -/
theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G),
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
      let C := Subgroup.centralizer (H : Set G)
      let N := Subgroup.normalizer (H : Set G)
      H ≤ C ∧
      C ≤ N ∧
      (H.subgroupOf C).Normal ∧
      (H.subgroupOf N).Normal ∧
      ∃ (_ : (H.subgroupOf C).Normal) (_ : (H.subgroupOf N).Normal)
        (φ : (C ⧸ H.subgroupOf C) →* (N ⧸ H.subgroupOf N)),
        Function.Injective φ := by
  sorry

end OMA.S_mo_380417
