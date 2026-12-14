import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centralizer of a generated subgroup equals the intersection of generator centralizers

Source: https://mathoverflow.net/questions/67469 (comment on the unanswered question).

In response to a question about whether a generating set suffices to compute the centralizer of
a subgroup $H \le G$, a comment notes that centralizing a subgroup is the same as commuting
with its generators, i.e., intersecting the centralizers of the individual generators.

Here we formalize this for an arbitrary group `G` and any generating subset `S : Set G`:
the centralizer `Subgroup.centralizer (Subgroup.closure S : Set G)` equals both
`Subgroup.centralizer S` and the intersection `⨅ s ∈ S, Subgroup.centralizer ({s} : Set G)`.

Credit: @yhay81

Not stated here: algorithms for computing centralizers in real semisimple Lie groups such as
$\mathrm{SL}(n, \mathbb{R})$ and $\mathrm{Sp}(2n, \mathbb{R})$, Schur's lemma decomposition, or
Borel-de Siebenthal theory.
-/

namespace OMA.S_mo_67469

/-- For any group `G` and subset `S : Set G`, the centralizer of `Subgroup.closure S` equals
`Subgroup.centralizer S` and equals the intersection of the centralizers of the elements of `S`. -/
theorem main :
    ∀ (G : Type*) [Group G] (S : Set G),
      Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S ∧
      Subgroup.centralizer (Subgroup.closure S : Set G) =
        ⨅ s ∈ S, Subgroup.centralizer ({s} : Set G) := by
  sorry

end OMA.S_mo_67469
