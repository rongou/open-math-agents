import Mathlib.GroupTheory.Index

/-!
# Index-2 subgroups are normal and induce the sign character

Source: https://mathoverflow.net/questions/65724 (question body on the unanswered question).
Credit: @yhay81

The question considers a group $G$ with a subgroup $H$ of index $2$, and uses the twisted
$G$-module $\tilde{\mathbb{Z}}$ where $g \cdot z = z$ for $g \in H$ and $g \cdot z = -z$ for
$g \notin H$. This statement formalizes the underlying group-theoretic fact that makes the
twisted action well-defined: any index-$2$ subgroup $H \le G$ is normal and admits a group
homomorphism $\chi : G \to \mathbb{Z}^\times$ with $\chi(g) = 1$ for $g \in H$ and
$\chi(g) = -1$ for $g \notin H$.

Not stated here: the question's main query about relating $H_2(G, \tilde{\mathbb{Z}})$ to
$H_2(G, \mathbb{Z})$ or the Verlagerung transfer map.
-/

namespace OMA.S_mo_65724

/-- Every index-2 subgroup `H` of a group `G` is normal and determines a sign homomorphism
`χ : G →* ℤˣ` sending elements of `H` to `1` and elements outside `H` to `-1`. -/
theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G), H.index = 2 →
      H.Normal ∧ ∃ χ : G →* ℤˣ, ∀ g : G, (g ∈ H → χ g = 1) ∧ (g ∉ H → χ g = -1) := by
  sorry

end OMA.S_mo_65724
