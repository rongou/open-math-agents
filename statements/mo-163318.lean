import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# No infinite residually finite group is simple

Source: https://mathoverflow.net/questions/163318, second comment on the question ("If $K$ is
a (locally compact, non-archimedean) local field and $G$ is an anisotropic nontrivial
semisimple $K$-group, then $G(K)$ is an infinite profinite group and hence is residually
finite, not simple, not even virtually simple.").

We formalize the group-theoretic implication used in the comment: an infinite residually
finite group (every non-identity element avoids some normal subgroup of finite index,
i.e., `Finite (G ⧸ N)`) is not simple (`¬ IsSimpleGroup G`).

Credit: @yhay81

Not stated here: virtual non-simplicity or the question's request for references on
anisotropic quasi-simple algebraic groups over non-archimedean local fields.
-/

namespace OMA.S_mo_163318

theorem main :
    ∀ (G : Type) [Group G] [Infinite G],
      (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧ g ∉ N) →
        ¬ IsSimpleGroup G := by
  sorry

end OMA.S_mo_163318
