import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Module.Defs

/-!
# Groups of exponent 2 are abelian and admit a Z/2Z-vector space structure

Source: https://mathoverflow.net/questions/77039 (comment on the unanswered question).
Credit: @yhay81

In the comments on the question, the commenter refers to elementary abelian $2$-groups. This
statement formalizes the two basic algebraic properties of groups of exponent $2$:
1. Every group $G$ in which $x^2 = 1$ for all $x \in G$ is abelian.
2. Every additive abelian group $A$ in which $x + x = 0$ for all $x \in A$ admits a
   $\mathbb{Z}/2\mathbb{Z}$-module (`Module (ZMod 2) A`) structure.

Not stated here: the question's main query on $\mathbb{Q}(\mu) \cap \mathbb{Q}(S)$ for singular
moduli or the class-group characterization of when $j(\tau) \in \mathbb{Q}^{\mathrm{cyc}}$.
-/

namespace OMA.S_mo_77039

/-- Every group of exponent 2 is abelian, and every additive abelian group of exponent 2 admits
a `ZMod 2`-module structure. -/
theorem main :
    (∀ (G : Type) [Group G], (∀ x : G, x * x = 1) → ∀ x y : G, x * y = y * x) ∧
    (∀ (A : Type) [AddCommGroup A], (∀ x : A, x + x = 0) → Nonempty (Module (ZMod 2) A)) := by
  sorry

end OMA.S_mo_77039
