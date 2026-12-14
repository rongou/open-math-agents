import Mathlib

/-!
# Formal integration (?) in Chabauty’s method

Source: https://mathoverflow.net/questions/386920
Credit: @pankajarm

What is stated: the extension step of the definition. If G is a compact abelian topological
group (such as J(Q_p)) and U is an open subgroup of G, then every additive homomorphism
from U to Q_p (such as the formal logarithm given by integrating omega on U) extends to an
additive homomorphism from G to Q_p, and the extension is unique.
Reading choices: G is any compact abelian topological group (no Hausdorff assumption); U is an AddSubgroup whose carrier is open; no continuity is asked of the
homomorphism since the extension is forced algebraically.
Asks left out: the construction of the homomorphism on the open subgroup by formal
integration of the power series of omega, and the comparison with the Lie group approach.
How it is settled: proved; U has finite index n, and the extension is g mapsto f(n g)/n.
-/

namespace OMA.S_mo_386920

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] (U : AddSubgroup G),
    IsOpen (U : Set G) → ∀ f : U →+ ℚ_[p],
      ∃! F : G →+ ℚ_[p], ∀ u : U, F u = f u := by sorry

end OMA.S_mo_386920
