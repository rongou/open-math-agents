import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Defs

/-!
# Exact structures on representations of a finite group

Source: https://mathoverflow.net/questions/464092 (question body, opening sentence: for a finite
`p`-group `G` and a field `k` of characteristic `p`, the trivial module `k` is the unique simple
`kG`-module, which is equivalent to every nontrivial `k`-linear `G`-representation having a
nonzero `G`-fixed vector).
Credit: @yhay81

For a prime `p` (`[Fact p.Prime]`), a field `k` of characteristic `p` (`[CharP k p]`), a finite
`p`-group `G` (`[Group G] [Fintype G]`, `IsPGroup p G`), and a nontrivial `k`-linear
`G`-representation `V` (`[AddCommGroup V] [Module k V] [Nontrivial V] [DistribMulAction G V]
[SMulCommClass G k V]`), we state that `V` contains a nonzero `G`-fixed vector
`∃ v : V, v ≠ 0 ∧ ∀ g : G, g • v = v`.

Not stated here: the main question asking for a Quillen exact structure on finite `kG`-modules
with relative Grothendieck group `K_0 ≠ ℤ` and Hopf-independent multiplication.
-/

namespace OMA.S_mo_464092

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
      (G : Type) [Group G] [Fintype G],
      IsPGroup p G →
      ∀ (V : Type) [AddCommGroup V] [Module k V] [Nontrivial V]
        [DistribMulAction G V] [SMulCommClass G k V],
        ∃ v : V, v ≠ 0 ∧ ∀ g : G, g • v = v := by
  sorry

end OMA.S_mo_464092
