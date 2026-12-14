import Mathlib

/-!
# Idempotents in compact semigroups (Ellis-Numakura)

The question asks how much the idempotent ultrafilters `p + p = p` generate in the compact left
topological semigroup of ultrafilters on `ℕ`, noting that their existence is already nontrivial.
Formalized here: the Ellis-Numakura lemma that gives that existence: a nonempty compact Hausdorff
semigroup in which every right translation is continuous has an idempotent.

Source: https://mathoverflow.net/questions/128756
-/

namespace OMA.S_mo_128756

theorem main : ∀ (M : Type) [Nonempty M] [Semigroup M] [TopologicalSpace M] [CompactSpace M] [T2Space M],
    (∀ r : M, Continuous (· * r)) → ∃ m : M, m * m = m := by
  sorry

end OMA.S_mo_128756
