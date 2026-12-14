import FormalConjectures.Wikipedia.AlspachConjecture

/-!
Reduction of the Oberwolfach problem (Ringel 1967) by a case split on whether the
2-factor `F` is a Hamiltonian cycle.

Credit: @bigdegenenergy

* H1 (provable now, classical): if `F ≅ C_n` (the connected 2-factor), then `K_n`, for odd `n`,
  decomposes into `(n-1)/2` Hamiltonian cycles. This is Walecki's construction: vertex `∞` plus
  `Z_{n-1}`, with the zigzag path `i, i+1, i-1, i+2, …` closed through `∞`, rotated by `i`.
* H2 (open remainder): every 2-regular `F` that is not a Hamiltonian cycle (so it has at least
  two cycle components) and is not one of the two exceptions admits the decomposition.

Combination: for a given `F`, either `F ≃g cycleGraph n` is inhabited (use H1) or it is
empty (use H2).
-/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2

open SimpleGraph

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 3 ≤ n →
    ∀ (F : SimpleGraph (Fin n)), Nonempty (F ≃g SimpleGraph.cycleGraph n) →
      ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
        (∀ i, Nonempty (D i ≃g F)) ∧
        ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 3 ≤ n →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
      IsEmpty (F ≃g SimpleGraph.cycleGraph n) →
      IsEmpty (F ≃g AlspachConjecture.oberwolfachException9) →
      IsEmpty (F ≃g AlspachConjecture.oberwolfachException11) →
      ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
        (∀ i, Nonempty (D i ≃g F)) ∧
        ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v

theorem main : H1 → H2 → type_of% @AlspachConjecture.alspach_conjecture.variants.oberwolfach := by
  intro h1 h2 n hn h3 F _ hdeg he9 he11
  by_cases hc : Nonempty (F ≃g SimpleGraph.cycleGraph n)
  · exact h1 n hn h3 F hc
  · exact h2 n hn h3 F hdeg (not_nonempty_iff.mp hc) he9 he11

end OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2
