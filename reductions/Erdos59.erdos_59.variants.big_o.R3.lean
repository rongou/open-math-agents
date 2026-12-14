import FormalConjectures.ErdosProblems.«59»

/-!
Reduction of Erdős Problem 59 (big-O variant, Morris–Saxton conjecture).
Credit: @bigdegenenergy

H1 (provable now): the non-bipartite case. If `H` is not bipartite, the balanced complete
bipartite graph on `Fin n` is `H`-free, so `ex(n;H) ≥ ⌊n²/4⌋`, and `2⌊n²/4⌋ ≥ n(n-1)/2`;
since `numFree H n ≤ 2^(n choose 2)` (all graphs on `Fin n`), `C = 2` works.
H2 (open remainder): the bipartite graphs containing a cycle (e.g. C4, C6, K_{s,t}).
Combination: split on `H.IsBipartite`.
-/

open Filter SimpleGraph

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R3

/-- Non-bipartite forbidden graphs (an easy weakening of Erdős–Frankl–Rödl). -/
def H1 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsBipartite →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (C * (extremalNumber n H : ℝ))

/-- Bipartite forbidden graphs containing a cycle: the genuinely open part. -/
def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), H.IsBipartite → ¬ H.IsAcyclic →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (C * (extremalNumber n H : ℝ))

theorem main : H1 → H2 → type_of% @Erdos59.erdos_59.variants.big_o := by
  intro h1 h2 k H hac
  by_cases hb : H.IsBipartite
  · exact h2 k H hb hac
  · exact h1 k H hb

end OMA.R_Erdos59_erdos_59_variants_big_o_R3
