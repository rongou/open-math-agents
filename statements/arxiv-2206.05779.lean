import Mathlib

/-!
# Continuity of functions computed with real-number oracles

Jane Gilman, *Computability Models: Algebraic, Topological and Geometric
Algorithms*, Theorem 8.6.
https://arxiv.org/abs/2206.05779

The input is a dyadic oracle for a point of a subset of real coordinate space.
At each requested precision the output approximates the function for every
oracle naming that point. An oracle machine's halting output is fixed by a
finite transcript: agreeing up to the largest precision queried suffices.
The result uses this property of oracle machines to prove continuity.
-/

namespace OMA.S_arxiv_2206_05779

abbrev Dyad := ℤ × ℕ

noncomputable def dyadValue (q : Dyad) : ℝ := (q.1 : ℝ) / (2 : ℝ) ^ q.2

noncomputable def value {k : ℕ} (q : Fin k → Dyad) : Fin k → ℝ :=
  fun i => dyadValue (q i)

noncomputable def error (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n

def IsOracle {k : ℕ} (x : Fin k → ℝ) (oracle : ℕ → Fin k → Dyad) : Prop :=
  ∀ n, dist (value (oracle n)) x < error n

theorem main : ∀ {k : ℕ} (S : Set (Fin k → ℝ)) (f : S → (Fin k → ℝ))
    (run : ℕ → (ℕ → Fin k → Dyad) → Option (Fin k → Dyad))
    (hfinite : ∀ n oracle q, run n oracle = some q →
      ∃ N : ℕ, ∀ other : ℕ → Fin k → Dyad, (∀ j < N, other j = oracle j) →
        run n other = some q)
    (hcorrect : ∀ x : S, ∀ oracle, IsOracle x.val oracle →
      ∀ n, ∃ q, run n oracle = some q ∧ dist (value q) (f x) < error n),
    Continuous f := by
  sorry

end OMA.S_arxiv_2206_05779
