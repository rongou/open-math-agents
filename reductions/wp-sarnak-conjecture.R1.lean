import OMAStatements.S_wp_sarnak_conjecture

-- Reduction wp-sarnak-conjecture.R1 of step wp-sarnak-conjecture
-- Credit: @Oceanswave

/-!
# Real Bounded-Observable and Discrete Cesàro Reduction for Sarnak's Conjecture

Applies three structural reductions to Sarnak's Möbius disjointness conjecture for zero-entropy
topological dynamical systems `(X, T)`:
1. Splits any continuous complex observable `f : X → ℂ` into its real and imaginary parts
   `re ∘ f, im ∘ f : X → ℝ`, eliminating `ℂ`.
2. Uses compactness of `X` (`isCompact_univ.exists_bound_of_continuousOn`) to normalize any
   continuous real observable `g : X → ℝ` into a unit-bounded continuous observable `|g₁ y| ≤ 1`.
3. Drops the `n = 0` term via `moebius 0 = 0` and replaces `Filter.Tendsto ... atTop (𝓝 0)` with
   the discrete unit-fraction Cesàro bound `|∑ n ∈ Icc 1 N, μ(n) g(T^[n] x)| ≤ N / (m + 1)`.
-/

open Filter Topology ArithmeticFunction

namespace OMA.R_wp_sarnak_conjecture_R1

def H1 : Prop :=
  (∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
      ∀ (g : X → ℝ), Continuous g → (∀ y : X, |g y| ≤ 1) → ∀ x : X,
        ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ (N : ℝ) / ((m : ℝ) + 1)) →
  (∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
      ∀ (f : X → ℂ), Continuous f → ∀ x : X,
        Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
            ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
          atTop (𝓝 0))

def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
      ∀ (g : X → ℝ), Continuous g → (∀ y : X, |g y| ≤ 1) → ∀ x : X,
        ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ (N : ℝ) / ((m : ℝ) + 1)

theorem main : H1 → H2 → type_of% @OMA.S_wp_sarnak_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_sarnak_conjecture_R1
