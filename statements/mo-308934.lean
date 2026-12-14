import Mathlib

/-!
# Matrix Chernoff bounds for sampling without replacement

Source: https://mathoverflow.net/questions/308934
Credit: @Eloitor

The answer is yes. We retain all four inequalities (5.1.3)–(5.1.6) of
Tropp, Theorem 5.1.1, https://arxiv.org/abs/1501.01571.
Tropp, Theorem 2.2, https://arxiv.org/abs/1011.1595, gives the two tails
without replacement. The trace exponential comparison of Gross and Nesme,
https://arxiv.org/abs/1001.2738, also transfers the expectation estimates.

We sample uniformly from a fixed finite population. Each subset of m indices
has the same number of orderings, and the sum Y is independent of the order.
Equal matrices at different indices remain distinct population entries.
-/

namespace OMA.S_mo_308934

open scoped BigOperators ComplexOrder

-- For Hermitian matrices the real spectrum is exactly the set of eigenvalues.
noncomputable def lambdaMin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf (spectrum ℝ A)

noncomputable def lambdaMax {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup (spectrum ℝ A)

/-- Matrix Chernoff for a uniform sample of size m without replacement.
The two means are the extreme eigenvalues of the expected sum. The tail
probabilities are uniform averages of the corresponding event indicators. -/
theorem main :
    ∀ d N m : ℕ, 0 < d → 1 ≤ m → m ≤ N →
    ∀ (A : Fin N → Matrix (Fin d) (Fin d) ℂ) (L : ℝ), 0 < L →
    (∀ i, (A i).PosSemidef ∧ lambdaMax (A i) ≤ L) →
    let samples := (Finset.univ : Finset (Fin N)).powersetCard m
    let Y := fun s : Finset (Fin N) => ∑ i ∈ s, A i
    let EY := 𝔼 s ∈ samples, Y s
    let μmin := lambdaMin EY
    let μmax := lambdaMax EY
    (∀ θ : ℝ, 0 < θ →
      (1 - Real.exp (-θ)) / θ * μmin - L / θ * Real.log d ≤
        (𝔼 s ∈ samples, lambdaMin (Y s)) ∧
      (𝔼 s ∈ samples, lambdaMax (Y s)) ≤
        (Real.exp θ - 1) / θ * μmax + L / θ * Real.log d) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      (𝔼 s ∈ samples, if lambdaMin (Y s) ≤ (1 - ε) * μmin then (1 : ℝ) else 0) ≤
        (d : ℝ) * (Real.exp (-ε) / (1 - ε) ^ (1 - ε)) ^ (μmin / L)) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      (𝔼 s ∈ samples, if (1 + ε) * μmax ≤ lambdaMax (Y s) then (1 : ℝ) else 0) ≤
        (d : ℝ) * (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ (μmax / L)) := by
  sorry

end OMA.S_mo_308934

