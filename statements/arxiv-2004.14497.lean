import Mathlib

/-!
# Product bias bound for a linear smoother

Edward H. Kennedy, *Towards Optimal Doubly Robust Estimation of Heterogeneous
Causal Effects*, Proposition 2.
https://arxiv.org/abs/2004.14497

For a bias that factors into two functions, the linear smoother is bounded in
probability by the weight-mass rate times the product of their normalized weighted
Hölder norms. The array entries are the evaluations at the sampled covariates,
and the weights may be signed and random. When every weight is zero, both the
smoother and the bound are zero.
-/

namespace OMA.S_arxiv_2004_14497

open Filter MeasureTheory
open scoped BigOperators

def bigOProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ENNReal, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, μ {ω | C * |v n ω| < |u n ω|} ≤ ε

noncomputable def weightMass {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i, |w i|

noncomputable def weightedNorm {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) : ℝ :=
  (∑ i, (|w i| / weightMass w) * |u i| ^ p) ^ (1 / p)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℕ → ℝ)
    (w u v : (n : ℕ) → Ω → Fin n → ℝ) (p q : ℝ),
    p.HolderConjugate q →
    bigOProb μ (fun n ω => weightMass (w n ω)) (fun n _ => c n) →
    bigOProb μ
      (fun n ω => ∑ i, w n ω i * (u n ω i * v n ω i))
      (fun n ω => c n * weightedNorm (w n ω) (u n ω) p *
        weightedNorm (w n ω) (v n ω) q) := by
  sorry

end OMA.S_arxiv_2004_14497
