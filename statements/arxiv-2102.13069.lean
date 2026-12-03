import Mathlib

/-!
# The planted perceptron probability as a size-biased expectation

Emmanuel Abbe, Shuangping Li, and Allan Sly, *Proof of the Contiguity
Conjecture and Lognormal Limit for the Symmetric Perceptron*,
Section 4.4, the likelihood-ratio identity in the proof of Theorem 2.2.
https://arxiv.org/abs/2102.13069

The planted law conditions a uniform sign matrix and an independent uniform
sign vector on the vector satisfying every row constraint. Its probability
of a matrix event equals the unplanted expectation weighted by the number
of satisfying vectors and divided by the unplanted mean of that number.
-/

namespace OMA.S_arxiv_2102_13069

open scoped BigOperators

abbrev SignVector (n : ℕ) := Fin n → Bool
abbrev SignMatrix (m n : ℕ) := Fin m → SignVector n

def sign (b : Bool) : ℝ := if b then 1 else -1

def satisfies {m n : ℕ} (κ : ℝ) (G : SignMatrix m n) (x : SignVector n) : Prop :=
  ∀ j : Fin m, |∑ i : Fin n, sign (G j i) * sign (x i)| ≤ κ * Real.sqrt n

noncomputable def partitionCount {m n : ℕ} (κ : ℝ) (G : SignMatrix m n) : ℕ := by
  classical
  exact (Finset.univ.filter (satisfies κ G)).card

noncomputable def pairCount {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun p : SignMatrix m n × SignVector n => A p.1 ∧ satisfies κ p.1 p.2)).card

noncomputable def uniformMean {m n : ℕ} (f : SignMatrix m n → ℝ) : ℝ :=
  (∑ G, f G) / Fintype.card (SignMatrix m n)

theorem main : ∀ (m n : ℕ) (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A],
    0 < n → 0 < κ → 0 < pairCount κ (fun _ : SignMatrix m n => True) →
    (pairCount κ A : ℝ) / pairCount κ (fun _ : SignMatrix m n => True) =
      uniformMean (fun G => if A G then (partitionCount κ G : ℝ) else 0) /
        uniformMean (fun G : SignMatrix m n => (partitionCount κ G : ℝ)) := by
  sorry

end OMA.S_arxiv_2102_13069
