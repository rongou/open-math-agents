import Mathlib

/-!
# Spectrum of induced subgraphs of Paley graph

Source: https://mathoverflow.net/questions/258891
Credit: @meat-daemon-404

Let `G_q` be the Paley graph on the finite field `𝔽_q` (`q ≡ 1 (mod 4)`): two distinct
vertices `a, b ∈ 𝔽_q` are adjacent iff `a - b` is a square in `𝔽_q`.
Let `G̃_q` be the random induced subgraph obtained by retaining each vertex independently
with probability `p ∈ (0, 1]` (equivalently, eliminating each vertex i.i.d. with
probability `1 - p`).

Question: For fixed `p ∈ (0, 1]`, does the second largest eigenvalue (in absolute value)
of the adjacency matrix of `G̃_q` scale as `O(√(p q))` with high probability as `q → ∞`
(along prime powers `q ≡ 1 (mod 4)`)?
-/

namespace OMA.S_mo_258891

open scoped BigOperators

/-- The real adjacency matrix of the induced subgraph of the Paley graph on a subset
`S : Finset F` of a finite field `F` with `|F| ≡ 1 (mod 4)`. -/
noncomputable def paleyInducedAdj {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) : Matrix S S ℝ :=
  Matrix.of fun a b =>
    if (a : F) ≠ (b : F) ∧ IsSquare ((a : F) - (b : F)) then (1 : ℝ) else 0

/-- The adjacency matrix of the Paley induced subgraph is symmetric (Hermitian) when
`|F| ≡ 1 (mod 4)` (since `-1` is a square in `𝔽_q`). -/
def SecondEigBounded {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (B : ℝ) : Prop :=
  ∃ hH : (paleyInducedAdj S).IsHermitian,
    (Finset.univ.filter (fun i : S => B < |hH.eigenvalues i|)).card ≤ 1

/-- The exact Bernoulli(`p`) probability that the induced subgraph of the Paley graph on
`F` satisfies `SecondEigBounded S B`. -/
noncomputable def probSecondEigBounded {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (p B : ℝ) : ℝ :=
  letI := Classical.decPred (fun S : Finset F => SecondEigBounded S B)
  ∑ S ∈ (Finset.univ : Finset (Finset F)).filter (fun S => SecondEigBounded S B),
    p ^ S.card * (1 - p) ^ (Fintype.card F - S.card)

theorem main :
    ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
          Fintype.card F % 4 = 1 →
          Q ≤ Fintype.card F →
          1 - ε ≤ probSecondEigBounded (F := F) p (C * Real.sqrt (p * (Fintype.card F : ℝ))) := by
  sorry

end OMA.S_mo_258891
