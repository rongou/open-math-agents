import OMAStatements.S_arxiv_2111_13688

/-!
# Reduction R1 for arxiv-2111.13688 (Strong Lonely Runner Conjecture, obstruction form)

Credit: @bigdegenenergy (reduction); statement credit @faddat.

Split on the dimension parameter d:

* H1 (provable now, the classical small cases): d = 1 and d = 2, that is 3 and 4 runners
  of which one is static. Rifford proves these with N = 1 (interval-covering argument for
  the 1- and 2-dimensional covering problem, with the closed boundary cases, e.g. speeds (2, 1)
  at t = 1/3 for d = 1, handled explicitly).
* H2 (open remainder): every d ≥ 3.

Combination: for d ≥ 1, either d ≤ 2 (use H1) or d ≥ 3 (use H2).
-/

namespace OMA.R_arxiv_2111_13688_R1

/-- Special case d ∈ {1, 2}: three or four runners, one static. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 2 →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

/-- Open remainder: d ≥ 3 (five or more runners, one static). -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_13688.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  intro d hd
  rcases Nat.lt_or_ge 2 d with h | h
  · exact h2 d (by omega)
  · exact h1 d hd h

end OMA.R_arxiv_2111_13688_R1
