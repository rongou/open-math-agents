import OMAReductions.R_arxiv_2212_04444_R1

/-!
# Consecutive comparisons for the first planar transition

The index k corresponds to 2k+1 vectors. Comparing k with k+1 therefore
uses upper frame size N = 2k+3. This divides the monotonicity clause of
Ben Av et al., Conjecture 3.3, into the initial comparison, 49,997
remaining finite comparisons, and a quantitative tail beginning at N=100001.
-/

namespace OMA.R_arxiv_2212_04444_R1_H1_R2

open OMA.S_arxiv_2212_04444

/-- The three-vector transition is log 3 / log 2, the uniform lower bound
for larger odd frame sizes in Ben Av et al., Theorem 1.1. -/
def H1 : Prop := transition 1 ≤ transition 2

/-- The remaining 49,997 consecutive comparisons below upper size 100001. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k < 49999 → transition k ≤ transition (k + 1)

/-- Strict increase at all upper sizes N ≥ 100001, with a quantitative gap. -/
def H3 : Prop :=
  ∀ k : ℕ, 49999 ≤ k →
    (19 : ℝ) / 100 / (2 * (k : ℝ) + 3)^3 < transition (k + 1) - transition k

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2212_04444_R1.H1 := by
  intro first middle tail
  have step (k : ℕ) (hk : 1 ≤ k) : transition k ≤ transition (k + 1) := by
    by_cases hfirst : k = 1
    · subst k
      exact first
    by_cases hmid : k < 49999
    · exact middle k (by omega) hmid
    · have htail := tail k (by omega)
      have hpos : (0 : ℝ) < (19 : ℝ) / 100 / (2 * (k : ℝ) + 3)^3 := by positivity
      linarith only [htail, hpos]
  have walk (a d : ℕ) (ha : 1 ≤ a) : transition a ≤ transition (a + d) := by
    induction d with
    | zero => simp
    | succ d ih => exact le_trans ih (step (a + d) (by omega))
  intro a ha b _ hab
  have h := walk a (b - a) ha
  rwa [show a + (b - a) = b by omega] at h

end OMA.R_arxiv_2212_04444_R1_H1_R2
