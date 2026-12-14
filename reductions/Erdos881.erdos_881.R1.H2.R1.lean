import OMAReductions.R_Erdos881_erdos_881_R1

/-! Reduction Erdos881.erdos_881.R1.H2.R1 of step Erdos881.erdos_881.R1.H2 (minimal asymptotic
additive bases of order at least two). The order is split at two.

H1 is the case of order exactly two: A is a minimal asymptotic basis of order 2, and one wants an
infinite B inside A with A minus B an asymptotic basis of order 3. It can be proved without the
minimality hypothesis, by a case split on whether some difference u at least 1 occurs between
infinitely many pairs of elements of A. If one does, B is taken sparse inside the set of a in A
with a + u in A, and a blocked n would force more than 2j + j^2 elements into a set of at most
that size. If none does, the gaps of A tend to infinity, B is any sufficiently sparse subset of A,
and two pigeonhole steps on small elements of A rule out a blocked n.

H2 is the open rest: minimal bases of order at least 3. -/

namespace OMA.R_Erdos881_erdos_881_R1_H2_R1

/-- Minimal asymptotic bases of order exactly two. -/
def H1 : Prop :=
  ∀ (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder 2 A →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3

/-- The open rest: minimal asymptotic bases of order at least three. -/
def H2 : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A → 3 ≤ k →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos881_erdos_881_R1.H2 := by
  intro h1 h2 k A hA hk
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have hk2 : k = 2 := by omega
    subst hk2
    exact h1 A hA
  · exact h2 k A hA hk3

end OMA.R_Erdos881_erdos_881_R1_H2_R1
