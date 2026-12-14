import Mathlib

namespace OMA.S_mo_169010

/-- A randomized first decision. At time zero all actions are available. -/
def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Two decision epochs: choose `a` now, then the revealed feasible set is
`{b}`, forcing the second action to be `b`. The terminal reward is one if
these two actions agree, zero otherwise. Thus the state remembers `a`.
No probability law for `b` is specified. -/
def payoff {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ) (b : A) : ℝ :=
  ∑ a, p a * (if a = b then 1 else 0)

/--
# Markov decision processes: action set revealed at point of decision
Source: https://mathoverflow.net/questions/169010

The no-prior qualification is essential: there need not be a policy optimal
for every possible future revelation. For EVERY finite action universe with
at least two actions, the two-epoch game above has an optimal policy for
each specified revelation, but has no single randomized policy optimal for
all revelations. Each revelation can equivalently be viewed as a degenerate
law of future availability. Consequently an unspecified availability law
cannot in general determine an expected-reward-optimal MDP policy; one must
supply such a law or choose a different criterion (e.g. worst-case reward).
-/
theorem main :
  ∀ (A : Type) [Fintype A] [DecidableEq A], 2 ≤ Fintype.card A →
    (∀ b : A, ∃ q : A → ℝ, IsPolicy q ∧ payoff q b = 1 ∧
      ∀ p : A → ℝ, IsPolicy p → payoff p b ≤ payoff q b) ∧
    ¬ (∃ p : A → ℝ, IsPolicy p ∧
      ∀ b : A, ∀ q : A → ℝ, IsPolicy q → payoff q b ≤ payoff p b) := by sorry

end OMA.S_mo_169010
