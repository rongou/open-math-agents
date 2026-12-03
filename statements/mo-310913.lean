import Mathlib

/-!
# The two-point transport problem
MathOverflow question 310913 asks for the Wasserstein distance between the
uniform measure and another measure on a finite set of points. For two
points at distance D, we solve the finite transport problem exactly: the
minimum cost is D times |p - 1/2|, where p is the target mass at the first
point. The four variables are the entries of a nonnegative coupling; its
row sums are 1/2 and its column sums are p and 1-p.

Source: https://mathoverflow.net/questions/310913
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_310913

def coupling (p a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a+b = 1/2 ∧ c+d = 1/2 ∧ a+c = p ∧ b+d = 1-p

theorem main : ∀ (p D : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D),
    (∀ a b c d, coupling p a b c d → D * |p - 1/2| ≤ D * (b+c)) ∧
    ∃ a b c d, coupling p a b c d ∧ D * (b+c) = D * |p - 1/2| := by sorry

end OMA.S_mo_310913
