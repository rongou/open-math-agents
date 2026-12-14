import Mathlib

namespace OMA.S_mo_145278

/--
Formalization of the radical-solvability reductions for the first two parametric
solvable septics in MathOverflow 145278 ("Parametric Solvable Septics?"):
1. De Moivre's septic `P_{a,b}(x) = x^7 + 7 a x^5 + 14 a^2 x^3 + 7 a^3 x + b`:
   under the substitution `x = u - a / u` (`u ≠ 0`), `P_{a,b}(x) = u^{-7} ((u^7)^2 + b u^7 - a^7)`,
   so any `u ≠ 0` whose 7th power solves the quadratic `t^2 + b t - a^7 = 0` gives a root.
2. The second parametric septic `Q_a(x) = x^7 + 21 x^5 + 35 x^3 + 7 x + a (7 x^6 + 35 x^4 + 21 x^2 + 1)`:
   `2 Q_a(x) = (1 + a) (x + 1)^7 + (1 - a) (x - 1)^7`, so for `a ≠ -1` and `w ≠ 1` with
   `w^7 = (a - 1) / (a + 1)`, `x = (w + 1) / (w - 1)` is a root of `Q_a`.
-/
def septic1 {K : Type*} [CommRing K] (a b x : K) : K :=
  x ^ 7 + 7 * a * x ^ 5 + 14 * a ^ 2 * x ^ 3 + 7 * a ^ 3 * x + b

def septic2 {K : Type*} [CommRing K] (a x : K) : K :=
  x ^ 7 + 21 * x ^ 5 + 35 * x ^ 3 + 7 * x + a * (7 * x ^ 6 + 35 * x ^ 4 + 21 * x ^ 2 + 1)

theorem main :
    ∀ {K : Type*} [Field K],
      (∀ a b u : K, u ≠ 0 →
        septic1 a b (u - a / u) = ((u ^ 7) ^ 2 + b * u ^ 7 - a ^ 7) / u ^ 7) ∧
      (∀ a x : K,
        2 * septic2 a x = (1 + a) * (x + 1) ^ 7 + (1 - a) * (x - 1) ^ 7) ∧
      (∀ a w : K, (2 : K) ≠ 0 → a + 1 ≠ 0 → w - 1 ≠ 0 →
        w ^ 7 = (a - 1) / (a + 1) →
        septic2 a ((w + 1) / (w - 1)) = 0) := by
  sorry

end OMA.S_mo_145278
