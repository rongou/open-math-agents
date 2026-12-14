import Mathlib

/-!
# Repeated prime solutions and integral points on a congruent number curve

https://mathoverflow.net/questions/505998

Use the two right-hand sides as printed: the first uses the cubic and the
third uses a quadratic term. Fixing the integers `n, x, k` gives two
defects. The prime divides the first, and the signed shift `s - 3*x`
divides the second. The square equation gives the numerator of the prime
in terms of this shift. This yields a divisor search and, when a defect
vanishes, an exact algebraic description of that branch too.

The first defect vanishes precisely when the pair `(x, k/8)` is an
integral point with `k = 8*y`. A prime larger than the absolute defect
forces this branch. Once on the curve, the remaining divisor condition
still applies. Several small primes can occur off the curve, even for
a curve with integral points.

The final clause checks each fixed `(n,x,k)` reported in the post against
the printed system, up to its prime cutoff, allowing either sign of `s`.
The prime cutoff alone permits arbitrarily large admissible `x`, even
with positive `k,s` and the fixed prime `2`. Thus the aggregate totals,
including the one for `n = 17`, require further search bounds.
-/

namespace OMA.S_mo_505998

def cubic (n x : ℤ) : ℤ := x^3 - n^2*x

abbrev IntegralPoint (n x y : ℤ) : Prop := y^2 = cubic n x

abbrev Admissible (n x : ℤ) : Prop := x ≠ 0 ∧ x ≠ n ∧ x ≠ -n

/-- The original system. At modulus zero, integer congruence is equality. -/
abbrev Solves (n x k s : ℤ) (p : ℕ) : Prop :=
  Admissible n x ∧ p.Prime ∧
  (k^2 ≡ 64*cubic n x [ZMOD (p : ℤ)]) ∧
  s^2 = k*(p : ℤ) + 4*n^2 - 3*x^2 ∧
  (k^2 ≡ 64*(x^2 - n^2*x) [ZMOD |s - 3*x|])

def cubicDefect (n x k : ℤ) : ℤ := k^2 - 64*cubic n x

def quadraticDefect (n x k : ℤ) : ℤ := k^2 - 64*(x^2 - n^2*x)

def primeNumerator (n x d : ℤ) : ℤ := d^2 + 6*x*d + 12*x^2 - 4*n^2

structure Observation where
  n : ℤ
  x : ℤ
  k : ℤ
  y : ℤ
  solutions : List (ℕ × ℤ)

/-- The reported triples with their integral ordinates and recomputed pairs `(p, s)`. -/
def observations : List Observation :=
  [⟨5, -4, 48, 6, [(3, -14)]⟩,
   ⟨6, -2, 64, 8, [(3, -18), (3, 18)]⟩,
   ⟨6, 12, 288, 36, [(3, 24), (19, 72)]⟩,
   ⟨6, 18, 576, 72, [(2, -18), (2, 18), (3, 30), (29, 126), (47, -162), (47, 162),
     (857, 702), (2837, 1278)]⟩,
   ⟨34, -2, 384, 48, []⟩,
   ⟨41, -9, 960, 120, []⟩,
   ⟨65, -16, 2016, 252, []⟩,
   ⟨65, -25, 2400, 300, [(569, 1175), (619, 1225)]⟩]

theorem main :
    (∀ (n x k d : ℤ) (p : ℕ),
      Solves n x k (d + 3*x) p ↔
        Admissible n x ∧ p.Prime ∧
        (p : ℤ) ∣ cubicDefect n x k ∧ d ∣ quadraticDefect n x k ∧
        k*(p : ℤ) = primeNumerator n x d) ∧
    (∀ (n x k : ℤ) (p : ℕ), k ≠ 0 →
      ((∃ s, Solves n x k s p) ↔
        Admissible n x ∧ p.Prime ∧ (p : ℤ) ∣ cubicDefect n x k ∧
        ∃ d : ℤ, d ∣ quadraticDefect n x k ∧
          k ∣ primeNumerator n x d ∧ (p : ℤ) = primeNumerator n x d / k)) ∧
    (∀ n x k : ℤ,
      cubicDefect n x k = 0 ↔ ∃ y : ℤ, k = 8*y ∧ IntegralPoint n x y) ∧
    (∀ (n x k s : ℤ) (p : ℕ), Solves n x k s p →
      (cubicDefect n x k ≠ 0 → p ≤ (cubicDefect n x k).natAbs) ∧
      (quadraticDefect n x k ≠ 0 →
        (s - 3*x).natAbs ≤ (quadraticDefect n x k).natAbs)) ∧
    (∀ (n x y s : ℤ) (p : ℕ), IntegralPoint n x y →
      (Solves n x (8*y) s p ↔
        Admissible n x ∧ p.Prime ∧
        s^2 = (8*y)*(p : ℤ) + 4*n^2 - 3*x^2 ∧ (s - 3*x) ∣ 64*x^2*(x - 1))) ∧
    ((∃ y : ℤ, IntegralPoint 5 (-4) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 5 (-7) y) ∧
      Solves 5 (-7) 24 (-1) 2 ∧ Solves 5 (-7) 24 (-5) 3 ∧ Solves 5 (-7) 24 (-37) 59) ∧
    ((∃ y : ℤ, IntegralPoint 34 (-2) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 34 (-12) y) ∧
      Solves 34 (-12) 528 76 3 ∧ Solves 34 (-12) 528 188 59) ∧
    ((¬ ∃ y : ℤ, IntegralPoint 17 10 y) ∧ Solves 17 10 84 32 2 ∧ Solves 17 10 84 38 7) ∧
    (∀ n bound : ℤ, ∃ x k s : ℤ, bound < x ∧ 0 < k ∧ 0 < s ∧ Solves n x k s 2) ∧
    (∀ row ∈ observations,
      row.k = 8*row.y ∧ IntegralPoint row.n row.x row.y ∧
      ∀ (p : ℕ) (s : ℤ), (p ≤ 5000 ∧ Solves row.n row.x row.k s p) ↔
        (p, s) ∈ row.solutions) := by sorry

end OMA.S_mo_505998
