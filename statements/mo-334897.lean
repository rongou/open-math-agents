import Mathlib

/-!
# A non-commutative analog of a result concerning a Jacobian pair

Source: https://mathoverflow.net/questions/334897
Asker: user237522
Credit: @evnsnclr

Over any field of characteristic zero, if two elements of the first Weyl algebra
both have total degree greater than one and their commutator is a nonzero scalar,
then both elements have positive degree on each of the two coordinate axes.

The coordinate convention is `y * x - x * y = 1`, as specified in the linked
follow-up, https://mathoverflow.net/questions/335300. The original post's
factorization of `A` with `y ^ t` on the right motivates the normal order
`x ^ i * y ^ j`. In that basis the substitutions `E(x,0)` and `E(0,y)` retain the terms with
`j = 0` and `i = 0`, respectively. These are linear projections on coefficients.
The opening definitions cap the axis degrees below at zero, so an empty
restriction has degree zero. The post's `(1,1)`-degree is the maximum of
`i + j` on the support. Its commutator convention is fixed by
`[ab,c] = a[b,c] + [a,c]b`.

The untwisted rank-one case of https://zenodo.org/records/24701228 applies to
a constant axis restriction by using the eigenvector `1` in the polynomial
representation. Swapping the two generators by an anti-automorphism handles
the other axis.

Controls over the rationals compared normal-order multiplication with
composition on `t ^ n` for `0 ≤ n ≤ 9` and all four monomial exponents from
zero through three. The generator commutator `[y,x]` was one. For the pair
in https://math.stackexchange.com/a/3289464 the commutator was one and the
triples of total, x-axis and y-axis degrees were `(2,2,1)` and `(4,4,2)`.
Replacing its second element by `x` kept the commutator one and gave
`(1,1,0)` for that element, checking the strict degree cutoff. The zero
and constant cases gave zero on both axes.
-/

namespace OMA.S_mo_334897

open scoped BigOperators

/-- Coefficients in the standard ordered basis `x ^ i * y ^ j`. -/
abbrev Weyl (k : Type*) [Field k] := (ℕ × ℕ) →₀ k

/-- Multiply by normal-ordering the middle factor `y ^ p.2 * x ^ q.1`. -/
noncomputable def weylMul {k : Type*} [Field k] (A B : Weyl k) : Weyl k :=
  A.sum fun p a =>
    B.sum fun q b =>
      ∑ r ∈ Finset.range (min p.2 q.1 + 1),
        Finsupp.single (p.1 + q.1 - r, p.2 + q.2 - r)
          (a * b * (↑(p.2.choose r * q.1.descFactorial r) : k))

def totalDegree {k : Type*} [Field k] (A : Weyl k) : ℕ :=
  A.support.sup fun p => p.1 + p.2

def tx {k : Type*} [Field k] (A : Weyl k) : ℕ :=
  (A.support.filter fun p => p.2 = 0).sup Prod.fst

def ty {k : Type*} [Field k] (A : Weyl k) : ℕ :=
  (A.support.filter fun p => p.1 = 0).sup Prod.snd

theorem main : ∀ {k : Type*} [Field k] [CharZero k] (A B : Weyl k),
    (∃ c : k, c ≠ 0 ∧ weylMul A B - weylMul B A = Finsupp.single (0, 0) c) →
    1 < totalDegree A → 1 < totalDegree B →
    0 < tx A ∧ 0 < ty A ∧ 0 < tx B ∧ 0 < ty B := by
  sorry

end OMA.S_mo_334897
