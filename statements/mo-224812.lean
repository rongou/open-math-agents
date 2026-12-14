import Mathlib

/-!
# Which fields have no extensions of degree divisible by a fixed prime?

Source: https://mathoverflow.net/questions/224812
Credit: @sebastianbachmaier

The whole post (MathOverflow 224812, read through the public API on 30 November 2026, when it
had no answer) reads:
  Let $p$ be a prime. What are the most general examples of a field $K$ such that for any finite
  extension $L/K$ the degree $[L:K]$ is prime to $p$?
  Certainly, there are algebraically closed examples an fields whose absolute Galois group
  consists of $2$ elements (if $p\neq 2$; does there exist a classification of fields of this
  sort?). More generally, one may start with a $k$ whose absolute Galois group is abelian and
  take $K$ being the maximal ind-$p$-extension of $k$. So, can one classify fields with abelian
  Galois groups (my ideas: finite and quais-finite fields, $l((t))$ for $l$ being algebraically
  closed, and their ultraproducts)? Do there exists any fields of the sort I want with
  non-abelian Galois groups?

What is stated: the last question, the only one of the post that has a yes or no answer, as the
affirmative claim: for every prime p there is a field K such that the degree of every finite
extension of K is prime to p and the absolute Galois group of K is not abelian.

What is not stated: the questions asking for the most general examples and for classifications,
which name no definite statement.

Reading choices:
* 'Let p be a prime': the claim is made for every prime p.
* A field of the sort I want: a field K such that for every finite extension L of K the degree
  [L : K] is not divisible by p. Finite extensions are fields L with a K-algebra structure that
  are finite-dimensional over K; they are taken in `Type`, the universe of K, which loses
  nothing since every finite extension of K is isomorphic to one in that universe.
* The absolute Galois group of K is the group of K-automorphisms of an algebraic closure,
  `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K` (Mathlib's `Field.absoluteGaloisGroup K`; it is
  the Galois group of the separable closure over K). Not abelian: two of its elements do not
  commute.

Expected to be true (argument not checked by machine): for a prime q different from p, let K be
the fixed field in an algebraic closure of Q of a Sylow pro-q subgroup of the absolute Galois
group of Q. Every finite extension of K has degree a power of q, and the Sylow pro-q subgroups
of the absolute Galois group of Q are not abelian.
-/

namespace OMA.S_mo_224812

/-- For every prime `p` there is a field `K` such that the degree of every finite extension of
`K` is prime to `p` and the absolute Galois group of `K` is not abelian. -/
theorem main :
    ∀ p : ℕ, p.Prime →
      ∃ (K : Type) (_ : Field K),
        (∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
          ¬ p ∣ Module.finrank K L) ∧
        ∃ σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ * τ ≠ τ * σ := by
  sorry

end OMA.S_mo_224812
