import Mathlib

/-! # Passing motivic decompositions from rational to algebraic equivalence
Source: https://mathoverflow.net/questions/238155

We use the correspondence-ring formulation of motives. For a smooth projective `X`,
`R` and `S` are its endomorphism rings of correspondences before and after changing
adequate equivalence. The identity is the diagonal correspondence. The quotient
`q` is surjective, and in the idempotent completion a direct sum of `M(X)` is
specified by a complete family of orthogonal projectors. A summand belonging to `e`
splits further precisely when the corner with identity `e` has a nontrivial idempotent.

The first assertion applies to all coarser adequate equivalences. For algebraic
equivalence with rational coefficients we use the classical nilpotence theorem for
algebraically trivial self-correspondences (Voevodsky–Voisin): `NilKernel q`. The
second assertion derives lifting of arbitrary finite decompositions and equivalence
of indecomposability of every summand from this geometric input. In particular the
possible numbers of nonzero summands are the same, and an indecomposable summand
cannot disappear or split further modulo algebraic equivalence. No nilpotence
assumption is made for arbitrary coarser adequate equivalences in the first assertion.

For the example, take the Artin motive of `Spec ℂ` over `ℝ`, with rational
coefficients. The two components of the fiber square are the graphs of the identity
and conjugation. Zero-dimensional cycles there are unchanged by passage from rational
to algebraic equivalence. Composition is multiplication in the group algebra of the
group of order two, presented explicitly on pairs below. This smooth projective
variety is not a projective space over `ℝ`.
-/

namespace OMA.S_mo_238155

universe u v w

open scoped BigOperators

def Supported {R : Type*} [Ring R] (e a : R) : Prop := e * a = a ∧ a * e = a

def CompleteAt {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (p : ι → R) (e : R) : Prop :=
  (∀ i ∈ s, p i * p i = p i) ∧
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) ∧
  ∑ i ∈ s, p i = e

def NilKernel {R S : Type*} [Ring R] [Ring S] (q : R →+* S) : Prop :=
  ∀ a, q a = 0 → IsNilpotent a

def NoFurtherSplit {R : Type*} [Ring R] (e : R) : Prop :=
  ∀ a, a * a = a → Supported e a → a = 0 ∨ a = e

abbrev QuadraticCycles := ℚ × ℚ

def compose (x y : QuadraticCycles) : QuadraticCycles :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem main :
    (∀ (R : Type u) (S : Type v) [Ring R] [Ring S] (q : R →+* S)
        (ι : Type w) (s : Finset ι) (p : ι → R),
      CompleteAt s p 1 →
      CompleteAt s (fun i => q (p i)) 1 ∧
      (∃ t : Finset ι, (∀ i, i ∈ t ↔ i ∈ s ∧ q (p i) ≠ 0) ∧
        CompleteAt t (fun i => q (p i)) 1 ∧ t.card ≤ s.card)) ∧
    (∀ (R : Type u) (S : Type v) [Ring R] [Ring S] (q : R →+* S),
      Function.Surjective q → NilKernel q →
      (∀ e : R, e * e = e →
        (q e = 0 ↔ e = 0) ∧ (NoFurtherSplit (q e) ↔ NoFurtherSplit e)) ∧
      (∀ (ι : Type w) (s : Finset ι),
        (∃ p : ι → R, CompleteAt s p 1 ∧ ∀ i ∈ s, p i ≠ 0) ↔
        (∃ p : ι → S, CompleteAt s p 1 ∧ ∀ i ∈ s, p i ≠ 0)) ∧
      (∀ (ι : Type w) (s : Finset ι) (p : ι → S), CompleteAt s p 1 →
        ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i)) ∧
    (∃ p m : QuadraticCycles,
      p = (1 / 2, 1 / 2) ∧ m = (1 / 2, -(1 / 2)) ∧
      p ≠ 0 ∧ m ≠ 0 ∧ compose p p = p ∧ compose m m = m ∧
      compose p m = 0 ∧ compose m p = 0 ∧ p + m = (1, 0)) := by
  sorry

end OMA.S_mo_238155
