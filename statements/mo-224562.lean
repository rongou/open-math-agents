import Mathlib

/-!
# all subsets borel

Source: https://mathoverflow.net/questions/224562
Credit: @sebastianbachmaier

The whole post (MathOverflow 224562, read through the public API on 1 December 2026) reads:
  Assume Martin's axiom plus $\neg CH$. It is well known, via almost disjoint forcing, that every
  set of reals of size less than continuum is an example of a metric space whose subsets are all
  relatively $F_{\sigma}$ and hence Borel. Now suppose (along with $MA + \neg CH$) that every
  subset of a metric space $X$ is Borel. Must every subset of $X$ be $F_{\sigma}$?

What is stated: the affirmative answer. Assuming Martin's axiom and the negation of the continuum
hypothesis, in every metric space in which every subset is Borel, every subset is F_σ.

Reading choices:
* Martin's axiom in its usual form: for every nonempty partial order P with the countable chain
  condition and every family of fewer than continuum many dense subsets of P there is a filter
  on P that meets every set of the family. Dense: every condition has an extension (a smaller
  element) in the set. ccc: every set of pairwise incompatible elements is countable, where two
  elements are compatible when they have a common lower bound. A filter on P is Mathlib's
  `Order.PFilter P` (nonempty, upward closed, any two members have a common lower bound in it).
* `MartinsAxiom` quantifies over partial orders in the lowest universe `Type`. This is the full
  axiom: Martin's axiom for all ccc partial orders follows from its restriction to ccc partial
  orders of size less than continuum, and each of those is isomorphic to one in `Type`.
* The negation of CH is ℵ₁ < continuum.
* X is any metric space, in any universe, not assumed separable. Borel refers to the Borel
  σ-algebra of the metric topology (`borel X`), and F_σ means a countable union of closed sets
  (`IsFsigma`; the empty union is allowed by taking empty sets).

Status not known to me. The page has one answer, copied from a comment, which only recalls that
without MA and not CH a set of reals with all subsets relatively Borel but not all relatively
F_σ is consistent (A. Miller); it does not settle the question.
-/

namespace OMA.S_mo_224562

/-- The countable chain condition: every set of pairwise incompatible elements is countable. -/
def CCC (P : Type) [PartialOrder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : P, r ≤ p ∧ r ≤ q) → A.Countable

/-- Martin's axiom: for every nonempty ccc partial order `P` and every family `Ds` of fewer than
continuum many dense subsets of `P`, some filter on `P` meets every member of `Ds`. -/
def MartinsAxiom : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], CCC P →
    ∀ Ds : Set (Set P), Cardinal.mk Ds < Cardinal.continuum →
      (∀ D ∈ Ds, ∀ p : P, ∃ d ∈ D, d ≤ p) →
      ∃ G : Order.PFilter P, ∀ D ∈ Ds, ∃ d ∈ D, d ∈ G

/-- `s` is an F_σ set: a countable union of closed sets. -/
def IsFsigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ s = ⋃ n : ℕ, F n

/-- Under Martin's axiom and the negation of CH, if every subset of a metric space `X` is Borel
then every subset of `X` is F_σ. -/
theorem main :
    MartinsAxiom → Cardinal.aleph 1 < Cardinal.continuum →
      ∀ (X : Type*) [MetricSpace X], (∀ s : Set X, @MeasurableSet X (borel X) s) →
        ∀ s : Set X, IsFsigma s := by
  sorry

end OMA.S_mo_224562
