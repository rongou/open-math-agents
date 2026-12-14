import Mathlib

/-!
# Extra ramification and the Iwasawa lambda invariant
https://mathoverflow.net/questions/317181

We work uniformly in the absolute Galois group G of the base (in particular
the cyclotomic Z_p-extension of Q), written additively, possibly nonabelian.
I l is the union of the inertia groups over the rational prime l, empty for
nonprimes. The argument works for every compact group and every such family
of subsets. Use the Galois groups of the extensions in the question.

Maximality is expressed by the universal property of the abelian pro-p
quotient: its kernel is killed by every continuous map to a Hausdorff
topological Z_p-module killing the indicated inertia. Such maps have compact
image, and compact abelian pro-p groups carry their usual continuous Z_p
action. For torsion Iwasawa modules we use the rank definition of lambda
(Z_p-rank, including when mu is positive). Cardinal ranks allow the same
formula without a finiteness hypothesis.
-/

noncomputable section
namespace OMA.S_mo_317181

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddGroup G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M]

def Away (I : ℕ → Set G) (S : Finset ℕ) (q : G →+ M) : Prop :=
  ∀ l, l ∉ S → ∀ g ∈ I l, q g = 0

structure Maximal (p : ℕ) [Fact p.Prime] (I : ℕ → Set G) (S : Finset ℕ)
    (q : G →+ M) : Prop where
  cont : Continuous q
  onto : Function.Surjective q
  away : Away I S q
  universal : ∀ {A : Type} [AddCommGroup A] [Module ℤ_[p] A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℤ_[p] A] [T2Space A]
    (f : G →+ A), Continuous f → Away I S f → q.ker ≤ f.ker

def inertiaSpan (I : ℕ → Set G) (S : Finset ℕ) (q : G →+ M) : Submodule ℤ_[p] M :=
  (Submodule.span ℤ_[p] {x | ∃ l ∈ S, ∃ g ∈ I l, q g = x}).topologicalClosure

theorem main :
    ∀ [CompactSpace G] [T2Space M]
    {X : Type} [AddCommGroup X] [Module ℤ_[p] X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℤ_[p] X] [T2Space X]
    (I : ℕ → Set G) (S : Finset ℕ) (q : G →+ M) (r : G →+ X)
    (hs : Maximal p I S q) (h : Maximal p I ∅ r),
    (∃ f : M →ₗ[ℤ_[p]] X, Continuous f ∧ Function.Surjective f ∧
      (∀ g, f (q g) = r g) ∧ LinearMap.ker f = inertiaSpan (p := p) I S q) ∧
    Module.rank ℤ_[p] X ≤ Module.rank ℤ_[p] M ∧
    Module.rank ℤ_[p] M = Module.rank ℤ_[p] X +
      Module.rank ℤ_[p] (inertiaSpan (p := p) I S q) := by
  sorry

end OMA.S_mo_317181
