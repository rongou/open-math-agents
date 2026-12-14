import Mathlib

/-!
# Division of fibration by Σₙ gives Serre fibration

Source: https://mathoverflow.net/questions/455566
Credit: @bufoproover

Let `p : E → B` be a Hurewicz fibration, as in the linked question, where
`E` and `B` are compact, path-connected, locally path-connected manifolds.
Manifolds are taken to be finite-dimensional Hausdorff second-countable
topological manifolds without boundary, with no restriction relating their
dimensions.

For a natural number `n`, let `Σₙ` be the permutation group on `Fin n`, the
natural numbers strictly less than `n`. Suppose `Σₙ`, with the discrete
topology, acts continuously and non-freely on `E`: some nonidentity
permutation fixes a point. Give `E/Σₙ` the quotient topology, let
`q : E → E/Σₙ` be the orbit projection, and suppose `f : E/Σₙ → B` is the
induced map with `p = f ∘ q`. Must `f` be a Serre fibration?

Write `I = [0,1]`. Homotopy lifting for a space `X` means that every continuous
map `H : I × X → B`, together with a continuous lift of `H` at time zero,
admits a continuous lift on `I × X` extending the given lift. The Hurewicz
condition tests all spaces in the ambient universe. The Serre condition tests
all cubes `I^k` for natural `k`, with the product topology and with `I^0`
the one-point space.

The source also asks whether each cube in the orbit space lifts to a cube
in `E` of dimension at most `k`. A cube here is a continuous map
`c : I^k → E/Σₙ`, not necessarily an embedding. To compare the domains,
a lift of dimension at most `k` means a natural number `m ≤ k` and continuous
maps `r : I^k → I^m` and `l : I^m → E` with `q ∘ l ∘ r = c`.
Thus `l ∘ r` lifts the original parametrized cube, and `m = k` with `r`
the identity is allowed. Both questions are stated affirmatively, with cube
lifting as a separate conclusion rather than a hypothesis for the Serre
conclusion.
-/

namespace OMA.S_mo_455566

open unitInterval

def HasHomotopyLiftingProperty
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : ContinuousMap E B) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (H : ContinuousMap (I × X) B) (g : ContinuousMap X E),
    (∀ x : X, p (g x) = H (0, x)) →
      ∃ L : ContinuousMap (I × X) E,
        (∀ z : I × X, p (L z) = H z) ∧
        (∀ x : X, L (0, x) = g x)

def IsHurewiczFibration.{u, v}
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    (p : ContinuousMap E B) : Prop :=
  ∀ (X : Type (max u v)) [TopologicalSpace X], HasHomotopyLiftingProperty p X

def IsSerreFibration
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : ContinuousMap E B) : Prop :=
  ∀ k : ℕ, HasHomotopyLiftingProperty p (Fin k → I)

theorem main :
    ∀ (n dE dB : ℕ) (E B : Type*) [TopologicalSpace E] [TopologicalSpace B]
      [T2Space E] [T2Space B] [SecondCountableTopology E] [SecondCountableTopology B]
      [ChartedSpace (EuclideanSpace ℝ (Fin dE)) E]
      [ChartedSpace (EuclideanSpace ℝ (Fin dB)) B]
      [CompactSpace E] [CompactSpace B]
      [PathConnectedSpace E] [PathConnectedSpace B]
      [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace B]
      [MulAction (Equiv.Perm (Fin n)) E]
      [ContinuousConstSMul (Equiv.Perm (Fin n)) E],
      (∃ (perm : Equiv.Perm (Fin n)) (x : E), perm ≠ 1 ∧ perm • x = x) →
        ∀ p : ContinuousMap E B, IsHurewiczFibration p →
          let Q := Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) E)
          let q : E → Q := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) E)
          ∀ f : ContinuousMap Q B, (∀ x : E, p x = f (q x)) →
            IsSerreFibration f ∧
              (∀ (k : ℕ) (c : ContinuousMap (Fin k → I) Q),
                ∃ m : ℕ, m ≤ k ∧
                  ∃ (r : ContinuousMap (Fin k → I) (Fin m → I))
                    (l : ContinuousMap (Fin m → I) E),
                    ∀ x : Fin k → I, q (l (r x)) = c x) := by
  sorry

end OMA.S_mo_455566
