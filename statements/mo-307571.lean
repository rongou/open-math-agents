import Mathlib

namespace OMA.S_mo_307571

universe u

open Cardinal

def WeaklyInaccessible (c : Cardinal.{u}) : Prop :=
  ℵ₀ < c ∧ c.IsRegular ∧ Order.IsSuccLimit c

def CardinalComplete {X : Type (u + 1)} (c : Cardinal.{u}) (F : Filter X) : Prop :=
  ∀ A : Set (Set X), Cardinal.mk A < Cardinal.lift.{u + 1} c →
    (∀ a ∈ A, a ∈ F) → ⋂₀ A ∈ F

def AlmostStronglyCompact (δ κ : Cardinal.{u}) : Prop :=
  ∀ (X : ZFSet.{u}) (F : Filter ↥X), F.NeBot → CardinalComplete κ F →
    ∃ U : Ultrafilter ↥X, (U : Filter ↥X) ≤ F ∧ CardinalComplete δ (U : Filter ↥X)

structure TreeOrder (T : Type (u + 1)) where
  lt : T → T → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  predWellOrder : ∀ x, IsWellOrder {y // lt y x} (fun a b => lt a.val b.val)

noncomputable def nodeHeight {T : Type (u + 1)} (r : TreeOrder T) (x : T) :
    Ordinal.{u + 1} :=
  letI := r.predWellOrder x
  Ordinal.type (fun a b : {y // r.lt y x} => r.lt a.val b.val)

def HasTreeProperty (c : Cardinal.{u}) : Prop :=
  ∀ (T : ZFSet.{u}) (r : TreeOrder ↥T), T.card = c →
    (∀ α : Ordinal.{u + 1},
      Cardinal.mk {x // nodeHeight r x = α} < Cardinal.lift.{u + 1} c) →
    ∃ b : Set.Iio c.ord → ↥T, ∀ i j, i < j → r.lt (b i) (b j)

/--
Tim Campion asks at https://mathoverflow.net/questions/307571 whether there exist
a weakly inaccessible cardinal μ with the tree property and a cardinal κ that
is (μ⁺, ∞)-almost strongly compact, with the tree property at every regular
cardinal in [μ, κ).

The first bullet uses weak inaccessibility in the sense of an uncountable
regular limit cardinal. In the second bullet μ⁺ is the successor cardinal.
The opening definition of almost strong compactness uses proper filters and
intersections of families of cardinality strictly below the completeness
parameter. Refinement is the reverse inclusion order on filters, so U ≤ F
means every member of F belongs to U. The quantifier over regular ν uses
the closed lower endpoint and open upper endpoint from the third bullet.

The opening phrase every κ-complete filter ranges over all carriers in the
set-theoretic domain `ZFSet.{u}` for the same pair μ, κ. The assertion is
interpreted internally in this domain, with `Cardinal.{u}` representing its
cardinalities. For every `c : Cardinal.{u}`, the elements of `c.ord.toZFSet`
have cardinality `Cardinal.lift.{u + 1} c`. Every type of this cardinality
in `Type (u + 1)` is equivalent to that carrier, and filter completeness
and ultrafilter refinement are invariant under transport along the equivalence.
In particular, for the chosen κ the carrier `(Order.succ κ).ord.toZFSet`
is in the scope of the same filter quantifier and has internal size κ⁺.
For each carrier X the
members of its internal power set correspond to `Set ↥X`. Applying this
correspondence twice also represents every family of subsets of X.

For the opening tree-property definition, a tree is a strict partial order
with well-ordered strict predecessor sets. The order type of the predecessors
gives the node's level. The tree has exactly c nodes, every level has fewer
than c nodes, and a branch of length c is an increasing sequence indexed by
the ordinals below the initial ordinal of c.

Not stated here: the final paragraph's variants with μ in place of μ⁺ and
with the tree property required only at successors. The three bullets give
the central question.

Controls. Scratch Lean checks compare the cardinality of the elements of a
`ZFSet` with its lifted internal cardinality, check realization of arbitrary
cardinals by initial ordinals and equivalence to other carriers of the same
size, and compare the internal power set with the type of subsets of a
carrier. They also check that the κ⁺ carrier has regular internal cardinality
when κ is infinite. The initial-ordinal check specializes to sizes
one, two, and three. Exhaustive enumeration on one through four nodes
compared branch existence with having one node at each level up to the size
of the tree, among trees satisfying the level bound. A two-point example
checked refinement by a principal ultrafilter and closure under all
intersections of its members.
-/
theorem main :
    ∃ μ κ : Cardinal.{u}, WeaklyInaccessible μ ∧ HasTreeProperty μ ∧
      AlmostStronglyCompact (Order.succ μ) κ ∧
      ∀ ν : Cardinal.{u}, ν.IsRegular → μ ≤ ν → ν < κ → HasTreeProperty ν := by
  sorry

end OMA.S_mo_307571
