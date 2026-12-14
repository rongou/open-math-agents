import Mathlib

/-!
# Weak classes of diophantine functions

Source: https://mathoverflow.net/questions/116779 (2012).
Credit: @markbentzjr

The post recalls the Matiyasevich–Robinson reduction of arbitrary Diophantine equations to
equations in 13 unknowns and asks what happens when one considers only Diophantine equations
arising from primitive recursive functions.  In particular, is the least uniform number of
unknowns needed in that restricted setting strictly below 13, or is it still 13?

The statement below is the positive form of the strict-improvement alternative: there is a
uniform total-variable bound `n < 13` which suffices for the graph of every primitive recursive
function.

## Formalization notes

* We use unary primitive recursive functions `Nat.Primrec`.  This is the usual coded form of
  the primitive recursive functions of finite arity: finite tuples of natural numbers are coded
  by primitive recursive pairing functions.
* A representation with `m` auxiliary unknowns is an integer polynomial `p` in variables indexed
  by `(Fin 2) ⊕ (Fin m)`.  The first two variables are the input `x` and output `y`, and
  `p (x,y,z) = 0` for some natural-valued auxiliary vector `z` exactly when `y = f x`.
  This is the finite-variable form of Mathlib's `Poly`/`Dioph` representation.
* The parameter `n` in `DiophantineGraphRepresentationIn` counts all unknowns, including the
  graph variables `x` and `y`, matching the terminology “13 unknowns.”  Since unused variables
  may always be added, exact and at-most-`n` formulations are equivalent.
* The original post does not specify a particular computational notion of reduction, so the
  proposition below records the sharp uniform numerical bound without asserting additional
  effectivity of the map from a primitive recursive function to its representing polynomial.
-/

namespace OMA.S_mo_116779

/-- The two graph coordinates `(x,y)` as a function on `Fin 2`. -/
def graphPair (x y : ℕ) : Fin 2 → ℕ :=
  fun i => if i.val = 0 then x else y

/-- The graph of `f` has a Diophantine representation using exactly `n` natural-valued
unknowns, where `n = 2 + m` and `m` is the number of auxiliary unknowns. -/
def DiophantineGraphRepresentationIn (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, ∃ p : Poly ((Fin 2) ⊕ (Fin m)),
    2 + m = n ∧
      ∀ x y : ℕ,
        y = f x ↔ ∃ z : Fin m → ℕ,
          p (Sum.elim (graphPair x y) z) = 0

/-- Every primitive recursive function has a Diophantine graph representation with `n` total
unknowns. -/
def UniformPrimitiveRecursiveRepresentationIn (n : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Nat.Primrec f → DiophantineGraphRepresentationIn n f

/-- Positive form of the post's strict-improvement question: primitive recursive graphs admit
a uniform Diophantine representation using fewer than 13 unknowns. -/
def ImprovedPrimitiveRecursiveDiophantineBound : Prop :=
  ∃ n : ℕ, n < 13 ∧ UniformPrimitiveRecursiveRepresentationIn n

/-- Main formal statement of the question. -/
theorem main : ImprovedPrimitiveRecursiveDiophantineBound := by
  sorry

end OMA.S_mo_116779
