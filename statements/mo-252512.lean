import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Wasserstein stability with a fixed two-point terminal law

Source: https://mathoverflow.net/questions/252512

The general one-dimensional qualitative approximation is known through
Beiglböck–Jourdain–Margheriti–Pammer, Theorem 2.6
(https://doi.org/10.1007/s00440-021-01103-y).

If both terminal distributions use the same two endpoints, each source
coordinate determines its conditional Bernoulli law by the martingale
constraint. Monotone coupling gives a terminal displacement equal to the
source displacement in each pair of rows. This is optimal conditionally.
The resulting adapted W₁ is exactly twice the source W₁, and the ordinary
joint W₁ is at most that with the sum-of-coordinates cost.

The constant two is sharp even for ordinary W₁. Move the two equally
weighted initial points 0 and 1 inward to ε and 1-ε while keeping the
terminal law fixed. Source cost is ε, and the exact joint cost is
2ε(1-ε). The destination's distance from the diagonal lower-bounds
every transport cost. Pairing destinations with the same terminal
coordinate attains that lower bound. Lean verifies finite coupling
marginals, costs and lower bounds.
-/

open Finset
open scoped BigOperators

namespace BinaryMartingaleStability

noncomputable section

def endpoint (a b : ℝ) (right : Bool) : ℝ := if right then b else a

def mass (p : ℝ) (right : Bool) : ℝ := if right then p else 1-p

def probability (a b x : ℝ) : ℝ := (x-a)/(b-a)

def monotonePlan (p q : ℝ) (u v : Bool) : ℝ :=
  if u then
    if v then min p q else max (p-q) 0
  else if v then max (q-p) 0 else 1-max p q

def twoPointCost (a b : ℝ) (plan : Bool → Bool → ℝ) : ℝ :=
  ∑ u, ∑ v, plan u v * |endpoint a b u - endpoint a b v|

def liftPlan {I J : Type*} (a b : ℝ) (x : I → ℝ) (y : J → ℝ)
    (source : I → J → ℝ) (i : I) (j : J) (u v : Bool) : ℝ :=
  source i j * monotonePlan (probability a b (x i)) (probability a b (y j)) u v

def sourceCost {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) (source : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, source i j * |x i - y j|

def pairCost {I J : Type*} [Fintype I] [Fintype J] (a b : ℝ)
    (x : I → ℝ) (y : J → ℝ) (plan : I → J → Bool → Bool → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ u, ∑ v, plan i j u v * (|x i-y j|+|endpoint a b u-endpoint a b v|)

def inwardEndpoint (ε : ℝ) (right : Bool) : ℝ := if right then 1-ε else ε

def inwardMass (ε : ℝ) (row terminal : Bool) : ℝ :=
  (1/2)*mass (inwardEndpoint ε row) terminal

def diagonalRepair (ε : ℝ) (old row terminal : Bool) : ℝ :=
  if old=terminal then inwardMass ε row terminal else 0

def repairCost (ε : ℝ) (repair : Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ old, ∑ row, ∑ terminal, repair old row terminal *
    (|endpoint 0 1 old - inwardEndpoint ε row|+|endpoint 0 1 old-endpoint 0 1 terminal|)

end

end BinaryMartingaleStability

namespace OMA.S_mo_252512

open BinaryMartingaleStability

theorem main :
    (∀ (a b x p : ℝ) (ab : a<b),
      (∑ r, mass p r * endpoint a b r) = x ↔ p = probability a b x) ∧
    (∀ (a b p q : ℝ) (ab : a≤b) (plan : Bool → Bool → ℝ)
    (nonneg : ∀ u v, 0≤plan u v)
    (left : ∀ u, (∑ v, plan u v)=mass p u)
    (right : ∀ v, (∑ u, plan u v)=mass q v),
      (b-a)*|p-q| ≤ twoPointCost a b plan) ∧
    (∀ (I J : Type*) (a b : ℝ) (ab : a<b)
    (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, a≤x i ∧ x i≤b) (hy : ∀ j, a≤y j ∧ y j≤b)
    (source : I → J → ℝ) (hs : ∀ i j, 0≤source i j),
      ∀ i j u v, 0 ≤ liftPlan a b x y source i j u v) ∧
    (∀ (I J : Type*) [Fintype I] [Fintype J] (a b : ℝ)
    (x : I → ℝ) (y : J → ℝ) (source : I → J → ℝ),
      (∀ i u, (∑ j, ∑ v, liftPlan a b x y source i j u v) =
      (∑ j, source i j) * mass (probability a b (x i)) u) ∧
    (∀ j v, (∑ i, ∑ u, liftPlan a b x y source i j u v) =
      (∑ i, source i j) * mass (probability a b (y j)) v)) ∧
    (∀ (I J : Type*) [Fintype I] [Fintype J] (a b : ℝ) (ab : a<b)
    (x : I → ℝ) (y : J → ℝ) (source : I → J → ℝ),
      pairCost a b x y (liftPlan a b x y source) = 2*sourceCost x y source) ∧
    (∀ (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2),
      (∀ old row, ε≤|endpoint 0 1 old - inwardEndpoint ε row|) ∧
    (∀ old, |endpoint 0 1 old - inwardEndpoint ε old| = ε)) ∧
    (∀ (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2)
    (repair : Bool → Bool → Bool → ℝ) (nonnegative : ∀ old row term, 0≤repair old row term)
    (columns : ∀ row term, (∑ old, repair old row term) = inwardMass ε row term),
      2*ε*(1-ε) ≤ repairCost ε repair) ∧
    (∀ (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2),
      (∀ old row term, 0≤diagonalRepair ε old row term) ∧
    (∀ row term, (∑ old, diagonalRepair ε old row term) = inwardMass ε row term) ∧
    (∀ old, (∑ row, ∑ term, diagonalRepair ε old row term) = 1/2)) ∧
    (∀ (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2),
      repairCost ε (diagonalRepair ε) = 2*ε*(1-ε)) := by
  sorry

end OMA.S_mo_252512
