import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# First adjacency among asynchronously moving walkers on a discrete torus

On the side-(n+2), dimension-(d+1) torus, choose one of k+2 walkers
and one signed coordinate direction uniformly at each tick. The stopping time
is the first index, including zero, at which two distinct walkers are neighbors.
Walkers may start on the same vertex. Each finite move word has equal probability.

The backward recursion computes the complete tail, including survival at time zero.
For every initial configuration it brackets the mean hitting time using a finite sum
and a geometrically vanishing error. Taking the maximum over all starts at each
finite horizon also gives the computable upper bound a/(1-q) on the worst-case
mean, where a is the largest truncated mean and q is the largest survival probability.
This finite bound becomes exact in the limit and applies for any number of walkers.

Source: https://mathoverflow.net/questions/169297
-/

namespace OMA.S_mo_169297
open Finset
noncomputable section
/-- Parameters n,d,k represent side n+2, dimension d+1, and k+2 walkers. -/
abbrev Site (n d:ℕ) := Fin (d+1) → ZMod (n+2)
abbrev Config (n d k:ℕ) := Fin (k+2) → Site n d
abbrev Move (d k:ℕ) := Fin (k+2) × Fin (d+1) × Bool

def shift {n d:ℕ} (x:Site n d) (j:Fin (d+1)) (up:Bool) : Site n d :=
  Function.update x j (x j + if up then 1 else -1)

def advance {n d k:ℕ} (x:Config n d k) (m:Move d k) : Config n d k :=
  Function.update x m.1 (shift (x m.1) m.2.1 m.2.2)

def adjacent {n d k:ℕ} (x:Config n d k) : Prop :=
  ∃ i j : Fin (k+2), i≠j ∧ ∃ h : Fin (d+1), ∃ b : Bool, x i=shift (x j) h b

instance {n d k:ℕ} (x:Config n d k) : Decidable (adjacent x) :=
  Classical.propDecidable _

def moves (d k:ℕ) : ℕ := Fintype.card (Move d k)

/-- Indicator of avoiding every neighboring pair at times 0 through t inclusive. -/
def pathSafe {n d k:ℕ} : (t:ℕ) → Config n d k → (Fin t→Move d k) → ℝ
  | 0,x,_ => if adjacent x then 0 else 1
  | t+1,x,w => if adjacent x then 0 else pathSafe t (advance x (w 0)) (fun i=>w i.succ)

/-- Each sequence of the specified individual-walker updates has the same probability. -/
def tail {n d k:ℕ} (t:ℕ) (x:Config n d k) : ℝ :=
  (∑ w:Fin t→Move d k, pathSafe t x w)/(moves d k:ℝ)^t

def mean {n d k:ℕ} (x:Config n d k) : ℝ := ∑' t:ℕ, tail t x

/-- Backward iteration of the finite killed transition matrix. -/
def survival {n d k:ℕ} : ℕ → Config n d k → ℝ
  | 0,x => if adjacent x then 0 else 1
  | t+1,x => if adjacent x then 0 else (∑ m:Move d k, survival t (advance x m))/(moves d k:ℝ)

def block (n d:ℕ) := (d+1)*(n+2)
def unitError (n d k:ℕ) : ℝ := (1/(moves d k:ℝ))^(block n d)

variable {n d k : ℕ}
def worst (f:Config n d k→ℝ) := Finset.univ.sup' Finset.univ_nonempty f
def partialMean (m:ℕ) (x:Config n d k) := ∑t∈range m,survival t x

theorem main : ∀ n d k : ℕ,
    (∀ (t : ℕ) (x : Config n d k), tail t x = survival t x) ∧
    (∀ (j : ℕ) (x : Config n d k), partialMean (j*block n d) x ≤ mean x ∧
       mean x ≤ partialMean (j*block n d) x +
         (1-unitError n d k)^j*((block n d : ℝ)/unitError n d k)) ∧
    (∀ m : ℕ, block n d ≤ m →
      let q := worst (@survival n d k m)
      let a := worst (@partialMean n d k m)
      q < 1 ∧ a ≤ worst (@mean n d k) ∧ worst (@mean n d k) ≤ a/(1-q)) := by
  sorry

end
end OMA.S_mo_169297
