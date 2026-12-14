import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
MathOverflow 301492. Both quantifiers on constants matter.
Every fixed real window admits a polynomial-width divisor table. Its final
test requires the two exact cut comparisons. Without an effectiveness
assumption even a countable family of decision procedures cannot suffice.
-/
namespace OMA.S_mo_301492

def ends (xs : List Nat) : List Nat :=
  if h : xs = [] then [] else [xs.min h, xs.max h]

def bin (k i j : Nat) (xs : List Nat) : List Nat :=
  xs.filter fun x => decide (x.log2 = i ∧ k * x / 2^i = j)

def trim (k n : Nat) (xs : List Nat) : List Nat :=
  (List.range (n.log2 + 1)).flatMap fun i =>
    (List.range (2*k)).flatMap fun j => ends (bin k i j xs)

def table (k : Nat) : List Nat → List Nat
  | [] => [1]
  | p :: ps =>
    let xs := table k ps
    trim k (p * ps.prod) (xs ++ xs.map (p * ·))

/-- The gap test squared on the positive branch. -/
def hit (g d : ℝ) (x y : ℕ) : Prop :=
  x < y ∧ (y:ℝ) < d*x ∧ (x:ℝ)*y < g^2*((y:ℝ)-x)^2

def pi3 (g d : ℝ) (n : ℕ) : Prop :=
  ∃ x y : ℕ, x*y = n ∧ hit g d x y

theorem main :
    (∀ g d : ℝ, 1 < g → 1 < d →
      ∃ k : ℕ, 0 < k ∧ ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p) →
        (table k ps).length ≤ (ps.prod.log2 + 1) * (2*k*2) ∧
        (∀ x ∈ table k ps, x ∣ ps.prod) ∧
        (pi3 g d ps.prod ↔ ∃ x ∈ table k ps, hit g d x (ps.prod / x))) ∧
    (∀ u v : ℝ, 2 < u → u < v → v < 3 →
      ∃ n : ℕ, ¬ pi3 2 u n ∧ pi3 2 v n) ∧
    (∀ family : ℕ → ℕ → Prop, ∃ d : ℝ, 2 < d ∧ d < 3 ∧ ∀ i, pi3 2 d ≠ family i) := by sorry

end OMA.S_mo_301492
