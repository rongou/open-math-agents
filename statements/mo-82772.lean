import Mathlib
/-! # Forcing and divisibility
https://mathoverflow.net/questions/82772

Conditions are nonempty congruence cylinders (a basis equivalent by CRT to finite prime-power conditions). Closed infinitary instances below implement numerical substitution for existential quantification. Only arithmetic formula families are needed: the refutation exhibits an explicit sentence in this fragment, with factorial and least residue as definitional extensions of arithmetic.
-/
namespace OMA.S_mo_82772
open MeasureTheory
open scoped ENNReal
abbrev X := {x : ℕ → ℕ // ∀ m > 0, x m < m ∧ ∀ n > 0, m ∣ n → x n % m = x m}
def modulus (k : ℕ) := (k+3).factorial
structure Cond where
 m : ℕ
 r : ℕ
 valid : r < m
def Ext (q p : Cond) := p.m ∣ q.m ∧ q.r % p.m = p.r
def Fits (x : X) (p : Cond) := x.val p.m = p.r
inductive F where
 | res (m r : ℕ) | disj (u v : F) | neg (u : F) | ex (u : ℕ → F)
def TrueAt (x : X) : F → Prop
 | .res m r => x.val m = r
 | .disj u v => TrueAt x u ∨ TrueAt x v
 | .neg u => ¬ TrueAt x u
 | .ex u => ∃ k, TrueAt x (u k)
def Forces (p : Cond) : F → Prop
 | .res m r => 0 < m ∧ m ∣ p.m ∧ p.r % m = r
 | .disj u v => Forces p u ∨ Forces p v
 | .neg u => ∀ q, Ext q p → ¬ Forces q u
 | .ex u => ∃ k, Forces p (u k)
/-- The arithmetic sentence: for no k ≥ a does n mod (k+3)! lie in [0,k]. -/
def sentence (a : ℕ) : F := .neg (.ex fun j => .ex fun t => .res (modulus (a+j)) (t % (a+j+1)))
theorem main : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
 (∀ m > 0, ∀ r < m, μ {x : X | x.val m = r} = (m : ℝ≥0∞)⁻¹) →
 μ {x : X | ∀ a, TrueAt x (sentence a) → ∃ p, Fits x p ∧ Forces p (sentence a)} = 0 := by sorry
end OMA.S_mo_82772
