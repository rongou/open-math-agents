import Mathlib

/-!
# Recovering a coordinate from uniformly sampled binary sparse vectors

Source: https://mathoverflow.net/questions/243757
Credit: @masmt555

The author specifies the full Hamming ball, including zero. Consequently the
mean at sparsity one is n + 1. The illustrative value n uses draws conditioned
on being nonzero. Independent draws here have replacement.

The first assertion gives a finite expression for the requested average, using
the recovery-set count of Gruica, Bar-Lev, Ravagnani and Yaakobi
(https://arxiv.org/abs/2401.15722). The second asks for matching order bounds
at logarithmic sparsity. The last asks whether a minimizing choice can indeed
have the suggested logarithmic growth, and gives the order of the mean there.
-/

namespace OMA.S_mo_243757

open Filter
open scoped Asymptotics ENNReal

abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- All vectors of Hamming weight at most k in dimension n. -/
def ball (n k : ℕ) : Finset (Vec n) :=
  Finset.univ.filter fun v => (Finset.univ.filter fun i => v i ≠ 0).card ≤ k

/-- The first coordinate vector in each positive dimension. -/
def target (n : ℕ) : Vec n := fun i => if i.val = 0 then 1 else 0

/-- The probability that t independent uniform draws have not spanned the target. -/
noncomputable def failure (n k t : ℕ) : ℝ≥0∞ := by
  classical
  let B := ball n k
  let failed := (Finset.univ : Finset (Fin t → B)).filter fun f =>
    target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))
  exact (failed.card : ℝ≥0∞) / (B.card : ℝ≥0∞) ^ t

/-- The expectation of the first time the target belongs to the span. -/
noncomputable def mean (n k : ℕ) : ℝ≥0∞ := ∑' t : ℕ, failure n k t

/-- The finite counting formula in terms of subsets which fail to span the target. -/
noncomputable def subsetSum (n k : ℕ) : ℝ := by
  classical
  let B := ball n k
  exact ∑ D ∈ B.powerset.filter (fun (D : Finset (Vec n)) => target n ∉ Submodule.span (ZMod 2) (D : Set (Vec n))),
    (((B.card - 1).choose D.card : ℕ) : ℝ)⁻¹

theorem main :
    (∀ n k : ℕ, 0 < n → 0 < k → mean n k = ENNReal.ofReal (subsetSum n k)) ∧
    (∀ k : ℕ → ℕ, (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) →
      (fun n => (mean n (k n)).toReal) =Θ[atTop] (fun n : ℕ => (n : ℝ))) ∧
    (∃ k : ℕ → ℕ,
      (∀ n : ℕ, 0 < n → 1 ≤ k n ∧ k n ≤ n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ n → mean n (k n) ≤ mean n j) ∧
      (fun n => (k n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.log n) ∧
      (fun n => (mean n (k n)).toReal) =Θ[atTop] (fun n : ℕ => (n : ℝ))) := by
  sorry

end OMA.S_mo_243757
