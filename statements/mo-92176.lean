import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Best known constant for parallel sorting: information-theoretic lower bound

Source: https://mathoverflow.net/questions/92176
Credit: @yhay81

The question considers parallel comparison-based sorting of `n = 2m` objects in `R` rounds,
where each round performs `m` pairwise comparisons in parallel (with arbitrary adaptive
computation between rounds), and asks what is known about the constant `C` in `R ≈ C log₂ n`.

We formalize the exact information-theoretic lower bound showing `C ≥ 2`:
1. **Adaptive parallel comparison-tree leaf bound:** Modeling any `R`-round adaptive
   parallel sorting protocol on `2m` items (performing `m` comparisons per round) as a
   `2^m`-ary decision tree `ParallelTree m R`, any protocol that distinguishes all `(2m)!`
   permutations of `Fin (2 * m)` must satisfy `(2 * m).factorial ≤ 2 ^ (m * R)`.
2. **Factorial lower bound:** For every `n : ℕ`, `((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ)`.
3. **Round lower bound (`C ≥ 2`):** Consequently, for every `m ≥ 1` and every correct
   `R`-round parallel sorting protocol on `2m` elements,
   `2 * (Real.log (2 * m : ℝ) / Real.log 2) - 2 / Real.log 2 ≤ (R : ℝ)`
   (i.e. `R ≥ 2 log₂(2m) - 2 log₂(e)`).
-/

namespace OMA.S_mo_92176

/-- An `R`-round adaptive parallel comparison protocol on `2 * m` items performing `m`
pairwise comparisons per round and outputting a permutation of `Fin (2 * m)`. -/
inductive ParallelTree (m : ℕ) : ℕ → Type
  | leaf (out : Equiv.Perm (Fin (2 * m))) : ParallelTree m 0
  | node {R : ℕ} (pairs : Fin m → Fin (2 * m) × Fin (2 * m))
      (next : (Fin m → Bool) → ParallelTree m R) : ParallelTree m (R + 1)

/-- Evaluate an `R`-round parallel comparison protocol on a hidden permutation `σ`. -/
def evalTree {m : ℕ} : {R : ℕ} → ParallelTree m R → Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * m))
  | 0, .leaf out, _ => out
  | _ + 1, .node pairs next, σ =>
      evalTree (next (fun i => decide (σ (pairs i).1 < σ (pairs i).2))) σ

theorem main :
    (∀ (m R : ℕ) (T : ParallelTree m R),
      (∀ σ : Equiv.Perm (Fin (2 * m)), evalTree T σ = σ) →
      (2 * m).factorial ≤ 2 ^ (m * R)) ∧
    (∀ n : ℕ, ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ)) ∧
    (∀ (m R : ℕ) (T : ParallelTree m R),
      1 ≤ m →
      (∀ σ : Equiv.Perm (Fin (2 * m)), evalTree T σ = σ) →
      2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2 ≤ (R : ℝ)) := by
  sorry

end OMA.S_mo_92176
