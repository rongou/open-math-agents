import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-! # Graph pebbling number of the complete graph K_n
Source: https://mathoverflow.net/questions/325147
Credit: @yhay81

From the graph pebbling problem in MO 325147, we formalize the exact pebbling
number `π(K_n) = n` of the complete graph `K_n` (`n ≥ 1`):
1. For every pebble configuration `c : Fin n → ℕ` with `n ≤ ∑ i, c i` and every
   target vertex `v : Fin n`, either `1 ≤ c v` or there exists `u ≠ v` with
   `2 ≤ c u` (allowing a single pebbling move from `u` to `v` in `K_n`).
2. Conversely, for every `n ≥ 1` and `v : Fin n`, there exists a configuration
   `c : Fin n → ℕ` with `∑ i, c i = n - 1`, `c v = 0`, and `∀ u, c u < 2`
   (so `v` has no pebble and no pebbling move is possible).
-/
namespace OMA.S_mo_325147

theorem main :
    (∀ (n : ℕ) (c : Fin n → ℕ) (v : Fin n),
      n ≤ ∑ i : Fin n, c i →
      1 ≤ c v ∨ ∃ u : Fin n, u ≠ v ∧ 2 ≤ c u) ∧
    (∀ (n : ℕ) (v : Fin n),
      ∃ c : Fin n → ℕ,
        (∑ i : Fin n, c i) = n - 1 ∧ c v = 0 ∧ ∀ u : Fin n, c u < 2) := by
  sorry

end OMA.S_mo_325147
