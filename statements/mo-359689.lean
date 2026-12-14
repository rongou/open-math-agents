import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Extending vector bundles on divisors (4-cycle of affine lines)

Source: https://mathoverflow.net/questions/359689

Consider a 4-cycle of affine lines `Y = L₀ ∪ L₁ ∪ L₂ ∪ L₃ ⊂ 𝔸²_k` (meeting pairwise at
4 vertices) and a line bundle on `Y` obtained by gluing the trivial line bundle `k[t]` on
each line `Lᵢ` via transition scalars `c₀, c₁, c₂, c₃ ∈ kˣ` at the 4 vertices. Since
every line bundle on `𝔸²_k` is trivial, extending this line bundle to `𝔸²_k` is equivalent
to finding polynomial units `u₀, u₁, u₂, u₃ ∈ (k[t])ˣ` matching the transition scalars at
all 4 vertices: `uᵢ(1) = cᵢ · u_{i+1}(0)`.
We prove:
1. Over any field `k`, such a global trivialization (extension to `𝔸²_k`) exists if and
   only if the loop monodromy satisfies `c₀ * c₁ * c₂ * c₃ = 1`.
2. Over `ℚ` (and any field with a unit `≠ 1`), there exist transition scalars for which
   no global trivialization / extension to `𝔸²` exists.

Credit: @yhay81
-/

namespace OMA.S_mo_359689

open Polynomial

/-- A line bundle glued on a 4-cycle of affine lines `L₀, L₁, L₂, L₃` with transition units
`c : Fin 4 → kˣ` is globally trivial (extends to `𝔸²_k`) if and only if its loop monodromy
`c 0 * c 1 * c 2 * c 3 = 1`; in particular, over `ℚ`, non-extendable line bundles exist. -/
theorem main :
    (∀ (k : Type) [Field k] (c : Fin 4 → kˣ),
      (∃ u : Fin 4 → (Polynomial k)ˣ,
        (u 0).1.eval 1 = (c 0 : k) * (u 1).1.eval 0 ∧
        (u 1).1.eval 1 = (c 1 : k) * (u 2).1.eval 0 ∧
        (u 2).1.eval 1 = (c 2 : k) * (u 3).1.eval 0 ∧
        (u 3).1.eval 1 = (c 3 : k) * (u 0).1.eval 0) ↔
      c 0 * c 1 * c 2 * c 3 = 1) ∧
    (∃ c : Fin 4 → ℚˣ,
      ¬ ∃ u : Fin 4 → (Polynomial ℚ)ˣ,
        (u 0).1.eval 1 = (c 0 : ℚ) * (u 1).1.eval 0 ∧
        (u 1).1.eval 1 = (c 1 : ℚ) * (u 2).1.eval 0 ∧
        (u 2).1.eval 1 = (c 2 : ℚ) * (u 3).1.eval 0 ∧
        (u 3).1.eval 1 = (c 3 : ℚ) * (u 0).1.eval 0) := by
  sorry

end OMA.S_mo_359689
