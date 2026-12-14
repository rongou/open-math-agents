import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# Unsatisfiability criterion for a cycle of linear equations over `𝔽₂`

Source: https://mathoverflow.net/questions/62890, question body
("My observation is that some subformula is unsatisfiable if, the subformula forms a cycle
(when formulated as a graph) and a odd number of $b_{ij}$ equals 0.").

We formalize a cycle of `k ≥ 3` equations `x_i + x_{(i+1) mod k} = b_i` over `ZMod 2` and
state the question's observation: whenever an odd number of the right-hand sides `b_i` equal `0`,
the cycle of equations has no solution `x : Fin k → ZMod 2`.

Credit: @yhay81

Not stated here: the question's main algorithmic problem on deterministic polytime testing of
random systems `F_{n,p}` of linear equations over `𝔽₂`.
-/

namespace OMA.S_mo_62890

/-- The observation stated in the question: a cycle of `k ≥ 3` equations `x_i + x_{i+1} = b_i`
over `ZMod 2` with an odd number of `b_i = 0` is unsatisfiable. -/
theorem main :
    ∀ (k : ℕ) (hk : 3 ≤ k) (b : Fin k → ZMod 2),
      Odd (Finset.univ.filter (fun i : Fin k => b i = 0)).card →
      ¬ ∃ (x : Fin k → ZMod 2),
        ∀ i : Fin k, x i + x ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = b i := by
  sorry

end OMA.S_mo_62890
