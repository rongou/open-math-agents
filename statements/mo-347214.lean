import Mathlib

namespace OMA.S_mo_347214

/-- The complex algebraic $n$-torus $(\mathbb{C}^\times)^n$ is homotopy equivalent to the
compact $n$-torus $(S^1)^n$ (so their classifying spaces have the same homotopy type). -/
theorem main :
    ∀ n : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (Fin n → {z : ℂ // z ≠ 0}) (Fin n → Circle)) := by
  sorry

end OMA.S_mo_347214
