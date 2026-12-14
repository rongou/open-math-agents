import Mathlib

namespace OMA.S_mo_206821

/-- For every `n : ℕ`, there exists a `ℂ`-linear subspace of nilpotent traceless `n × n`
matrices of dimension `n.choose 2` (the strictly upper triangular matrices), and every
`ℂ`-linear subspace `V` of nilpotent `n × n` matrices is totally isotropic for the trace form
(`(A * B).trace = 0` for all `A, B ∈ V`) and satisfies `2 * Module.finrank ℂ V ≤ n ^ 2`. -/
theorem main :
    ∀ n : ℕ,
      (∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
        (∀ M ∈ V, IsNilpotent M ∧ M.trace = 0) ∧
        Module.finrank ℂ V = n.choose 2) ∧
      (∀ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
        (∀ M ∈ V, IsNilpotent M) →
        (∀ A ∈ V, ∀ B ∈ V, (A * B).trace = 0) ∧
        2 * Module.finrank ℂ V ≤ n ^ 2) := by
  sorry

end OMA.S_mo_206821
