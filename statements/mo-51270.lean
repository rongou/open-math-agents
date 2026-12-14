import Mathlib

/-!
# The finite and cofinite subsets of ω are not a combinatorial Hilbert space

Source: https://mathoverflow.net/questions/51270 ("Combinatorial Hilbert spaces"). The
question assigns to each closed subspace `V ⊆ ℓ²(ω)` the family `S_V` of the supports of
the vectors of `V`. A comment on the question asks: "Is the collection of finite and cofinite
subsets of ω a combinatorial Hilbert space?", i.e. is there a closed subspace `V` with `S_V`
equal to the family of finite and cofinite subsets of `ω`? A later comment answers no.

Conventions: `ω` is `ℕ`; `ℓ²(ω)` is Mathlib's `lp (fun _ : ℕ => ℝ) 2` with real scalars; a
closed subspace is a `Submodule ℝ` whose carrier is closed; the support of `v` is
`Function.support v = {n | v n ≠ 0}`. The statement below is the possibility raised in the
comment (there is such a `V`); it is false, and the proof is a disproof.

Credit: @yhay81

Not covered: the question's main, open-ended request for a combinatorial characterization of
all families `S_V`, and the necessary conditions 1)-3) listed in the question.
-/

namespace OMA.S_mo_51270

theorem main : ∃ V : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2), IsClosed (V : Set (lp (fun _ : ℕ => ℝ) 2)) ∧
    {A : Set ℕ | ∃ v ∈ V, Function.support (v : ℕ → ℝ) = A} =
      {A : Set ℕ | A.Finite ∨ Aᶜ.Finite} := by
  sorry

end OMA.S_mo_51270
