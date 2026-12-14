import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fin.VecNotation

namespace OMA.S_mo_107984

/--
MathOverflow 107984: Low Dimensional Spin Manifolds.

The question asks for 2- and 3-dimensional flat spin manifolds in Euclidean and
Lorentzian signatures whose space of parallel spinors has dimension 1, and asks
whether the Lorentzian `ℤ/2ℤ`-quotient examples are correct.

Since parallel spinors on a flat spin manifold correspond to spinors fixed by the
spin holonomy group `H`:
1. (Euclidean signature, `Spin(2) ⊂ Spin(3) ≅ SU(2)` acting on `ℂ²`): Every
   `g ∈ SU(2)` fixing a nonzero spinor `v ∈ ℂ²` must equal the identity `1`.
   Consequently, for any holonomy set `H ⊆ SU(2)`, the fixed spinor subspace
   `V^H = {v : Fin 2 → ℂ | ∀ g ∈ H, g *ᵥ v = v}` has complex dimension `0` or `2`,
   so dimension `1` is impossible in Euclidean signature.
2. (Lorentzian signature, `ℤ/2ℤ` holonomy on `ℝ²`): The involution
   `J = diag(1, -1)` satisfies `J * J = 1` and its fixed spinor subspace
   `{v : Fin 2 → ℝ | J *ᵥ v = v}` has real dimension `1`, confirming the
   Lorentzian examples.

Credit: @yhay81
-/
theorem main :
    (∀ (g : Matrix (Fin 2) (Fin 2) ℂ),
      g.conjTranspose * g = 1 → g.det = 1 →
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ g.mulVec v = v) → g = 1) ∧
    (∀ (H : Set (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ g ∈ H, g.conjTranspose * g = 1 ∧ g.det = 1) →
      let V : Submodule ℂ (Fin 2 → ℂ) :=
        { carrier := {v | ∀ g ∈ H, g.mulVec v = v}
          add_mem' := fun {u w} hu hw g hg => (by rw [Matrix.mulVec_add, hu g hg, hw g hg])
          zero_mem' := fun g _ => Matrix.mulVec_zero g
          smul_mem' := fun c {v} hv g hg => (by rw [Matrix.mulVec_smul, hv g hg]) }
      Module.finrank ℂ V = 0 ∨ Module.finrank ℂ V = 2) ∧
    (let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1];
      J * J = 1 ∧
      (let W : Submodule ℝ (Fin 2 → ℝ) :=
        { carrier := {v | J.mulVec v = v}
          add_mem' := fun {u w} hu hw => (by simpa [Matrix.mulVec_add] using congr_arg₂ (· + ·) hu hw)
          zero_mem' := Matrix.mulVec_zero J
          smul_mem' := fun c {v} hv => (by simpa [Matrix.mulVec_smul] using congr_arg (c • ·) hv) };
       Module.finrank ℝ W = 1)) := by
  sorry

end OMA.S_mo_107984
