import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic

/-!
# Triviality of SU(1) and bijection between S³ and SU(2)

Source: https://mathoverflow.net/questions/295199 (fifth and eleventh comments on the question).

In discussing the unitary dual of `ℂ² ⋊ SU(2)`, the comments note two basic structural facts:
(1) `SU(1) = {1}` is trivial (a subsingleton), and
(2) the unit 3-sphere `S³ = {(z₁, z₂) ∈ ℂ² | ‖z₁‖² + ‖z₂‖² = 1}` is in bijection with `SU(2)`.
Here `SU n` is the set of `n × n` complex unitary matrices (`Matrix.unitaryGroup (Fin n) ℂ`)
of determinant `1`, and `S3` is `{z : ℂ × ℂ | Complex.normSq z.1 + Complex.normSq z.2 = 1}`.

Credit: @yhay81

Not stated: the explicit description of the unitary dual of `ℂ² ⋊ SU(2)` via Mackey induction.
-/

namespace OMA.S_mo_295199

/-- The special unitary group `SU(n)` as a subset of `n × n` complex matrices. -/
def SU (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ A.det = 1}

/-- The unit 3-sphere `S³ ⊂ ℂ²`. -/
def S3 : Set (ℂ × ℂ) :=
  {z | Complex.normSq z.1 + Complex.normSq z.2 = 1}

/-- `SU(1)` is a subsingleton (contains only the identity matrix) and `S³` is in bijection
with `SU(2)`. -/
theorem main :
    Subsingleton (SU 1) ∧ Nonempty (S3 ≃ SU 2) := by
  sorry

end OMA.S_mo_295199
