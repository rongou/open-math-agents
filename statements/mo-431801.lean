import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Data.Real.Basic

/-!
# Is there a character formula over Cartan triples?

Source: https://mathoverflow.net/questions/431801 (question body).
Credit: @yhay81

In the setup of the question, the author identifies `ℝ³` with the space of purely imaginary
quaternions `Im(ℍ) = {q ∈ ℍ | q.re = 0}`. We state the canonical identification between
`Fin 3 → ℝ` and purely imaginary quaternions in `Quaternion ℝ`:
1. The commutator `p * q - q * p` of any two quaternions is purely imaginary (`re = 0`).
2. The map `imQuat : (Fin 3 → ℝ) → Quaternion ℝ`, `v ↦ ⟨0, v 0, v 1, v 2⟩`, is an
   `ℝ`-linear injection whose range is `{q : Quaternion ℝ | q.re = 0}` with inverse
   `q ↦ ![q.imI, q.imJ, q.imK]`.
3. Under `imQuat`, the quaternion commutator corresponds to twice the cross product:
   `imQuat u * imQuat v - imQuat v * imQuat u = imQuat (2 • crossProduct u v)`.

Not stated here: the open question asking for a Weyl-type character formula over Cartan
triples.
-/

namespace OMA.S_mo_431801

/-- Embed `v : Fin 3 → ℝ` as the purely imaginary quaternion `v 0 * i + v 1 * j + v 2 * k`. -/
def imQuat (v : Fin 3 → ℝ) : Quaternion ℝ :=
  ⟨0, v 0, v 1, v 2⟩

/-- Extract the imaginary part `(q.imI, q.imJ, q.imK)` of a quaternion as a vector in `ℝ³`. -/
def vecOfQuat (q : Quaternion ℝ) : Fin 3 → ℝ :=
  ![q.imI, q.imJ, q.imK]

/-- Purely imaginary quaternions are closed under the commutator bracket and are identified
with `(ℝ³, 2 • crossProduct)` via `imQuat` and `vecOfQuat`. -/
theorem main :
    (∀ p q : Quaternion ℝ, (p * q - q * p).re = 0) ∧
    (∀ v : Fin 3 → ℝ, (imQuat v).re = 0 ∧ vecOfQuat (imQuat v) = v) ∧
    (∀ q : Quaternion ℝ, q.re = 0 → imQuat (vecOfQuat q) = q) ∧
    (∀ (c : ℝ) (u v : Fin 3 → ℝ),
      imQuat (u + v) = imQuat u + imQuat v ∧ imQuat (c • u) = c • imQuat u) ∧
    (∀ u v : Fin 3 → ℝ,
      imQuat u * imQuat v - imQuat v * imQuat u = imQuat (2 • crossProduct u v)) := by
  sorry

end OMA.S_mo_431801
