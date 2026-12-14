import Mathlib.Data.ENNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Unbounded irreducible star bodies of finite type

Source: https://mathoverflow.net/questions/486532
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states Problem 1 from Mahler's Reducibility Theorems, in the
finite-type setting of his definition of irreducibility. A body
has finite type if it admits a full-rank lattice whose only possible
interior lattice point is the origin. Boundedness in this finite
Cartesian product is tested coordinatewise.
-/

namespace OMA.S_mo_486532

/-- A star body presented by its continuous absolute homogeneous gauge. -/
structure StarBody (n : ℕ) where
  gauge : (Fin n → ℝ) → ℝ
  continuous : Continuous gauge
  nonnegative : ∀ x, 0 ≤ gauge x
  homogeneous : ∀ (t : ℝ) x, gauge (t • x) = |t| * gauge x

/-- The closed unit sublevel set of the gauge. -/
def StarBody.points {n : ℕ} (K : StarBody n) : Set (Fin n → ℝ) :=
  {x | K.gauge x ≤ 1}

/-- A nonsingular basis matrix gives an admissible lattice if its nonzero
integer combinations avoid the interior of the body. -/
def Admissible {n : ℕ} (K : StarBody n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.det ≠ 0 ∧
    ∀ z : Fin n → ℤ, z ≠ 0 → A.mulVec (fun i => (z i : ℝ)) ∉ interior K.points

/-- The infimum of covolumes over admissible lattices. -/
noncomputable def criticalDeterminant {n : ℕ} (K : StarBody n) : ENNReal :=
  sInf {d | ∃ A, Admissible K A ∧ d = ENNReal.ofReal |A.det|}

/-- No proper star subbody has the same critical determinant. -/
def Irreducible {n : ℕ} (K : StarBody n) : Prop :=
  ∀ H : StarBody n, H.points ⊂ K.points → criticalDeterminant H ≠ criticalDeterminant K

theorem main :
    ∃ (n : ℕ) (K : StarBody n),
      0 < n ∧ (∃ A, Admissible K A) ∧ Irreducible K ∧
        ∀ R : ℝ, ∃ x ∈ K.points, ∃ i : Fin n, R < |x i| := by
  sorry

end OMA.S_mo_486532
