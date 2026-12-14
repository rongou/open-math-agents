import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Marginalization of Wishart distribution

Source: https://mathoverflow.net/questions/398216

Write the positive matrix dimension as $p=q+1$, with the leading row and column
indexed by `Unit` and the remaining rows and columns by `Fin q`. The entries $a$
and $b$ of the leading row are fixed, as is the positive definite observation $W$.
Integrate equation (1) over the independent upper-triangular entries of the symmetric
block $C$, with their product Lebesgue measure, on the domain where $V$ is positive
definite. The degrees of freedom are in the Wishart range $n>p-1$. The expression
in the post has the first power of $\det V$ in its denominator. The marginal is
an extended nonnegative integral, with the zero-dimensional integral given by
evaluation at the single empty block. The identity Stieltjes measure on the real
line is Lebesgue measure. Each ordinary gamma factor uses its Euler integral on
the positive real axis.
-/

namespace OMA.S_mo_398216

open MeasureTheory
open scoped ENNReal

/-- The independent entries of a symmetric matrix of size `q`. -/
abbrev BlockEntries (q : ℕ) := { ij : Fin q × Fin q // ij.1 ≤ ij.2 }

/-- Fill the lower triangle by symmetry. -/
def symmetricBlock {q : ℕ} (c : BlockEntries q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩

/-- Assemble the scale matrix from its fixed leading row and its variable block. -/
def scaleMatrix {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (c : BlockEntries q → ℝ) :
    Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => b j)
    (Matrix.of fun i _ => b i) (symmetricBlock c)

/-- Product Lebesgue measure on the independent entries. -/
noncomputable def blockLebesgue (q : ℕ) : Measure (BlockEntries q → ℝ) :=
  Measure.pi fun _ : BlockEntries q => StieltjesFunction.id.measure

/-- The nonnegative Euler integrand for the ordinary gamma function. -/
noncomputable def gammaIntegrand (z x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x ^ (z - 1) * Real.exp (-x))

/-- The Euler integral for the ordinary gamma function at a positive argument. -/
noncomputable def eulerGamma (z : ℝ) : ℝ :=
  (∫⁻ x in Set.Ioi (0 : ℝ), gammaIntegrand z x ∂StieltjesFunction.id.measure).toReal

/-- The multivariate gamma factor in dimension `p`. -/
noncomputable def multiGamma (p : ℕ) (z : ℝ) : ℝ :=
  Real.pi ^ ((p : ℝ) * ((p : ℝ) - 1) / 4) *
    ∏ i : Fin p, eulerGamma (z - (i.val : ℝ) / 2)

/-- The factor of equation (1) independent of the scale matrix. -/
noncomputable def densityFactor {q : ℕ} (n : ℝ) (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) :
    ℝ :=
  W.det ^ ((n - (q + 1 : ℕ) - 1) / 2) /
    ((2 : ℝ) ^ (n * (q + 1 : ℕ) / 2) * multiGamma (q + 1) (n / 2))

/-- Equation (1) for the given observation and scale matrix. -/
noncomputable def density {q : ℕ} (n : ℝ) (W V : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) :
    ℝ :=
  densityFactor n W * Real.exp (-Matrix.trace (V⁻¹ * W) / 2) / V.det

open Classical in
/-- The marginal of equation (1) over all independent coordinates of the lower block. -/
theorem main : ∀ (q : ℕ) (n a : ℝ) (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ),
    (q : ℝ) < n → 0 < a → W.PosDef →
    (∫⁻ c : BlockEntries q → ℝ,
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (density n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue q) =
      if q = 0 then ENNReal.ofReal (density n W (scaleMatrix a b 0)) else ∞ := by sorry

end OMA.S_mo_398216
