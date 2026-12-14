import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory Set Metric
open scoped ENNReal

namespace OMA.S_mo_429674

/-! Source: https://mathoverflow.net/questions/429674/induced-distribution-from-random-unitary -/

/-- The row and column labels in a product basis of dimensions d₁ + 1 and d₂ + 1. -/
abbrev Index (d₁ d₂ : ℕ) := Fin (d₁ + 1) × Fin (d₂ + 1)

abbrev Unitary (ι : Type) [Fintype ι] [DecidableEq ι] :=
  ↥(Matrix.unitaryGroup ι ℂ)

noncomputable instance unitaryMeasurableSpace (ι : Type) [Fintype ι] [DecidableEq ι] :
    MeasurableSpace (Unitary ι) :=
  .comap (fun U : Unitary ι => fun i j => U i j) inferInstance

/-- Product Lebesgue measure on the complex coordinates, transported to Euclidean space. -/
noncomputable def coordinateVolume (ι : Type) [Fintype ι] :
    Measure (EuclideanSpace ℂ ι) :=
  volume.map (MeasurableEquiv.toLp 2 (ι → ℂ))

/-- The angular measure of Euclidean Lebesgue measure, normalized to mass one. -/
noncomputable def sphereProbability (ι : Type) [Fintype ι] :
    Measure (sphere (0 : EuclideanSpace ℂ ι) 1) :=
  let σ := (coordinateVolume ι).toSphere
  (σ univ)⁻¹ • σ

noncomputable instance matrixMeasurableSpace (m n : Type) :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

def reshape {m n : Type} [Fintype (m × n)]
    (x : EuclideanSpace ℂ (m × n)) : Matrix m n ℂ :=
  fun i j => x (i, j)

def firstColumn (d₁ d₂ : ℕ) (U : Unitary (Index d₁ d₂)) :
    Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ :=
  fun i j => U (i, j) (0, 0)

def mixedMonomial {m n : Type} [Fintype (m × n)] (a b : m × n → ℕ)
    (V : Matrix m n ℂ) : ℂ :=
  ∏ i, V i.1 i.2 ^ a i * (star (V i.1 i.2)) ^ b i

/-- The reshaped first column of a Haar unitary is uniform on the Frobenius unit
sphere. Its mixed moments vanish unless the conjugated and unconjugated powers
match at each entry, in which case the factorial formula gives the expectation. -/
theorem main :
    ∀ (d₁ d₂ : ℕ) (μ : Measure (Unitary (Index d₁ d₂)))
      [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
    (μ.map (firstColumn d₁ d₂) =
      (sphereProbability (Index d₁ d₂)).map
        (fun x => reshape x.1)) ∧
    ∀ (a b : Index d₁ d₂ → ℕ),
      (∫ U, mixedMonomial a b (firstColumn d₁ d₂ U) ∂μ) =
        if a = b then
          ((∏ i, (a i).factorial : ℕ) : ℂ) *
            (Nat.factorial ((d₁ + 1) * (d₂ + 1) - 1) : ℂ) /
            (Nat.factorial ((d₁ + 1) * (d₂ + 1) - 1 + ∑ i, a i) : ℂ)
        else 0 := by sorry

end OMA.S_mo_429674
