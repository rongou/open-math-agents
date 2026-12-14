import Mathlib

/-!
# A new 'adversarial' Wasserstein distance?

Source: https://mathoverflow.net/questions/353437
Credit: @bufoproover

Let μ₁, μ₂ and μ₃ be Borel probability measures on [0,1]ᵏ¹, [0,1]ᵏ²
and [0,1]ᵏ, respectively, with k₁ + k₂ = k. Write Γ(μ, η) for the
measures on the product whose coordinate pushforwards are μ and η.
What is known about the supremum over π in Γ(μ₁, μ₂) of the infimum over
ν in Γ(π, μ₃) of the integral of the squared Euclidean distance between
the two points? The first point is formed by concatenating the two
coordinate blocks in order. Coordinates start at zero, and a
zero-dimensional cube consists of the empty tuple.

If the measures are discretized by n points, say, is there a numerical
scheme for the resulting problem, as there is in the classical case
with the Hungarian algorithm? The point indices are 0 through n − 1,
where n is positive. Each list carries nonnegative weights summing to
one. Repeated points and zero weights are allowed. The source suggests
a zero-one array; the arrays here record transported masses, so their
entries need not be zero or one.

For arbitrary measures, the theorem gives the value as a limit of finite
problems. At step m = 0, 1, …, each coordinate u is rounded down to
⌊(m + 1)u⌋ / (m + 1), including the endpoint 1, and each grid point
receives the probability mass of the cell that rounds to it.

The finite scheme enumerates the vertices of the outer transportation
polytope, solves one transportation linear program at each vertex, and
takes the largest of the resulting minima. The rows of each inner
program are pairs of indices from the first two lists, and the columns
are indices from the third list. A scheme counts as a solution if it
returns the exact finite value; no running-time bound is imposed.
-/

namespace OMA.S_mo_353437

open MeasureTheory Filter
open scoped BigOperators Topology

abbrev Cube (d : ℕ) := Fin d → unitInterval

def couplings {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Y) : Set (Measure (X × Y)) :=
  {ρ | ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = η}

noncomputable def sqCost {k₁ k₂ k : ℕ} (h : k₁ + k₂ = k)
    (x : Cube k₁ × Cube k₂) (y : Cube k) : ℝ :=
  (∑ i : Fin k₁, ((x.1 i : ℝ) - (y (Fin.cast h (i.castAdd k₂)) : ℝ)) ^ 2) +
    (∑ j : Fin k₂, ((x.2 j : ℝ) - (y (Fin.cast h (j.natAdd k₁)) : ℝ)) ^ 2)

noncomputable def adversarialCost {k₁ k₂ k : ℕ} (h : k₁ + k₂ = k)
    (μ₁ : Measure (Cube k₁)) (μ₂ : Measure (Cube k₂))
    (μ₃ : Measure (Cube k)) : ℝ :=
  sSup ((fun π : Measure (Cube k₁ × Cube k₂) =>
    sInf ((fun ν : Measure ((Cube k₁ × Cube k₂) × Cube k) =>
      ∫ z, sqCost h z.1 z.2 ∂ν) '' couplings π μ₃)) '' couplings μ₁ μ₂)

noncomputable def atomicMeasure {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin n → X) (w : stdSimplex ℝ (Fin n)) : Measure X :=
  ∑ i : Fin n, ENNReal.ofReal (w.val i) • Measure.dirac (x i)

def transportPolytope {I J : Type*} [Fintype I] [Fintype J]
    (r : I → ℝ) (s : J → ℝ) : Set (Matrix I J ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧
    (∀ i, (∑ j, P i j) = r i) ∧ (∀ j, (∑ i, P i j) = s j)}

noncomputable def innerCosts {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    (c : I → J → L → ℝ) (P : Matrix I J ℝ) (t : L → ℝ) : Set ℝ :=
  (fun Q : Matrix (I × J) L ℝ =>
    ∑ ij : I × J, ∑ l : L, Q ij l * c ij.1 ij.2 l) ''
    transportPolytope (fun ij : I × J => P ij.1 ij.2) t

noncomputable def vertexValues {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    (r : I → ℝ) (s : J → ℝ) (t : L → ℝ) (c : I → J → L → ℝ) : Set ℝ :=
  (fun P => sInf (innerCosts c P t)) '' Set.extremePoints ℝ (transportPolytope r s)

abbrev Grid (m d : ℕ) := Fin d → Fin (m + 2)

noncomputable def gridPoint (m : ℕ) {d : ℕ} (a : Grid m d) : Cube d :=
  fun j => ⟨((a j).val : ℝ) / ((m + 1 : ℕ) : ℝ), by
    change 0 ≤ ((a j).val : ℝ) / ((m + 1 : ℕ) : ℝ) ∧
      ((a j).val : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1
    constructor
    · positivity
    · have hd : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hj : (a j).val < m + 2 := (a j).isLt
      have hj' : (a j).val ≤ m + 1 := by omega
      apply (div_le_iff₀ hd).2
      rw [one_mul]
      exact_mod_cast hj'⟩

noncomputable def gridWeights (m : ℕ) {d : ℕ} (μ : Measure (Cube d)) :
    Grid m d → ℝ :=
  fun a => (μ {x | ∀ j : Fin d,
    Nat.floor (((m + 1 : ℕ) : ℝ) * (x j : ℝ)) = (a j).val}).toReal

theorem main :
    ∀ (k₁ k₂ k : ℕ) (h : k₁ + k₂ = k),
      (∀ (μ₁ : ProbabilityMeasure (Cube k₁)) (μ₂ : ProbabilityMeasure (Cube k₂))
          (μ₃ : ProbabilityMeasure (Cube k)),
        Tendsto
          (fun m : ℕ => sSup (vertexValues
            (gridWeights m (μ₁ : Measure (Cube k₁)))
            (gridWeights m (μ₂ : Measure (Cube k₂)))
            (gridWeights m (μ₃ : Measure (Cube k)))
            (fun a b l => sqCost h (gridPoint m a, gridPoint m b) (gridPoint m l))))
          atTop
          (𝓝 (adversarialCost h (μ₁ : Measure (Cube k₁)) (μ₂ : Measure (Cube k₂))
            (μ₃ : Measure (Cube k))))) ∧
      (∀ (n : ℕ), 0 < n →
        ∀ (x₁ : Fin n → Cube k₁) (x₂ : Fin n → Cube k₂) (x₃ : Fin n → Cube k)
          (w₁ w₂ w₃ : stdSimplex ℝ (Fin n)),
        let V := Set.extremePoints ℝ (transportPolytope w₁.val w₂.val)
        let c : Fin n → Fin n → Fin n → ℝ :=
          fun i j l => sqCost h (x₁ i, x₂ j) (x₃ l)
        V.Finite ∧
          (∀ P ∈ V, IsLeast (innerCosts c P w₃.val) (sInf (innerCosts c P w₃.val))) ∧
          IsGreatest (vertexValues w₁.val w₂.val w₃.val c)
            (adversarialCost h (atomicMeasure x₁ w₁) (atomicMeasure x₂ w₂)
              (atomicMeasure x₃ w₃))) := by
  sorry

end OMA.S_mo_353437
