import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Positivity

/-!
# Expected largest piece of the unit square after n random lines

For every cut choose two different sides uniformly and independently uniform positions
on them. The six unordered side pairs are equiprobable. Four select a corner triangle
and two select a trapezoid. A binary signature describes a cell up to a boundary
of area zero. Endpoints at corners form a null event. All areas use planar Lebesgue
measure. This gives the expected area for each n as the limit of explicit finite
midpoint sums, with a uniform error bound. Each summand is the largest area among
rational polygons cut from the square and is exactly computable by half-plane clipping.

Source: https://mathoverflow.net/questions/283979
-/

namespace OMA.S_mo_283979
open Set MeasureTheory
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Ends (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
def box : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def triangleCap (u v : ℝ) : Set Plane :=
  {z | z ∈ box ∧ 0 < u ∧ 0 < v ∧ v*z.1+u*z.2 ≤ u*v}
def stripCap (u v : ℝ) : Set Plane :=
  {z | z ∈ box ∧ z.2 ≤ (1-z.1)*u+z.1*v}

def reflectX (z : Plane) : Plane := (1-z.1,z.2)
def reflectY (z : Plane) : Plane := (z.1,1-z.2)
def reflectXY (z : Plane) : Plane := (1-z.1,1-z.2)

/-- The four adjacent pairs and two opposite pairs of sides of the square. -/
def cap (s : Fin 6) (u v : ℝ) : Set Plane := match s with
  | 0 => triangleCap u v
  | 1 => reflectX '' triangleCap u v
  | 2 => reflectY '' triangleCap u v
  | 3 => reflectXY '' triangleCap u v
  | 4 => stripCap u v
  | 5 => Prod.swap '' stripCap u v

def cell {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) (b : Fin n → Bool) : Set Plane :=
  {z | z ∈ box ∧ ∀ i, (z ∈ cap (s i) (e.1 i) (e.2 i) ↔ b i = true)}

def largest {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun b => volume.real (cell s e b))

def cubeLaw (n : ℕ) : Measure (Ends n) :=
  (Measure.pi fun _ : Fin n => volume.restrict (Icc (0:ℝ) 1)).prod
    (Measure.pi fun _ : Fin n => volume.restrict (Icc (0:ℝ) 1))

def midpoint {m : ℕ} (j : Fin m) : ℝ := ((j.val:ℝ)+1/2)/m

def midpointAverage (n m : ℕ) (F : Ends n → ℝ) : ℝ := by
  classical
  exact (∑ j : (Fin n → Fin m) × (Fin n → Fin m),
    F (fun i => midpoint (j.1 i),fun i => midpoint (j.2 i))) / ((m:ℝ)^(2*n))

def expectedLargest (n : ℕ) : ℝ :=
  (∑ s : Fin n → Fin 6, ∫ e, largest s e ∂cubeLaw n) / (6:ℝ)^n

def gridLargest (n m : ℕ) : ℝ :=
  (∑ s : Fin n → Fin 6, midpointAverage n m (largest s)) / (6:ℝ)^n

open Filter
open scoped Topology

theorem main : ∀ n : ℕ, Tendsto (gridLargest n) atTop (𝓝 (expectedLargest n)) ∧
    ∀ m : ℕ, 0 < m → |gridLargest n m - expectedLargest n| ≤ (n:ℝ)/(2*m) := by
  sorry

end
end OMA.S_mo_283979
