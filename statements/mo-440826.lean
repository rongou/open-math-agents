import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Maximizing rectangular lattice points subject to a weighted L₁ diameter bound

Source: https://mathoverflow.net/questions/440826
Credit: @davidNbreslauer

The integer vector x represents the lattice point with coordinates aᵢ xᵢ.
The aᵢ are arbitrary positive real side lengths. The diameter constraint is
pairwise. After separately translating the minimum of each coordinate to zero,
every admissible configuration is in the finite box below. For each sign vector
one can try the signed height of any box point as a lower strip boundary.
Intersecting those strips gives a candidate set, and the largest candidate
cardinality gives an exact finite construction even for unequal spacings.

For a positive diameter the leading term is the volume of an L₁ ball of
radius d/2 divided by the volume of a lattice cell. The two finite-diameter
bounds specify the error uniformly in d for fixed spacings.
-/

namespace OMA.S_mo_440826

noncomputable section
open scoped BigOperators
open Filter Topology

abbrev Site (k : ℕ) := Fin k → ℤ
abbrev Signs (k : ℕ) := Fin k → Bool

def weightedDist {k : ℕ} (a : Fin k → ℝ) (x y : Site k) : ℝ :=
  ∑ i, a i * |(x i : ℝ) - (y i : ℝ)|

def Admissible {k : ℕ} (a : Fin k → ℝ) (d : ℝ) (S : Finset (Site k)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, weightedDist a x y ≤ d

def height {k : ℕ} (a : Fin k → ℝ) (s : Signs k) (x : Site k) : ℝ :=
  ∑ i, if s i then a i * (x i : ℝ) else -(a i * (x i : ℝ))

def box {k : ℕ} (a : Fin k → ℝ) (d : ℝ) : Finset (Site k) :=
  Fintype.piFinset fun i => Finset.Icc 0 ⌊d/a i⌋

def strips {k : ℕ} (a : Fin k → ℝ) (d : ℝ) (w : Signs k → Site k) : Finset (Site k) := by
  classical
  exact (box a d).filter fun x => ∀ s, height a s (w s) ≤ height a s x ∧
    height a s x ≤ height a s (w s) + d

def candidates {k : ℕ} (a : Fin k → ℝ) (d : ℝ) : Finset (Signs k → Site k) :=
  Fintype.piFinset fun _ => box a d

def largest {k : ℕ} (a : Fin k → ℝ) (d : ℝ) : ℕ :=
  (candidates a d).sup fun w => (strips a d w).card

theorem main : ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i) →
    (∀ d : ℝ, 0 ≤ d →
      (∃ w ∈ candidates a d, Admissible a d (strips a d w) ∧
        (strips a d w).card = largest a d) ∧
      (∀ S : Finset (Site k), Admissible a d S → S.card ≤ largest a d) ∧
      d^k / ((k.factorial : ℝ) * ∏ i, a i) ≤ (largest a d : ℝ) ∧
      (largest a d : ℝ) ≤ (d + ∑ i, a i)^k / ((k.factorial : ℝ) * ∏ i, a i)) ∧
    Tendsto (fun d : ℝ => (largest a d : ℝ) / d^k) atTop
      (𝓝 (1 / ((k.factorial : ℝ) * ∏ i, a i))) := by
  sorry

end
end OMA.S_mo_440826
