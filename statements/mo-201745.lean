import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Transitive closure of balanced bounded mass transport

Source: https://mathoverflow.net/questions/201745

Work with sigma-finite Borel measures on real Euclidean space in every dimension. A
balanced step has countably many paired finite packets of equal mass and first moment
in balls of uniformly bounded radius. We use the maximum norm on the coordinates.
Its balls and Euclidean balls give the same uniform boundedness condition in each
fixed finite dimension. Zero packets pad finite or empty decompositions.

Total variation distance is allowed to be infinite. For sigma-finite positive measures
it is the sum of the masses of the two positive measure differences. Equivalently it is
the infimum of the total mass of two positive corrections that make the measures equal.

The characterization uses countable arrays of finite point masses for every internal
layer of a finite transport network. The boundary packets may be arbitrary finite
Borel measures. Each network vertex conserves mass and first moment within a ball of
uniformly bounded radius. The infimum of the total boundary error is zero.
-/

namespace OMA.S_mo_201745

open MeasureTheory Set
open scoped ENNReal

abbrev Space (n : ℕ) := Fin n → ℝ

abbrev Distribution (n : ℕ) := {μ : Measure (Space n) // SigmaFinite μ}

noncomputable def moment {n : ℕ} (μ : Measure (Space n)) : Space n :=
  ∫ x, x ∂μ

def packet {n : ℕ} (r : ℝ) (c : Space n) (μ ν : Measure (Space n)) : Prop :=
  μ univ < ∞ ∧ μ univ = ν univ ∧ moment μ = moment ν ∧
    μ (Metric.closedBall c r)ᶜ = 0 ∧ ν (Metric.closedBall c r)ᶜ = 0

def balanced {n : ℕ} (μ ν : Distribution n) : Prop :=
  ∃ (r : ℝ) (_ : 0 < r) (c : ℕ → Space n) (a b : ℕ → Measure (Space n)),
    Measure.sum a = μ.val ∧ Measure.sum b = ν.val ∧
      ∀ i, packet r (c i) (a i) (b i)

noncomputable def tv {n : ℕ} (μ ν : Measure (Space n)) : ℝ≥0∞ :=
  (μ - ν) univ + (ν - μ) univ

def closedTransport {n : ℕ} (μ ν : Distribution n) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b : Distribution n,
    Relation.ReflTransGen balanced a b ∧ tv μ.val a.val + tv ν.val b.val < ε

noncomputable def pointMeasure {n : ℕ} (w : ℕ → ℝ≥0∞) (x : ℕ → Space n) :
    Measure (Space n) :=
  Measure.sum (fun j => w j • Measure.dirac (x j))

/-- The vertices in each layer are indexed by natural numbers. The two incident
packet arrays in a layer each sum to that layer's incoming or outgoing measure. -/
def network {n : ℕ} (μ ν : Distribution n) : Prop :=
  ∃ (d : ℕ) (r : ℝ) (_ : 0 < r)
    (c : ℕ → ℕ → Space n) (a b : ℕ → ℕ → Measure (Space n)),
    Measure.sum (a 0) = μ.val ∧ Measure.sum (b d) = ν.val ∧
      (∀ t ≤ d, ∀ i, packet r (c t i) (a t i) (b t i)) ∧
      (∀ t, t < d →
        Measure.sum (b t) = Measure.sum (a (t + 1)) ∧
        SigmaFinite (Measure.sum (b t)) ∧
        (∀ i, ∃ w : ℕ → ℝ≥0∞, ∃ x : ℕ → Space n, b t i = pointMeasure w x) ∧
        (∀ i, ∃ w : ℕ → ℝ≥0∞, ∃ x : ℕ → Space n, a (t + 1) i = pointMeasure w x))

theorem main : ∀ (n : ℕ) (μ ν : Distribution n),
    closedTransport μ ν ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b : Distribution n,
        network a b ∧ tv μ.val a.val + tv ν.val b.val < ε := by
  sorry

end OMA.S_mo_201745
