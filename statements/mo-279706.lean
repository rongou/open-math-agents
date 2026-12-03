import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-!
# Matching on a circle with excess random supply

Source: https://mathoverflow.net/questions/279706/matching-on-a-circle-first-and-second-moments-of-the-distance

The red sites are equally spaced on the unit circle and the blue sites are
independent uniform points. Distance is shortest-arc length. For every red
site, its first and second distance moments under an optimal total-distance
matching or serial nearest-available matching are bounded above and below.
The serial order can be any permutation. The bounds are especially precise
when the number of blue sites grows much faster than the number of red
sites times the logarithm of the number of blue sites.
-/

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

noncomputable section

namespace CircleMatching

abbrev Circle := AddCircle (1 : ℝ)

local instance circlePeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

local instance circleProbability : IsProbabilityMeasure (volume : Measure Circle) :=
  ⟨by simp⟩

def samples (b : ℕ) : Measure (Fin b → Circle) :=
  Measure.pi fun _ => (volume : Measure Circle)

instance (b : ℕ) : IsProbabilityMeasure (samples b) :=
  by unfold samples; infer_instance

def IsOptimal {r b : ℕ} (red : Fin r → Circle) (ω : Fin b → Circle) (f : Fin r → Fin b) : Prop :=
  Function.Injective f ∧ ∀ g : Fin r → Fin b, Function.Injective g →
    (∑ i, dist (ω (f i)) (red i)) ≤ ∑ i, dist (ω (g i)) (red i)

def IsSerialGreedy {r b : ℕ} (red : Fin r → Circle) (ω : Fin b → Circle)
    (f : Fin r → Fin b) : Prop :=
  Function.Injective f ∧ ∃ order : Equiv.Perm (Fin r),
    ∀ i j, (∀ k < i, f (order k) ≠ j) →
      dist (ω (f (order i))) (red (order i)) ≤ dist (ω j) (red (order i))

def equallySpaced (r : ℕ) (i : Fin r) : Circle :=
  (((i.val : ℝ) / (r : ℝ)) : Circle)

end CircleMatching

namespace OMA.S_mo_279706

open CircleMatching

theorem main : ∀ {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)),
    0 ≤ (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ∂samples b) - 1/(2*((b:ℝ)+1)) ∧
    (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ∂samples b) - 1/(2*((b:ℝ)+1)) ≤
      (r:ℝ)/2*(1-1/(r:ℝ))^b ∧
    0 ≤ (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^2 ∂samples b) -
        1/(2*((b:ℝ)+1)*((b:ℝ)+2)) ∧
    (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^2 ∂samples b) -
        1/(2*((b:ℝ)+1)*((b:ℝ)+2)) ≤ (r:ℝ)/4*(1-1/(r:ℝ))^b := by
  sorry

end OMA.S_mo_279706
