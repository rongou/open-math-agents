import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# When is the running rough-path distance a semimartingale?

Source: https://mathoverflow.net/questions/320673 (AB_IM, CC BY-SA).
Formalization: @Midvoy.

The half-Hölder metric compares paths, so at time t we restrict both lifts to
[0,t]. We use the inhomogeneous step-two metric, the sum of the supremum of
the first-level difference divided by √(u-s) and that of the second-level
difference divided by u-s. The stopped distance is extended constantly outside
[0,T]. E can be Euclidean space of any dimension and F its tensor square.

The increment criterion applies to any pair of levels, hence also to rough
lifts satisfying Chen's identity. Finiteness of the two suprema is explicit:
regularity below the endpoint need not imply that the half-Hölder distance is
finite. We use the usual adapted càdlàg semimartingale convention.
-/

namespace OMA.S_mo_320673

open Set Filter MeasureTheory
open scoped Topology ENNReal

def values (q : ℝ → ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {v | v = 0 ∨ ∃ s u : ℝ, 0 ≤ s ∧ s < u ∧ u ≤ t ∧ q s u = v}

def window (t : ℝ) : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ t}

noncomputable def extendedPeak (q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ z : window t, ENNReal.ofReal (q z.1.1 z.1.2)

noncomputable def peak (q : ℝ → ℝ → ℝ) (T t : ℝ) : ℝ :=
  sSup (values q (min t T))

noncomputable def first {E : Type} [NormedAddCommGroup E] (x y : ℝ → E) (s u : ℝ) : ℝ :=
  ‖(x u - x s) - (y u - y s)‖ / Real.sqrt (u - s)

noncomputable def second {F : Type} [NormedAddCommGroup F]
    (a b : ℝ → ℝ → F) (s u : ℝ) : ℝ :=
  ‖a s u - b s u‖ / (u - s)

noncomputable def running (T : ℝ) (q r : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  peak q T t + peak r T t

/-- Measurability at the end of each interval and pathwise continuity away
from the diagonal, as for the quotients of adapted continuous rough lifts. -/
def regularIncrements {Ω : Type} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m)
    (T : ℝ) (q : Ω → ℝ → ℝ → ℝ) : Prop :=
  (∀ z ∈ window T, Measurable[ℱ z.2] (fun ω => q ω z.1 z.2)) ∧
    ∀ ω, ContinuousOn (fun z : ℝ × ℝ => q ω z.1 z.2) (window T)

/-- Every new interval ending just after t stays within ε of the previous record. -/
def incrementCondition (T : ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ ∀ s u : ℝ,
    0 ≤ s → s < u → t < u → u ≤ min (t + h) T → q s u ≤ peak q T t + ε

def Cadlag (f : ℝ → ℝ) : Prop :=
  ∀ t, ContinuousWithinAt f (Ici t) t ∧ ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)

/-- Localizing stopping times increase to infinity almost surely. -/
def LocalMart {Ω : Type} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m)
    (μ : Measure Ω) (M : ℝ → Ω → ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ,
    (∀ n, IsStoppingTime ℱ (τ n)) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧ ∀ t : ℝ, ∃ n, (t : WithTop ℝ) ≤ τ n ω) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) ℱ μ

/-- The standard decomposition into a càdlàg local martingale and an adapted
process of locally finite variation, with equality up to indistinguishability. -/
def Semimart {Ω : Type} {m : MeasurableSpace Ω} (ℱ : Filtration ℝ m)
    (μ : Measure Ω) (Z : ℝ → Ω → ℝ) : Prop :=
  Adapted ℱ Z ∧ (∀ᵐ ω ∂μ, Cadlag (fun t => Z t ω)) ∧
    ∃ M A : ℝ → Ω → ℝ, LocalMart ℱ μ M ∧ Adapted ℱ A ∧
      (∀ᵐ ω ∂μ, Cadlag (fun t => M t ω) ∧ Cadlag (fun t => A t ω) ∧
        (∀ a b : ℝ, BoundedVariationOn (fun t => A t ω) (Icc a b)) ∧
        ∀ t, Z t ω = M t ω + A t ω)

noncomputable def cusp (t : ℝ) : ℝ := Real.sqrt (t - 1)

/-- The canonical scalar second level of a continuous bounded-variation path. -/
noncomputable def scalarArea (y : ℝ → ℝ) (s u : ℝ) : ℝ := (y u - y s) ^ 2 / 2

noncomputable def exampleDistance : ℝ → ℝ :=
  running 2 (first cusp (fun _ => 0)) (second (scalarArea cusp) (fun _ _ => 0))

theorem main :
    (∀ (q r : ℝ → ℝ → ℝ) (T : ℝ), extendedPeak q T + extendedPeak r T ≠ ⊤ ↔
      BddAbove (values q T) ∧ BddAbove (values r T)) ∧
    (∀ (Ω : Type) [m : MeasurableSpace Ω] (ℱ : Filtration ℝ m) (T : ℝ)
      (q r : Ω → ℝ → ℝ → ℝ), regularIncrements ℱ T q → regularIncrements ℱ T r →
      Adapted ℱ (fun t ω => running T (q ω) (r ω) t)) ∧
    (∀ (E F Ω : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
      [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℝ m) (T : ℝ), 0 < T →
      ∀ (x : Ω → ℝ → E) (a : Ω → ℝ → ℝ → F) (y : ℝ → E) (b : ℝ → ℝ → F),
        let q := fun ω => first (x ω) y
        let r := fun ω => second (a ω) b
        let D := fun t ω => running T (q ω) (r ω) t
        (∀ᵐ ω ∂μ, BddAbove (values (q ω) T) ∧ BddAbove (values (r ω) T)) →
        (Semimart ℱ μ D ↔ Adapted ℱ D ∧
          ∀ᵐ ω ∂μ, ∀ t, incrementCondition T (q ω) t ∧ incrementCondition T (r ω) t)) ∧
    (Semimart (Filtration.const ℝ (inferInstance : MeasurableSpace Unit) le_rfl)
      (Measure.dirac ()) (fun t _ => cusp t) ∧
      ∀ s u v : ℝ, scalarArea cusp s v = scalarArea cusp s u + scalarArea cusp u v +
        (cusp u - cusp s) * (cusp v - cusp u)) ∧
    (∀ t, exampleDistance t = if t ≤ 1 then 0 else 3 / 2) ∧
    (∀ Z : ℝ → Unit → ℝ,
      (∀ t, Z t =ᵐ[Measure.dirac ()] fun _ => exampleDistance t) →
      ¬ Semimart (Filtration.const ℝ (inferInstance : MeasurableSpace Unit) le_rfl)
        (Measure.dirac ()) Z) := by
  sorry

end OMA.S_mo_320673
