import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Two-field split of the field-content pillar R2.H3

The field-content pillar `R2.H3` asks, given a hierarchy `T` with the full
`T.Properties order`, to add the two local gauge-invariant field objects:
the local curvature-polynomial field content `HasCurvatureFieldContent T` and
the local stress tensor that generates translations by its Ward identity,
`HasTranslationStressTensor T`.

This reduction separates the two additions:

* `H1` add the curvature field content to a `T` with `T.Properties order`;
* `H2` add the translation stress tensor on top.

The reassembly `main : H1 -> H2 -> R2.H3` is provable by the kernel: it
composes the two additions to reach `T.Properties order ∧
HasCurvatureFieldContent T ∧ HasTranslationStressTensor T`.  The two
sub-pillars are left open, matching the genuinely open content of the Clay
problem.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1

/-- The curvature-field-content addition: on a `T` with `T.Properties order`,
    establish the local curvature-polynomial field content. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T

/-- The translation-stress-tensor addition: on a `T` with `T.Properties order`
    and the curvature field content, establish the local stress tensor that
    generates translations. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T

/-- The two field additions reassemble the field-content pillar `R2.H3`.
    Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H3 :=
  fun h1 h2 g hn hg hpre => h2 g hn hg (h1 g hn hg hpre)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1
