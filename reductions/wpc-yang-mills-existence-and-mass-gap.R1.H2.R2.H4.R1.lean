import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Two-band split of the mass-gap pillar R2.H4

The mass-gap pillar `R2.H4` asks, given a hierarchy `T` with the full
`T.Properties order`, the curvature field content and the translation stress
tensor, to exhibit the discrete spectral gap of `T.theory.energyMomentum`:
a positive energy-momentum projection that vanishes below the band
`1/(k+1)` and is non-zero at the finite energy `(m:ℝ)+1`.  In the
reduction `R2.H4` both facts are stated together as
`∃ k m : ℕ, ⟨vanishes below 1/(k+1)⟩ ∧ ⟨non-zero below (m:ℝ)+1⟩`.

This reduction separates the two spectral assertions:

* `H1` the vacuum band: exhibit `k` with the projection vanishing on
  `{p | 0 < time p < 1 / ((k:ℝ)+1)}`;
* `H2` the first excitation: on that, exhibit `m` with the projection
  non-zero on `{p | 0 < time p < (m:ℝ)+1}`.

The reassembly `main : H1 -> H2 -> R2.H4` is provable by the kernel: it
combines the two band witnesses into the joint `∃ k m` of `R2.H4`.  The two
sub-pillars are left open, matching the genuinely open content of the Clay
problem.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1

/-- The vacuum band of the mass gap: on a `T` with `T.Properties`, the
    curvature field content and the translation stress tensor, exhibit a
    `k` such that the energy-momentum projection vanishes below `1/(k+1)`. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∃ k : ℕ,
          T.theory.energyMomentum.projection
            {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0

/-- The first excitation of the mass gap: on a `T` with the vacuum band,
    exhibit an `m` with the energy-momentum projection non-zero below
    `(m:ℝ)+1`. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∃ k : ℕ,
          T.theory.energyMomentum.projection
            {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∃ k : ℕ,
          T.theory.energyMomentum.projection
            {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        ∃ m : ℕ,
          T.theory.energyMomentum.projection
            {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

/-- The vacuum band and the first excitation reassemble the mass-gap pillar
    `R2.H4`.  Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H4 := by
  intro h1 h2 g hn hg hpre
  have a1 := h1 g hn hg hpre
  have a2 := h2 g hn hg a1
  rcases a2 with ⟨C, hC, order, ho, T, hP, hCurv, hStress, hK⟩
  rcases hK with ⟨k, hkP, hm⟩
  rcases hm with ⟨m, hmQ⟩
  exact ⟨C, hC, order, ho, T, hP, hCurv, hStress, ⟨k, m, hkP, hmQ⟩⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1
