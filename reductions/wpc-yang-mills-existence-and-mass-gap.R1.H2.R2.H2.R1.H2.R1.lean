import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Two-cluster split of the reconstruction pillar R2.H2.H2

The reconstruction pillar `R2.H2.H2` asks, given a hierarchy `T` with the
Wilson convergence, to build `T.Reconstructed` (a fifteen-field structure).
This reduction isolates its algebraic foundation as a genuine sub-goal:

* `H1` the algebraic core: establish the eight algebraic fields of
  `T.Reconstructed` — `wightman`, `faithful`, `injective`, `acts`, `covers`,
  `represents`, `normalized`, `fullSupport` — for a `T` with the Wilson
  convergence;
* `H2` the full reconstruction: on a `T` with the algebraic core, complete it
  to the whole `T.Reconstructed` (the Wightman smoothness and the analytic
  continuation fields).

The reassembly `main : H1 -> H2 -> R2.H2.H2` is provable by the kernel: it
hands `H1`'s algebraic core into `H2` and returns `T.Reconstructed`.  The two
sub-pillars are left open, matching the genuinely open content of the Clay
problem.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1

/-- The algebraic core of `T.Reconstructed`: its eight algebraic fields
    (`wightman`, `faithful`, `injective`, `acts`, `covers`, `represents`,
    `normalized`, `fullSupport`) on a `T` with the Wilson convergence. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v))) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        (T.theory.Axioms ∧ T.theory.fields.Faithful ∧
          (∀ d : ℕ, Injective (T.toLabel d)) ∧
          (∃ (a : T.Tag) (f : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction),
            T.theory.fields.field (T.toLabel a.1 a.2) f ≠ 0) ∧
          Surjective (fun a : T.Tag => T.toLabel a.1 a.2) ∧
          Surjective T.project ∧
          IsProbabilityMeasure T.phaseMeasure ∧
          T.phaseMeasure.IsOpenPosMeasure)

/-- On a `T` with the algebraic core, complete it to the full Wightman
    reconstruction `T.Reconstructed`. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        (T.theory.Axioms ∧ T.theory.fields.Faithful ∧
          (∀ d : ℕ, Injective (T.toLabel d)) ∧
          (∃ (a : T.Tag) (f : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction),
            T.theory.fields.field (T.toLabel a.1 a.2) f ≠ 0) ∧
          Surjective (fun a : T.Tag => T.toLabel a.1 a.2) ∧
          Surjective T.project ∧
          IsProbabilityMeasure T.phaseMeasure ∧
          T.phaseMeasure.IsOpenPosMeasure)) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed

/-- The algebraic core and its completion reassemble the reconstruction pillar
    `R2.H2.H2`.  Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 →
  OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 g hn hg hreg
  have a1 := h1 g hn hg hreg
  have a2 := h2 g hn hg a1
  rcases a2 with ⟨C, hC, order, ho, T, hconv, hrec⟩
  exact ⟨C, hC, order, ho, T, hconv, hrec⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1
