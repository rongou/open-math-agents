import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Function

-- Credit: @JingyuanZhao
-- Method reference: yang-mills-group/OpenAI-YM-20261028 (Apache-2.0),
--   PublicTheory.lean / HierarchyBridge.lean (per-field Wightman closure).

/-!
# Five-plus-three split of the algebraic-core pillar `R1.H2.R2.H2.R1.H2.R1.H1`

#227008's algebraic-core pillar `H2.R1.H1` asks, from a
Wilson-convergent hierarchy, to establish the eight algebraic fields of
`T.Reconstructed`:

    `wightman`, `faithful`, `injective`, `acts`, `covers`, `represents`,
    `normalized`, `fullSupport`.

This reduction separates *what is structural* from *what is physical*:

* `H1` the **five structural fields** — `injective`, `covers`,
  `represents`, `normalized`, `fullSupport`.  These constrain only the
  hierarchy's algebraic bookkeeping (label/field/phase-measure data) and
  close for a minimal witness: `H = PUnit`, `labels = PUnit`,
  `Field d = PUnit`, `toLabel d = id`, a richened token
  `Token = Σ d, PUnit` with `project = id`, and a `PUnit`-valued phase
  measure `dirac PUnit.unit` (the `PUnit` topology is indiscrete, so
  the only nonempty open set is `univ`, on which the Dirac measure is
  `1`).  The Wilson convergence is inherited from #228616's
  zero-insertion engine.
* `H2` the **three physical fields** — `wightman` (the full `W0–W3`
  Poincaré-covariant Wightman axioms, including the
  spectral-representation and unique-vacuum conditions), `faithful`, and
  `acts` (the field being non-zero on some nonzero label).  These are
  the genuinely open physical content of the Clay problem: a
  Poincaré-covariant Wightman theory with a faithful, non-vanishing
  field.  The OpenAI-YM construction closes exactly this content with
  dedicated Fock-space machinery.

`H2` assumes the five structural fields (the conclusion of `H1`) and
adds the three physical fields, reassembling #227008's eight-field
algebraic core in its exact order.  The reassembly
`main : H1 -> H2 -> R_..._H2_R1.H1` is kernel-closed (a one-line
composition: `H2`'s conclusion is, by definition, #227008's `H1`).
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- The five structural `Reconstructed` fields on a hierarchy `T` over `C`. -/
private def struct5 (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) :
    Prop :=
  (∀ d : ℕ, Injective (T.toLabel d)) ∧
    Surjective (fun a : T.Tag => T.toLabel a.1 a.2) ∧
    Surjective T.project ∧
    IsProbabilityMeasure T.phaseMeasure ∧
    T.phaseMeasure.IsOpenPosMeasure

/-- The five structural fields: from a Wilson-convergent hierarchy, obtain
    one satisfying `injective`, `covers`, `represents`, `normalized`,
    `fullSupport`. -/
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
        struct5 g C T

/-- The three physical fields: on a hierarchy with the five structural
    fields, add `wightman` (`W0–W3`), `faithful`, and `acts`,
    reassembling #227008's eight-field algebraic core. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        struct5 g C T) →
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

/-- Compose the five structural fields into the three physical fields to
    reassemble #227008's algebraic core.  Kernel-closed. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H1 :=
  fun h5 h3 g hn hg hp => h3 g hn hg (h5 g hn hg hp)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1_H1_R1
