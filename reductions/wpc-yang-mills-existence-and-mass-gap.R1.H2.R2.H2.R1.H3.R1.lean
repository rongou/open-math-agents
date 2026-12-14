import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Two-field split of the OPE pillar R2.H2.H3

The OPE pillar `R2.H2.H3` asks, given a hierarchy `T` that already has the
Wilson convergence and the Wightman reconstruction, to add the operator-
product expansion `T.OperatorProductExpansion`.  That structure has two
fields:

* `coefficients` the short-distance bound on the OPE coefficients;
* `remainder` the truncation-remainder bound.

This reduction isolates the two open fields:

* `H1` add the OPE-coefficient bound to a `T` with the Wilson convergence and
  the reconstruction;
* `H2` add the OPE-remainder bound on top.

The reassembly `main : H1 -> H2 -> R2.H2.H3` is provable by the kernel: it
bundles the two field bounds into `T.OperatorProductExpansion` and reassembles
`T.Reconstructed -> T.OperatorProductExpansion`.  The two sub-pillars are left
open, matching the genuinely open content of the Clay problem.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1

/-- The OPE-coefficient bound (`T.OperatorProductExpansion.coefficients`) on a
    `T` with the Wilson convergence and the reconstruction. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧
        (∀ {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ),
          0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∀ x o, Hierarchy.Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε))

/-- The OPE-remainder bound (`T.OperatorProductExpansion.remainder`) on top of
    the coefficient bound. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧
        (∀ {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ),
          0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∀ x o, Hierarchy.Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε))) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧
        (∀ {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ),
          0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∀ x o, Hierarchy.Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)) ∧
        (∀ {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
             (M η c ε : ℝ),
          0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0,
          ∀ x o y, Hierarchy.Within r M η x o → Hierarchy.Clear o y c → ∀ s,
          ‖T.grouped s a x b y -
            ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
              T.grouped s (fun _ : Unit => ⟨j.val, T.actor j.val i⟩) (fun _ => o) b y‖
            ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε))

/-- The two open OPE fields reassemble `T.OperatorProductExpansion`, hence the
    OPE pillar `R2.H2.H3`.  Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 g hn hg hpre
  have a1 := h1 g hn hg hpre
  have a2 := h2 g hn hg a1
  rcases a2 with ⟨C, hC, order, ho, T, hconv, hrec, hc, hrem⟩
  have hop : T.OperatorProductExpansion := ⟨hc, hrem⟩
  exact ⟨C, hC, order, ho, T, hconv, hrec, hop⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1
