import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OMA.S_mo_347131

open MeasureTheory

/--
MO 347131 asks whether for the Poisson–Neumann problem `-Δ u = F` on a bounded Lipschitz
domain `Ω ⊂ ℝ³` with `∂_n u|_{∂Ω} = 0`, one can obtain a pure estimate
`‖u‖_{W^{2,p}(Ω)} ≤ C ‖F‖_{L^p(Ω)}` without a lower-order norm of `u` on the right-hand side.

As pointed out in the discussion, the answer is NO: adding any constant `k` to `u` preserves
both `-Δ u = F` and `∂_n u|_{∂Ω} = 0` (in particular `u ≡ 1` solves `-Δ u = 0`, `∂_n u = 0`
on `Ω = (0, 1)³` with `‖u‖_{L^p(Ω)} = 1 > 0` while `‖F‖_{L^p(Ω)} = 0`), so no finite
constant `C` can bound even `‖u‖_{L^p(Ω)} ≤ C ‖-Δ u‖_{L^p(Ω)}`.

This statement encodes the affirmative pure `L^p` estimate on the bounded Lipschitz domain
`Ω = (0, 1)³ ⊂ ℝ³`, which is disproved in `OMA.disproof`.

Credit: @yhay81
-/
theorem main :
    ∀ (p : ENNReal), p ≠ 0 → p ≠ ⊤ →
      let Ω : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)
      let lap : ((Fin 3 → ℝ) → ℝ) → (Fin 3 → ℝ) → ℝ :=
        fun u x => ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)
      ∃ (C : ENNReal), C ≠ ⊤ ∧
        ∀ (u : (Fin 3 → ℝ) → ℝ),
          (∀ x ∈ frontier Ω, fderiv ℝ u x = 0) →
          eLpNorm u p (volume.restrict Ω) ≤
            C * eLpNorm (fun x => -lap u x) p (volume.restrict Ω) := by
  sorry

end OMA.S_mo_347131
