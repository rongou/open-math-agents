import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Domain-size upper bound on the constant in Korn's inequality

Source: https://mathoverflow.net/questions/140552
Credit: @yhay81

For an open connected domain `Ω ⊂ ℝ^N` (`N ≥ 2`), Korn's inequality asserts the
existence of a constant `c > 0` such that
`ℰ(v) + ‖v‖_{L²(Ω)}² ≥ c ‖v‖_{H¹(Ω)}²`,
where `ℰ(v) = ∫_Ω ∑_{i,j} ((∂_j v_i + ∂_i v_j) / 2)² dx` is the symmetric-gradient
energy and `‖v‖_{H¹(Ω)}² = ‖v‖_{L²(Ω)}² + ∫_Ω ∑_{i,j} (∂_j v_i)² dx`.

The question asks how `c` depends on the characteristics of the domain `Ω`, and the
answer highlights testing on the kernel of `ℰ` (infinitesimal rigid motions).
Evaluating on an infinitesimal rotation in the cube `Ω = (-R, R)^N` (`R > 0`, `N ≥ 2`)
forces any valid Korn constant `c` to satisfy `c ≤ R² / (R² + 3)` (which tends to `0`
as `R → 0`).
-/

namespace OMA.S_mo_140552

open MeasureTheory

/-- Any Korn inequality constant `c` on the open cube `(-R, R)^N` (`N ≥ 2`, `R > 0`)
satisfies `c ≤ R² / (R² + 3)`, obtained by testing on an infinitesimal rotation in
the kernel of the symmetric gradient energy `ℰ`. -/
theorem main :
    ∀ (N : ℕ) (R c : ℝ),
      2 ≤ N → 0 < R →
      let Ω : Set (Fin N → ℝ) := Set.univ.pi (fun _ => Set.Ioo (-R) R)
      (∀ (v : (Fin N → ℝ) → (Fin N → ℝ)),
        Differentiable ℝ v →
        let dv : (Fin N → ℝ) → Fin N → Fin N → ℝ :=
          fun x i j => deriv (fun t => v (Function.update x j t) i) (x j)
        c * ((∫ x in Ω, ∑ i : Fin N, (v x i) ^ 2) +
              (∫ x in Ω, ∑ i : Fin N, ∑ j : Fin N, (dv x i j) ^ 2)) ≤
          (∫ x in Ω, ∑ i : Fin N, ∑ j : Fin N, ((dv x i j + dv x j i) / 2) ^ 2) +
          (∫ x in Ω, ∑ i : Fin N, (v x i) ^ 2)) →
      c ≤ R ^ 2 / (R ^ 2 + 3) := by
  sorry

end OMA.S_mo_140552
