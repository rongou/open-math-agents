import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bi-Lipschitz dilatation submultiplicativity and nonnegativity of Lipschitz distance

Source: https://mathoverflow.net/questions/347929 (question body: the Lipschitz distance
between two metric spaces `X` and `Y` is the infimum over bi-Lipschitz maps `f : X → Y`
of `log(max(dil(f), dil(f⁻¹)))`).

For metric spaces `X, Y, Z` with `X` nontrivial and bi-Lipschitz equivalences `f : X ≃ Y`
(with constants `Kf, Kfi`) and `g : Y ≃ Z` (with constants `Kg, Kgi`):
1. `1 ≤ (Kf : ℝ) * Kfi` and `0 ≤ Real.log (max (Kf : ℝ) Kfi)`;
2. `g ∘ f` is `(Kg * Kf)`-Lipschitz and `f.symm ∘ g.symm` is `(Kfi * Kgi)`-Lipschitz;
3. `Real.log (max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ)) ≤
    Real.log (max (Kf : ℝ) Kfi) + Real.log (max (Kg : ℝ) Kgi)`.

Credit: @yhay81

Not stated here: Gromov's compactness theorem or convergence in Lipschitz distance on
the moduli space of compact curvature `-1` Riemann surfaces.
-/

namespace OMA.S_mo_347929

theorem main :
    ∀ (X Y Z : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nontrivial X]
      (f : X ≃ Y) (g : Y ≃ Z) (Kf Kfi Kg Kgi : NNReal),
      LipschitzWith Kf f →
      LipschitzWith Kfi f.symm →
      LipschitzWith Kg g →
      LipschitzWith Kgi g.symm →
      1 ≤ (Kf : ℝ) * (Kfi : ℝ) ∧
      0 ≤ Real.log (max (Kf : ℝ) (Kfi : ℝ)) ∧
      LipschitzWith (Kg * Kf) (g ∘ f) ∧
      LipschitzWith (Kfi * Kgi) (f.symm ∘ g.symm) ∧
      Real.log (max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ)) ≤
        Real.log (max (Kf : ℝ) (Kfi : ℝ)) + Real.log (max (Kg : ℝ) (Kgi : ℝ)) := by
  sorry

end OMA.S_mo_347929
