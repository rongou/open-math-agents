-- Credit: @bigdegenenergy
import FormalConjectures.Wikipedia.MovingSofa
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Reduction of the Ambidextrous Moving Sofa Problem via Convex vs. Non-Convex Decomposition

We decompose `MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area` into three independent,
substantive hypotheses:

* `H1` (classical convex special case): Every convex ambidextrous sofa has area at most
  `(3 * Real.sqrt 2 - 1) / 2` (`≈ 1.62132`), strictly below Romik's constant (`≈ 1.64496`).
* `H2` (non-convex upper bound): Every non-convex ambidextrous sofa has area at most
  `RomiksSofa.area`.
* `H3` (lower bound): `ENNReal.ofReal RomiksSofa.area ≤ ambidextrousSofaConstant`.

To combine `H1`, `H2`, and `H3`, we establish `RomiksSofa.X = 1 + 4 * RomiksSofa.Y ^ 2` from the
defining cubics, enclose `RomiksSofa.Y ∈ (149 / 500, 3 / 10)`, bound `Real.arctan RomiksSofa.Y`
from below via Lagrange's Mean Value Theorem, and deduce `(3 * Real.sqrt 2 - 1) / 2 < RomiksSofa.area`.
-/

open MovingSofa MeasureTheory Set Topology
open scoped EuclideanGeometry unitInterval ENNReal

namespace OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R2

def H1 : Prop :=
  ∀ s : Set ℝ², Convex ℝ s → IsAmbidextrousSofa s →
    volume s ≤ ENNReal.ofReal ((3 * Real.sqrt 2 - 1) / 2)

def H2 : Prop :=
  ∀ s : Set ℝ², ¬ Convex ℝ s → IsAmbidextrousSofa s →
    volume s ≤ ENNReal.ofReal RomiksSofa.area

def H3 : Prop :=
  ENNReal.ofReal RomiksSofa.area ≤ ambidextrousSofaConstant

lemma romiksSofa_X_eq : RomiksSofa.X = 1 + 4 * RomiksSofa.Y ^ 2 := by
  have hY : RomiksSofa.Y * (4 * RomiksSofa.Y ^ 2 + 3) = 1 :=
    RomiksSofa.existsUnique_Y.exists.choose_spec
  have hX : (1 + 4 * RomiksSofa.Y ^ 2) ^ 2 * ((1 + 4 * RomiksSofa.Y ^ 2) + 3) = 8 := by
    linear_combination 4 * (RomiksSofa.Y * (4 * RomiksSofa.Y ^ 2 + 3) + 1) * hY
  exact RomiksSofa.existsUnique_X.unique RomiksSofa.existsUnique_X.exists.choose_spec hX

lemma romiksSofa_Y_bounds : (149 : ℝ) / 500 < RomiksSofa.Y ∧ RomiksSofa.Y < 3 / 10 := by
  have hY : RomiksSofa.Y * (4 * RomiksSofa.Y ^ 2 + 3) = 1 :=
    RomiksSofa.existsUnique_Y.exists.choose_spec
  constructor
  · by_contra hle
    have hle' : RomiksSofa.Y ≤ 149 / 500 := le_of_not_gt hle
    have hdiff : 0 ≤ ((149 : ℝ) / 500 - RomiksSofa.Y) *
        ((2 * RomiksSofa.Y + 149 / 500) ^ 2 + 3 * ((149 : ℝ) / 500) ^ 2 + 3) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · by_contra hge
    have hge' : (3 : ℝ) / 10 ≤ RomiksSofa.Y := le_of_not_gt hge
    have hdiff : 0 ≤ (RomiksSofa.Y - (3 : ℝ) / 10) *
        ((2 * RomiksSofa.Y + 3 / 10) ^ 2 + 3 * ((3 : ℝ) / 10) ^ 2 + 3) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

lemma arctan_romiksSofa_Y_gt : (149 : ℝ) / 545 < Real.arctan RomiksSofa.Y := by
  have hYb := romiksSofa_Y_bounds
  have hYpos : (0 : ℝ) < RomiksSofa.Y := by linarith [hYb.1]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
    (fun x : ℝ => 1 / (1 + x ^ 2)) hYpos
    (fun x _ => (Real.hasDerivAt_arctan x).continuousAt.continuousWithinAt)
    (fun x _ => Real.hasDerivAt_arctan x)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
  have hc1 : 0 < 1 + c ^ 2 := by positivity
  have hatan : Real.arctan RomiksSofa.Y = RomiksSofa.Y / (1 + c ^ 2) := by
    have hmul : 1 / (1 + c ^ 2) * RomiksSofa.Y =
        Real.arctan RomiksSofa.Y / RomiksSofa.Y * RomiksSofa.Y :=
      congrArg (· * RomiksSofa.Y) hslope
    rw [div_mul_cancel₀ _ (ne_of_gt hYpos), one_div_mul_eq_div] at hmul
    exact hmul.symm
  have hc_lt : c < 3 / 10 := hc.2.trans hYb.2
  have hc_sq : 1 + c ^ 2 < 109 / 100 := by
    nlinarith [hc.1, hc_lt]
  rw [hatan]
  rw [lt_div_iff₀ hc1]
  nlinarith [hYb.1, hc_sq]

lemma convex_bound_lt_romiksSofa_area :
    (3 * Real.sqrt 2 - 1) / 2 < RomiksSofa.area := by
  have hrt2 : Real.sqrt 2 ≤ 99 / 70 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hYb := romiksSofa_Y_bounds
  have hY_sq : ((149 : ℝ) / 500) ^ 2 < RomiksSofa.Y ^ 2 := by
    nlinarith [hYb.1]
  have harea : RomiksSofa.area = 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y := by
    unfold RomiksSofa.area
    rw [romiksSofa_X_eq]
  have hatan := arctan_romiksSofa_Y_gt
  linarith

theorem main : H1 → H2 → H3 → type_of% @MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area := by
  intro h1 h2 h3
  refine le_antisymm ?_ h3
  refine iSup₂_le fun s hs => ?_
  by_cases hconv : Convex ℝ s
  · exact (h1 s hconv hs).trans (ENNReal.ofReal_le_ofReal convex_bound_lt_romiksSofa_area.le)
  · exact h2 s hconv hs

end OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R2
