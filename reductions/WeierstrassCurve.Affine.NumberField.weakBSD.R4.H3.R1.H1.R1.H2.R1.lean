import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H1.R1.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Splits analytic-rank upper bound m <= rank + 1 by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 1 → HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    Module.finrank ℚ K = 2 → HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    3 ≤ Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → m ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E L hd1 hL
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E L hd2 hL
  exact h3 K E L (by omega) hL

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H1_R1_H2_R1
