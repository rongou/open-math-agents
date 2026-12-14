import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace OMA.S_mo_434449

open scoped ENNReal

section Concrete2D

abbrev H2 := EuclideanSpace ℝ (Fin 2)

noncomputable def matToEnd2 (M : Matrix (Fin 2) (Fin 2) ℝ) : H2 →L[ℝ] H2 :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin' M).comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap))

noncomputable def opB2 : H2 →L[ℝ] H2 :=
  matToEnd2 !![2, 1; 1, 2]

noncomputable def opB2Inv : H2 →L[ℝ] H2 :=
  matToEnd2 !![2 / 3, -1 / 3; -1 / 3, 2 / 3]

noncomputable def opP2 : H2 →L[ℝ] H2 :=
  matToEnd2 !![1, 0; 0, 0]

noncomputable def opPBP2Inv : H2 →L[ℝ] H2 :=
  matToEnd2 !![1 / 2, 0; 0, 0]

noncomputable def e0 : H2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

end Concrete2D

theorem main :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (A A_inv P PAP_inv : H →L[ℝ] H),
        IsSelfAdjoint A →
        (∀ x : H, x ≠ 0 → 0 < inner ℝ (A x) x) →
        IsSelfAdjoint P →
        P * P = P →
        A * A_inv = 1 →
        P * PAP_inv = PAP_inv →
        PAP_inv * P = PAP_inv →
        (P * A * P) * PAP_inv = P →
        (∀ u : H,
          inner ℝ (A (A_inv (P u) - PAP_inv (P u))) (A_inv (P u) - PAP_inv (P u)) =
            inner ℝ (A_inv (P u)) (P u) - inner ℝ (PAP_inv (P u)) (P u)) ∧
        (∀ u : H, inner ℝ (PAP_inv (P u)) (P u) ≤ inner ℝ (A_inv (P u)) (P u)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H,
          inner ℝ ((P - t • (P * A_inv * P)) u) u ≤ inner ℝ ((P - t • PAP_inv) u) u) ∧
        ((∀ u : H, inner ℝ (PAP_inv (P u)) (P u) = inner ℝ (A_inv (P u)) (P u)) ↔
          P * A = A * P)) ∧
    (∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (w : Ω → ℝ≥0∞) (c : Ω → ℝ) (_hc : ∀ ω, 0 ≤ c ω)
        (P : H →L[ℝ] H) (_hPsa : IsSelfAdjoint P) (_hPidem : P * P = P)
        (A A_inv PAP_inv : Ω → H →L[ℝ] H),
        (∀ ω, IsSelfAdjoint (A ω)) →
        (∀ ω, ∀ x : H, x ≠ 0 → 0 < inner ℝ (A ω x) x) →
        (∀ ω, A ω * A_inv ω = 1) →
        (∀ ω, P * PAP_inv ω = PAP_inv ω) →
        (∀ ω, PAP_inv ω * P = PAP_inv ω) →
        (∀ ω, (P * A ω * P) * PAP_inv ω = P) →
        let formB : H → ℝ≥0∞ := fun u =>
          ∫⁻ ω, w ω * ENNReal.ofReal (inner ℝ (P u) (P u) - c ω * inner ℝ (A_inv ω (P u)) (P u)) ∂μ
        let formPBP : H → ℝ≥0∞ := fun u =>
          ∫⁻ ω, w ω * ENNReal.ofReal (inner ℝ (P u) (P u) - c ω * inner ℝ (PAP_inv ω (P u)) (P u)) ∂μ
        (∀ u : H, formB u ≤ formPBP u) ∧
        {u : H | formPBP u < ⊤} ⊆ {u : H | formB u < ⊤}) ∧
    (IsSelfAdjoint opB2 ∧
      (∀ x : H2, x ≠ 0 → 0 < inner ℝ (opB2 x) x) ∧
      IsSelfAdjoint opP2 ∧
      opP2 * opP2 = opP2 ∧
      opB2 * opB2Inv = 1 ∧
      opP2 * opPBP2Inv = opPBP2Inv ∧
      opPBP2Inv * opP2 = opPBP2Inv ∧
      (opP2 * opB2 * opP2) * opPBP2Inv = opP2 ∧
      inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) = 1 / 2 ∧
      inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) = 2 / 3 ∧
      inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) < inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) ∧
      opP2 * opB2 ≠ opB2 * opP2) := by
  sorry

end OMA.S_mo_434449
