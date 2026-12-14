import Mathlib

/-!
# 'Contraction-like' inequality: how to deal with the boundary term?

Source: https://mathoverflow.net/questions/393297
Credit: @marcusbuffett

The asserted contraction fails already for the scalar equation with transport
speed 1, zero lower-order and forcing coefficients, time horizon 4, interval
length 1, and boundary multiplier 2. Smooth solutions suffice to witness
failure, including for arbitrarily small bounds on the forcing coefficient.
-/

namespace OMA.S_mo_393297

open MeasureTheory Set

noncomputable def spaceL2 (v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (v t x)^2)

noncomputable def timeLInfSpaceL2 (v : ℝ → ℝ → ℝ) : ℝ :=
  (eLpNormEssSup (spaceL2 v) (volume.restrict (Ioo (0 : ℝ) 4))).toReal

noncomputable def boundaryL2 (v : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..4, (v t 1)^2)

theorem main :
    ∃ (y v : ℝ → ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => y p.1 p.2) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => v p.1 p.2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, ∀ x ∈ Ioo (0 : ℝ) 1,
        deriv (fun s => y s x) t + deriv (y t) x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, y t 0 = 2 * v t 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, y 0 x = 0) ∧
      ∀ M > 0, (1 / 2 : ℝ) * (timeLInfSpaceL2 v + M * boundaryL2 v) <
        timeLInfSpaceL2 y + M * boundaryL2 y := by
  sorry

end OMA.S_mo_393297
