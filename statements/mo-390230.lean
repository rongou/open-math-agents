import Mathlib

/-!
# Equality in the Riesz rearrangement inequality for signed kernels

Source: https://mathoverflow.net/questions/390230

We use the classical nonnegative Riesz inequality and its strict equality
criterion, as stated in the question. The functions being rearranged are
nonzero nonnegative measurable functions. Both interactions are assumed
absolutely integrable, which is also the setting for the logarithmic kernel. The radial profile is tested on
positive radii, since its value at the origin does not affect the integrals.
-/

noncomputable section

namespace OMA.S_mo_390230

open MeasureTheory Set

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A nonnegative, radially nonincreasing, equimeasurable representative. -/
def Rearrangement {n : ℕ} (f fstar : Point n → ℝ) : Prop :=
  Measurable f ∧ Measurable fstar ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ fstar x) ∧
    (∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → fstar y ≤ fstar x) ∧
    ∀ t : ℝ, 0 < t → volume {x | t < f x} = volume {x | t < fstar x}

def interaction {n : ℕ} (f h : Point n → ℝ) (k : ℝ → ℝ)
    (z : Point n × Point n) : ℝ :=
  f z.1 * h z.2 * k ‖z.1 - z.2‖

def energy {n : ℕ} (f h : Point n → ℝ) (k : ℝ → ℝ) : ℝ :=
  ∫ z, interaction f h k z

def CommonTranslate {n : ℕ} (f h fstar hstar : Point n → ℝ) : Prop :=
  ∃ a : Point n, (f =ᵐ[volume] fun x => fstar (x - a)) ∧
    (h =ᵐ[volume] fun y => hstar (y - a))

/-- The classical nonnegative comparisons for this pair of rearrangements. -/
def NonnegativeRiesz {n : ℕ} (f h fstar hstar : Point n → ℝ) : Prop :=
  ∀ k : ℝ → ℝ, Measurable k → (∀ r, 0 ≤ k r) → AntitoneOn k (Ioi 0) →
    Integrable (interaction f h k) → Integrable (interaction fstar hstar k) →
    energy f h k ≤ energy fstar hstar k ∧
      (StrictAntiOn k (Ioi 0) → energy f h k = energy fstar hstar k →
        CommonTranslate f h fstar hstar)

theorem main :
    ∀ {n : ℕ}, 0 < n →
    ∀ {f h fstar hstar : Point n → ℝ} {g : ℝ → ℝ},
      Rearrangement f fstar → Rearrangement h hstar →
      ¬ (f =ᵐ[volume] 0) → ¬ (h =ᵐ[volume] 0) →
      NonnegativeRiesz f h fstar hstar →
      Measurable g → StrictAntiOn g (Ioi 0) →
      Integrable (interaction f h g) → Integrable (interaction fstar hstar g) →
      energy f h g ≤ energy fstar hstar g ∧
        (energy f h g = energy fstar hstar g ↔ CommonTranslate f h fstar hstar) := by
  sorry

end OMA.S_mo_390230
