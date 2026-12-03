import Mathlib

/-!
# Stability of fractional Allen–Cahn saddle solutions in dimensions 8, 10 and 12

Source: https://doi.org/10.4171/rmi/1185 (https://arxiv.org/html/1810.08483).

This states the affirmative answer in the three dimensions left open by
the paper. The equation uses the symmetric integral for the fractional
Laplacian, and stability is its nonlocal quadratic-form inequality.
-/

namespace OMA.S_arxiv_1810_08483

open MeasureTheory
open scoped BigOperators

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m)

def Bistable (f : ℝ → ℝ) : Prop :=
  let I := Set.Ioo (-1 : ℝ) 1
  ContinuousOn f (Set.Icc (-1) 1) ∧ ContDiffOn ℝ 2 f I ∧
    (∀ t, f (-t) = -f t) ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) t < 0) ∧
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ a b : ℝ, -1 < a → b < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          |deriv (deriv f) x - deriv (deriv f) y| ≤ C * |x - y| ^ α

noncomputable def normalization (m : ℕ) (s : ℝ) : ℝ :=
  (4 : ℝ) ^ s * s * Real.Gamma ((m : ℝ) + s) /
    (Real.pi ^ m * Real.Gamma (1 - s))

noncomputable def radiusLeft {m : ℕ} (x : Space m) : ℝ :=
  Real.sqrt (∑ i : Fin m, x (Sum.inl i) ^ 2)

noncomputable def radiusRight {m : ℕ} (x : Space m) : ℝ :=
  Real.sqrt (∑ i : Fin m, x (Sum.inr i) ^ 2)

def IsSaddle {m : ℕ} (u : Space m → ℝ) : Prop :=
  (∃ profile : ℝ → ℝ → ℝ,
    ∀ x, u x = profile (radiusLeft x) (radiusRight x)) ∧
  (∀ x y, radiusLeft x = radiusRight y → radiusRight x = radiusLeft y → u x = -u y) ∧
  ∀ x, radiusRight x < radiusLeft x → 0 < u x

noncomputable def fractionalLaplacian {m : ℕ} (s : ℝ) (u : Space m → ℝ) (x : Space m) : ℝ :=
  normalization m s / 2 * ∫ z, (2 * u x - u (x + z) - u (x - z)) /
    ‖z‖ ^ (2 * (m : ℝ) + 2 * s)

noncomputable def energy {m : ℕ} (s : ℝ) (φ : Space m → ℝ) : ℝ :=
  normalization m s / 2 * ∫ x, ∫ y, (φ x - φ y) ^ 2 /
    ‖x - y‖ ^ (2 * (m : ℝ) + 2 * s)

theorem main :
    ∀ m : ℕ, (m = 4 ∨ m = 5 ∨ m = 6) →
      ∀ s : ℝ, 0 < s → s < 1 → ∀ f : ℝ → ℝ, Bistable f →
        ∀ u : Space m → ℝ, ContDiff ℝ 2 u → (∀ x, |u x| < 1) →
          IsSaddle u → (∀ x, fractionalLaplacian s u x = f (u x)) →
          ∀ φ : Space m → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
            (∫ x, deriv f (u x) * φ x ^ 2) ≤ energy s φ := by
  sorry

end OMA.S_arxiv_1810_08483
