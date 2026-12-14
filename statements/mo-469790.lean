import Mathlib

/-!
# Applying Li–Yau and Hamilton estimates at positive times

https://mathoverflow.net/questions/469790

A positive-time heat solution is smooth on each open space-time chart for
positive times. Its values at other times are immaterial. A forward translate
by a positive time solves the same equation on an open interval across zero
and has smooth data there. Both estimates pass to the original time by
closedness of the relevant inequalities.

The spatial differential operators below are the usual coordinate formulas
for a fixed Riemannian metric. The smooth-data estimates are premises:
the question is how to extend each estimate once its geometric hypotheses
give the smooth-data version.
-/

open Set
open scoped ContDiff

namespace OMA.S_mo_469790

abbrev Coordinates (n : ℕ) := Fin n → ℝ
abbrev Coefficients (n : ℕ) (M : Type*) :=
  M → Coordinates n → Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- Coordinate partial derivative in the direction of the i-th coordinate vector. -/
noncomputable def partialIn (f : Coordinates n → ℝ) (i : Fin n) (z : Coordinates n) : ℝ :=
  deriv (fun r : ℝ => f (z + Pi.single i r)) 0

noncomputable def chartValue (u : ℝ → M → ℝ) (x : M) (t : ℝ) (z : Coordinates n) : ℝ :=
  u t ((chartAt (Coordinates n) x).symm z)

noncomputable def center (x : M) : Coordinates n :=
  chartAt (Coordinates n) x x

/-- Christoffel symbols of the Levi-Civita connection in coordinates. -/
noncomputable def connection (g : Coefficients n M) (x : M) (z : Coordinates n)
    (i j k : Fin n) : ℝ :=
  (∑ l, (g x z)⁻¹ k l *
    (partialIn (fun p => g x p j l) i z + partialIn (fun p => g x p i l) j z -
      partialIn (fun p => g x p i j) l z)) / 2

/-- Components of the covariant spatial Hessian of the scalar solution. -/
noncomputable def hessian (g : Coefficients n M) (u : ℝ → M → ℝ)
    (x : M) (t : ℝ) (i j : Fin n) : ℝ :=
  let z := center (n := n) x
  let f := chartValue (n := n) u x t
  partialIn (fun p => partialIn f j p) i z -
    ∑ k, connection g x z i j k * partialIn f k z

/-- Laplace–Beltrami operator as the metric trace of the covariant Hessian. -/
noncomputable def laplace (g : Coefficients n M) (u : ℝ → M → ℝ)
    (x : M) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, (g x (center x))⁻¹ i j * hessian g u x t i j

/-- Squared norm of the spatial gradient, computed with the inverse metric. -/
noncomputable def gradientNormSq (g : Coefficients n M) (u : ℝ → M → ℝ)
    (x : M) (t : ℝ) : ℝ :=
  let z := center (n := n) x
  let f := chartValue (n := n) u x t
  ∑ i, ∑ j, (g x z)⁻¹ i j * partialIn f i z * partialIn f j z

/-- Positivity, smoothness in space-time, and the heat equation on an open time interval. -/
def PositiveHeat (g : Coefficients n M) (start stop : ℝ) (u : ℝ → M → ℝ) : Prop :=
  (∀ x t, t ∈ Ioo start stop → 0 < u t x ∧ deriv (fun s => u s x) t = laplace g u x t) ∧
  (∀ x, ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates n => chartValue (n := n) u x p.1 p.2)
    (Ioo start stop ×ˢ (chartAt (Coordinates n) x).target))

/-- A time origin strictly before zero gives a smooth solution across the initial slice. -/
def SmoothInitialHeat (g : Coefficients n M) (stop : ℝ) (u : ℝ → M → ℝ) : Prop :=
  ∃ start < 0, PositiveHeat g start stop u

/-- Use Real.log for the usual Li–Yau potential and id for the displayed scalar in the post. -/
noncomputable def liYauQuantity (g : Coefficients n M) (potential : ℝ → ℝ) (α : ℝ)
    (u : ℝ → M → ℝ) (x : M) (t elapsed : ℝ) : ℝ :=
  elapsed * (gradientNormSq g (fun s y => potential (u s y)) x t -
    α * deriv (fun s => potential (u s x)) t)

/-- The Hamilton tensor evaluated on a tangent vector twice.
The basic estimate uses the correction value / (2 * elapsed). -/
noncomputable def hamiltonQuantity (g : Coefficients n M) (correction : ℝ → ℝ → ℝ)
    (u : ℝ → M → ℝ) (x : M) (t elapsed : ℝ) (v : Coordinates n) : ℝ :=
  let z := center (n := n) x
  let f := chartValue (n := n) u x t
  ∑ i, ∑ j, v i * v j *
    (hessian g u x t i j - partialIn f i z * partialIn f j z / u t x +
      correction elapsed (u t x) * g x z i j)

/-- Transfer both estimates on each positive time interval. The Hamilton clause
includes the original correction explicitly. The Li–Yau clause permits the
identity and logarithmic potentials, and both constant and time-dependent bounds. -/
theorem main :
    ∀ (g : Coefficients n M) (T : ℝ) (u : ℝ → M → ℝ), PositiveHeat g 0 T u →
    (∀ ε ∈ Ioo 0 T,
      SmoothInitialHeat g (T - ε) (fun s x => u (s + ε) x) ∧
      ∀ x, ContDiffOn ℝ ∞ (chartValue (n := n) u x ε) (chartAt (Coordinates n) x).target) ∧
    (∀ (potential : ℝ → ℝ) (α : ℝ) (bound : ℝ → ℝ),
      ContinuousOn bound (Ioi 0) →
      (∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' →
        liYauQuantity g potential α w x t t ≤ bound t) →
      ∀ x t, t ∈ Ioo 0 T → liYauQuantity g potential α u x t t ≤ bound t) ∧
    (∀ correction : ℝ → ℝ → ℝ,
      (∀ value > 0, ContinuousOn (fun s => correction s value) (Ioi 0)) →
      (∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
        0 ≤ hamiltonQuantity g correction w x t t v) →
      ∀ x t, t ∈ Ioo 0 T → ∀ v, 0 ≤ hamiltonQuantity g correction u x t t v) ∧
    ((∀ T' w, SmoothInitialHeat g T' w → ∀ x t, t ∈ Ioo 0 T' → ∀ v,
      0 ≤ hamiltonQuantity g (fun s value => value / (2 * s)) w x t t v) →
      ∀ x t, t ∈ Ioo 0 T → ∀ v,
        0 ≤ hamiltonQuantity g (fun s value => value / (2 * s)) u x t t v) := by
  sorry

end OMA.S_mo_469790
