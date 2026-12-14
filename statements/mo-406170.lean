import Mathlib

/-!
# Entropy at the initial time for the Fokker–Planck equation
https://mathoverflow.net/questions/406170

A sufficient spatial test is that w = v + Lv / c is a smooth positive
stationary probability density for some c > 0, with integrable cross log
moments. Here L is the full divergence-form operator. This permits a
nonzero transient v - w and requires no estimates on the evolving density.
The result uses uniqueness as in the question and needs no drift moment bound.
-/

open MeasureTheory Filter Topology
open scoped ContDiff
namespace OMA.S_mo_406170

abbrev Space (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

/-- Coordinate derivative at x, specified by its value. -/
def Partial (f : Space d → ℝ) (x : Space d) (i : Fin d) (a : ℝ) : Prop :=
  HasDerivAt (fun r : ℝ => f (x + r • Pi.single i 1)) a 0

/-- The i-th component of A grad f + b f, given the gradient g. -/
noncomputable def flux (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d)
    (f : Space d → ℝ) (g : Space d → Space d) (i : Fin d) (x : Space d) : ℝ :=
  (∑ j, A i j * g x j) + b x i * f x

/-- Lf = h, with witnesses for the gradient and diagonal flux derivatives. -/
def Spatial (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d)
    (f h : Space d → ℝ) : Prop :=
  ∃ g q : Space d → Space d,
    (∀ x i, Partial f x i (g x i)) ∧
    (∀ x i, Partial (flux A b f g i) x i (q x i)) ∧
    ∀ x, ∑ i, q x i = h x

def Density (f : Space d → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ Integrable f ∧ (∫ x, f x) = 1

/-- Smooth positive probability solution with strong initial trace. -/
def Solves (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d)
    (v : Space d → ℝ) (u : ℝ → Space d → ℝ) : Prop :=
  u 0 = v ∧
  Tendsto (fun t => ∫ x, |u t x - v x|) (𝓝[>] 0) (𝓝 0) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × Space d => u p.1 p.2) {p | 0 < p.1} ∧
  ∀ t, 0 < t → Density (u t) ∧ ∃ h : Space d → ℝ,
    Spatial A b (u t) h ∧ ∀ x, HasDerivAt (fun s => u s x) (h x) t

theorem main :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d)
    (v : Space d → ℝ) (u : ℝ → Space d → ℝ)
    (hv : Density v) (sv : ContDiff ℝ ∞ v)
    (hu : Solves A b v u)
    (unique : ∀ z, Solves A b v z → ∀ t, 0 < t → u t = z t)
    (test : ∃ (c : ℝ) (w : Space d → ℝ), 0 < c ∧ Density w ∧ ContDiff ℝ ∞ w ∧
      Spatial A b v (fun x => c * (w x - v x)) ∧ Spatial A b w (fun _ => 0) ∧
      Integrable (fun x => (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|))),
    (∀ t, 0 ≤ t → Integrable (fun x => u t x * Real.log (u t x))) ∧
    Tendsto (fun t => ∫ x, u t x * Real.log (u t x)) (𝓝[>] 0)
      (𝓝 (∫ x, v x * Real.log (v x))) := by
  sorry

end OMA.S_mo_406170
