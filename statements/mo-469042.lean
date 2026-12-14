/-
Copyright 2026 The Open Math Agents Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Image of trace operator on `W^{2,1}(ℝ²)`

For the open right half-plane `Ω = (0, ∞) × ℝ` with boundary `∂Ω = {0} × ℝ ≃ ℝ`,
we formalize the Sobolev space `W^{2,1}(Ω)` with boundary trace `T u = g`, the
boundary Sobolev space `W^{1,1}(ℝ)`, and the Besov space `B^1_{1,1}(ℝ)`.

We show that:
1. The image of the trace operator `T : W^{2,1}(Ω) → W^{1,1}(ℝ)` is precisely `B^1_{1,1}(ℝ)`.
2. Every element of the trace image belongs to `W^{1,1}(ℝ)`.
3. The trace operator `T : W^{2,1}(Ω) → W^{1,1}(ℝ)` is not surjective: there exists
   `g ∈ W^{1,1}(ℝ)` outside the trace image.
4. The trace image is not weakly compact in `W^{1,1}(ℝ)` (in fact, even the bounded
   linear functional `g ↦ ∫ g` on `W^{1,1}(ℝ)` is unbounded on it).

Reference: https://mathoverflow.net/questions/469042
-/

namespace OMA.S_mo_469042

open MeasureTheory
open scoped ContDiff

/-- The open right half-plane `Ω = (0, ∞) × ℝ`. -/
def halfPlane : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ

/-- Partial derivative in the first (normal) coordinate `x`. -/
noncomputable def partialX (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => Φ (x, p.2)) p.1

/-- Partial derivative in the second (tangential) coordinate `y`. -/
noncomputable def partialY (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => Φ (p.1, y)) p.2

/-- Membership in the boundary Sobolev space `W^{1,1}(ℝ)` via distributional weak derivative. -/
def InW11 (g : ℝ → ℝ) : Prop :=
  Integrable g volume ∧
  ∃ g' : ℝ → ℝ, Integrable g' volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, g y * deriv φ y = -(∫ y, g' y * φ y)

/-- Membership in the Besov space `B^1_{1,1}(ℝ)` defined via `L^1` second differences. -/
def InB111 (g : ℝ → ℝ) : Prop :=
  Integrable g volume ∧
  (∫⁻ h in Set.Ioi (0 : ℝ),
    (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)) < ⊤

/-- `u ∈ W^{2,1}((0, ∞) × ℝ)` with boundary trace `T u = g` on `{0} × ℝ`, expressed via
distributional derivatives in `Ω` and the integration-by-parts trace identity on `∂Ω`. -/
def InW21WithTrace (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  IntegrableOn u halfPlane volume ∧
  Integrable g volume ∧
  ∃ u_x u_y u_xx u_xy u_yy : ℝ × ℝ → ℝ,
    IntegrableOn u_x halfPlane volume ∧
    IntegrableOn u_y halfPlane volume ∧
    IntegrableOn u_xx halfPlane volume ∧
    IntegrableOn u_xy halfPlane volume ∧
    IntegrableOn u_yy halfPlane volume ∧
    (∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∫ p in halfPlane, u p * partialX Φ p =
        -(∫ p in halfPlane, u_x p * Φ p) - ∫ y, g y * Φ (0, y)) ∧
    (∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ halfPlane →
      (∫ p in halfPlane, u p * partialY Φ p = -(∫ p in halfPlane, u_y p * Φ p)) ∧
      (∫ p in halfPlane, u_x p * partialX Φ p = -(∫ p in halfPlane, u_xx p * Φ p)) ∧
      (∫ p in halfPlane, u_x p * partialY Φ p = -(∫ p in halfPlane, u_xy p * Φ p)) ∧
      (∫ p in halfPlane, u_y p * partialX Φ p = -(∫ p in halfPlane, u_xy p * Φ p)) ∧
      (∫ p in halfPlane, u_y p * partialY Φ p = -(∫ p in halfPlane, u_yy p * Φ p)))

/-- The image of the trace operator `T : W^{2,1}((0, ∞) × ℝ) → L^1(ℝ)`. -/
def traceImage : Set (ℝ → ℝ) := {g | ∃ u, InW21WithTrace u g}

/-- The image of the trace operator on `W^{2,1}((0, ∞) × ℝ)` is precisely the Besov space
`B^1_{1,1}(ℝ)`, which is a proper subspace of `W^{1,1}(ℝ)` and is not weakly compact
in `W^{1,1}(ℝ)` (its image under the bounded linear functional `g ↦ ∫ g` is unbounded). -/
theorem main :
    (∀ g : ℝ → ℝ, g ∈ traceImage ↔ InB111 g) ∧
    (∀ g : ℝ → ℝ, g ∈ traceImage → InW11 g) ∧
    (∃ g : ℝ → ℝ, InW11 g ∧ g ∉ traceImage) ∧
    (∀ R : ℝ, ∃ g ∈ traceImage, R < ∫ y, g y) := by
  sorry

end OMA.S_mo_469042
