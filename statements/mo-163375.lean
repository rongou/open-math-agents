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

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Problem `mo-163375`

Can an analytic arc of irreducible `SL₂(ℂ)`-characters always be lifted to an analytic arc of
representations of the form `ρ_t = exp(u₁ t + u₂ t² + ⋯) ρ` with every `uᵢ ∈ Z¹(π₁(M), Ad_ρ)`?

We formalize this for the trefoil knot complement `M = S³ \ N(K_{2,3})`, a classical irreducible
and boundary-irreducible compact orientable 3-manifold with incompressible torus boundary, whose
fundamental group is the trefoil knot group `Γ = ⟨a, b | a² = b³⟩` (`TrefoilGroup`).

We ask for the existence of:
- a non-abelian representation `ρ : TrefoilGroup →* SL₂(ℂ)`,
- a radius `r > 0` and a family `σ : ℂ → (TrefoilGroup →* SL₂(ℂ))` with `σ 0 = ρ` such that
  every `σ t` (`‖t‖ < r`) is irreducible, each character coordinate `t ↦ tr(σ t g)` is complex
  analytic on the open disk `B(0, r)`, and the character arc `χ_t = charOf (σ t)` is non-constant,
- such that for every sequence `u : ℕ → TrefoilGroup → M₂(ℂ)` of 1-cocycles
  `u n ∈ Z¹(TrefoilGroup, Ad_ρ)` and every `ε > 0`, the exponential expression
  `ρ_t(g) = exp(∑' n, t^(n+1) • u n g) * ρ(g)` fails to define a convergent homomorphism on
  `B(0, ε)` lifting `χ_t`.
-/

namespace OMA.S_mo_163375

/-- The defining relator `a² b⁻³` of the trefoil knot group `⟨a, b | a² = b³⟩`,
the fundamental group of the trefoil knot complement (an irreducible, boundary-irreducible
3-manifold with torus boundary). -/
def trefoilRel : FreeGroup Bool :=
  FreeGroup.of true ^ (2 : ℕ) * (FreeGroup.of false ^ (3 : ℕ))⁻¹

/-- The trefoil knot group `Γ = ⟨a, b | a² = b³⟩`. -/
abbrev TrefoilGroup : Type :=
  PresentedGroup ({trefoilRel} : Set (FreeGroup Bool))

/-- The special linear group `SL₂(ℂ)`. -/
abbrev SL2C : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- A representation `ρ : Γ →* SL₂(ℂ)` is non-abelian if its image is non-commutative. -/
def IsNonAbelian {Γ : Type*} [Group Γ] (ρ : Γ →* SL2C) : Prop :=
  ∃ g₁ g₂ : Γ, ρ g₁ * ρ g₂ ≠ ρ g₂ * ρ g₁

/-- A 2-dimensional complex representation `ρ : Γ →* SL₂(ℂ)` is irreducible if no nonzero vector
in `ℂ²` is a common eigenvector of all `ρ(g)` (equivalently, no 1-dimensional subspace is
invariant under `ρ(Γ)`). -/
def IsIrreducible {Γ : Type*} [Group Γ] (ρ : Γ →* SL2C) : Prop :=
  ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ g : Γ, ∀ c : ℂ, (ρ g).1.mulVec v ≠ c • v

/-- The character of a representation `ρ : Γ →* SL₂(ℂ)`. -/
def charOf {Γ : Type*} [Group Γ] (ρ : Γ →* SL2C) (g : Γ) : ℂ :=
  (ρ g).1.trace

/-- A map `u : Γ → M₂(ℂ)` belongs to the 1-cocycle space `Z¹(Γ, Ad_ρ)` if every `u g` lies in
`sl₂(ℂ)` (trace zero) and `u(g₁ g₂) = u(g₁) + Ad_{ρ(g₁)}(u(g₂))`. -/
def IsAdCocycle {Γ : Type*} [Group Γ] (ρ : Γ →* SL2C)
    (u : Γ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ g : Γ, (u g).trace = 0) ∧
  (∀ g₁ g₂ : Γ, u (g₁ * g₂) = u g₁ + (ρ g₁).1 * u g₂ * (ρ g₁)⁻¹.1)

/-- The exponential perturbation `ρ_t(g) = exp(u₁(g) t + u₂(g) t² + ⋯) · ρ(g)`
associated with a sequence `u` of `sl₂(ℂ)`-valued maps (where `u n` is `u_{n+1}`). -/
noncomputable def expLift {Γ : Type*} [Group Γ]
    (u : ℕ → Γ → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Γ →* SL2C) (t : ℂ) (g : Γ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (∑' n : ℕ, (t ^ (n + 1)) • u n g) * (ρ g).1

/-- There exist a non-abelian representation `ρ` of the trefoil knot group `π₁(M)` into `SL₂(ℂ)`
and a non-constant complex-analytic arc `χ_t = charOf (σ t)` of irreducible characters with
endpoint `χ₀ = charOf ρ` such that no sequence `u_i ∈ Z¹(π₁(M), Ad_ρ)` yields a convergent
homomorphism lift `exp(∑_{n≥1} u_n t^n) ρ` of `χ_t` on any neighborhood of `0`. -/
theorem main :
    ∃ (ρ : TrefoilGroup →* SL2C) (r : ℝ) (σ : ℂ → (TrefoilGroup →* SL2C)),
      0 < r ∧
      IsNonAbelian ρ ∧
      σ 0 = ρ ∧
      (∀ t : ℂ, ‖t‖ < r → IsIrreducible (σ t)) ∧
      (∀ g : TrefoilGroup, AnalyticOnNhd ℂ (fun t => charOf (σ t) g) (Metric.ball 0 r)) ∧
      (∃ g : TrefoilGroup, ∃ t : ℂ, ‖t‖ < r ∧ charOf (σ t) g ≠ charOf ρ g) ∧
      ∀ (u : ℕ → TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ n : ℕ, IsAdCocycle ρ (u n)) →
        ∀ ε : ℝ, 0 < ε →
          ¬ ((∀ g : TrefoilGroup, ∀ t : ℂ, ‖t‖ < ε →
                Summable (fun n : ℕ => (t ^ (n + 1)) • u n g)) ∧
             (∀ t : ℂ, ‖t‖ < ε → ∀ g₁ g₂ : TrefoilGroup,
                expLift u ρ t (g₁ * g₂) = expLift u ρ t g₁ * expLift u ρ t g₂) ∧
             (∀ t : ℂ, ‖t‖ < ε → ∀ g : TrefoilGroup,
                (expLift u ρ t g).trace = charOf (σ t) g)) := by
  sorry

end OMA.S_mo_163375
