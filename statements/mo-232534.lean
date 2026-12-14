import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.S_mo_232534

/-!
# Equivalence Between A-Paths and Lie Algebroid Morphisms `TI → A` (`mo-232534`)

Let `A → M` be a rank-`r` Lie algebroid (locally `M × ℝ^r` over `M ⊆ ℝ^n`) with anchor
`♯ : A → TM` and skew-symmetric bracket structure functions `C^α_{βγ}(x)`.
In Crainic–Fernandes' integration of Lie algebroids, a `C¹` path `a : I → A` covering
`γ = π ∘ a : I → M` is an *A-path* if `♯(γ(t), a(t)) = γ'(t)`.

We formalize the complete equivalence between A-paths and Lie algebroid morphisms `TI → A`:
1. **Bundle morphism bijection (`a dt : TI → A`)**: Fiberwise `ℝ`-linear bundle morphisms
   `Φ : ℝ × ℝ → ℝ^r` covering `γ` correspond bijectively to paths `a : ℝ → ℝ^r` via
   `Φ(t, v) = v • a(t)` and `a(t) = Φ(t, 1)`.
2. **Anchor compatibility equivalence**: `Φ_a = a dt` commutes with anchors
   (`♯(γ(t), Φ_a(t, v)) = v • γ'(t)` for all `v ∈ ℝ`) if and only if `a` satisfies the
   A-path equation `♯(γ(t), a(t)) = γ'(t)`.
3. **Vaintrob / Chevalley–Eilenberg chain-map equivalence**:
   - On `0`-forms `f : ℝ^n → ℝ`, `d_{TI}(Φ_a^* f) = Φ_a^*(d_A f)` holds for all
     differentiable `f` (in fact iff it holds for all coordinate projections `x_i`) if and
     only if `a` is an A-path.
   - On all higher degrees `k ≥ 1`, every alternating `(k + 1)`-multilinear form `η` on
     `ℝ^r` pulls back identically to `0` along `Φ_a = a dt`, matching `Ω^{k+1}(TI) = 0`.
4. **Higgins–Mackenzie bracket compatibility identity**: For any skew-symmetric structure
   functions `C^α_{βγ}` and any `C¹` vector fields `X₁ = f₁ ∂_t`, `X₂ = f₂ ∂_t` on `I`,
   the Higgins–Mackenzie compatibility formula holds automatically for every `C¹` path `a`.
5. **Concrete action Lie algebroid instance (`𝔰𝔬(3) ⋉ ℝ³`)**: Circular rotation around the
   `z`-axis defines an explicit A-path and hence a Lie algebroid morphism
   `Tℝ → 𝔰𝔬(3) ⋉ ℝ³` with skew-symmetric cross-product structure constants.
-/

/-- The bundle morphism `a dt : TI → A` induced by a path `a : ℝ → ℝ^r`, acting on `(t, v) ∈ I × ℝ`
by `(t, v) ↦ v • a(t)`. -/
def pathBundleMorphism {r : ℕ} (a : ℝ → Fin r → ℝ) (t v : ℝ) : Fin r → ℝ :=
  fun α => v * a t α

/-- Fiberwise `ℝ`-linearity of a vector bundle morphism `Φ : I × ℝ → ℝ^r`. -/
def IsBundleMorphism {r : ℕ} (Φ : ℝ → ℝ → Fin r → ℝ) : Prop :=
  (∀ t v₁ v₂, Φ t (v₁ + v₂) = fun α => Φ t v₁ α + Φ t v₂ α) ∧
  (∀ t c v, Φ t (c * v) = fun α => c * Φ t v α)

/-- Anchor map `♯_x : ℝ^r → ℝ^n` determined by an `n × r` matrix field `ρ(x)`. -/
def anchorEval {n r : ℕ} (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
    (x : Fin n → ℝ) (ξ : Fin r → ℝ) : Fin n → ℝ :=
  fun i => ∑ α : Fin r, ρ x i α * ξ α

/-- Anchor compatibility `♯(γ(t), Φ(t, v)) = v • γ'(t)` for a bundle morphism `Φ : TI → A`. -/
def IsAnchorCompatible {n r : ℕ} (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
    (γ γ' : Fin n → ℝ) (Φ : ℝ → ℝ → Fin r → ℝ) (t : ℝ) : Prop :=
  ∀ v : ℝ, anchorEval ρ γ (Φ t v) = fun i => v * γ' i

/-- A-path equation `♯(γ(t), a(t)) = γ'(t)` at parameter `t`. -/
def IsAPathAt {n r : ℕ} (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
    (γ γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ) : Prop :=
  anchorEval ρ γ (a t) = γ'

/-- Multilinear alternating `(m)`-form on `ℝ^r` (representing fiberwise Chevalley–Eilenberg forms). -/
def IsAlternatingForm {r m : ℕ} (η : (Fin m → Fin r → ℝ) → ℝ) : Prop :=
  (∀ (u : Fin m → Fin r → ℝ) (j : Fin m) (c : ℝ),
    η (Function.update u j (fun α => c * u j α)) = c * η u) ∧
  (∀ (u : Fin m → Fin r → ℝ) (j₁ j₂ : Fin m), j₁ ≠ j₂ → u j₁ = u j₂ → η u = 0)

/-- Pullback `(a dt)^* η` of a fiberwise `m`-form `η` on `A` to `TI`. -/
def pullbackForm {r m : ℕ} (a : ℝ → Fin r → ℝ) (η : (Fin m → Fin r → ℝ) → ℝ)
    (t : ℝ) (v : Fin m → ℝ) : ℝ :=
  η (fun j => pathBundleMorphism a t (v j))

/-- Skew-symmetry `C^α_{βγ} = -C^α_{γβ}` of Lie algebroid bracket structure functions. -/
def IsSkewStructure {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ) : Prop :=
  ∀ α β γ : Fin r, C α β γ = -C α γ β

/-- Anchor matrix of the action Lie algebroid `𝔰𝔬(3) ⋉ ℝ³`, where `♯_x(ξ) = ξ × x`. -/
def so3Anchor (x : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, x 2, -x 1],
    ![-x 2, 0, x 0],
    ![x 1, -x 0, 0]]

/-- Structure constants of `𝔰𝔬(3)` (the cross-product Lie bracket on `ℝ³`). -/
def so3Bracket : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun α β γ =>
    if (α = 0 ∧ β = 1 ∧ γ = 2) ∨ (α = 1 ∧ β = 2 ∧ γ = 0) ∨ (α = 2 ∧ β = 0 ∧ γ = 1) then 1
    else if (α = 0 ∧ β = 2 ∧ γ = 1) ∨ (α = 1 ∧ β = 0 ∧ γ = 2) ∨ (α = 2 ∧ β = 1 ∧ γ = 0) then -1
    else 0

theorem main :
    -- (1) Canonical bijection between paths `a : ℝ → ℝ^r` and bundle morphisms `Φ : TI → A`
    (∀ (r : ℕ),
      (∀ a : ℝ → Fin r → ℝ, IsBundleMorphism (pathBundleMorphism a)) ∧
      (∀ a : ℝ → Fin r → ℝ, ∀ t : ℝ, pathBundleMorphism a t 1 = a t) ∧
      (∀ Φ : ℝ → ℝ → Fin r → ℝ, IsBundleMorphism Φ →
        pathBundleMorphism (fun t => Φ t 1) = Φ)) ∧
    -- (2) Anchor compatibility of `a dt` is equivalent to the A-path equation
    (∀ (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
        (γ γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ),
      IsAnchorCompatible ρ γ γ' (pathBundleMorphism a) t ↔ IsAPathAt ρ γ γ' a t) ∧
    -- (3) Vaintrob / Chevalley–Eilenberg equivalence on 0-forms and automatic vanishing on k ≥ 1
    (∀ (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
        (γ : ℝ → Fin n → ℝ) (γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ),
      HasDerivAt γ γ' t →
      ((IsAPathAt ρ (γ t) γ' a t ↔
        ∀ (f : (Fin n → ℝ) → ℝ) (df : (Fin n → ℝ) →L[ℝ] ℝ),
          HasFDerivAt f df (γ t) →
          HasDerivAt (fun s => f (γ s)) (df (anchorEval ρ (γ t) (a t))) t) ∧
       (∀ (m : ℕ), 2 ≤ m → ∀ (η : (Fin m → Fin r → ℝ) → ℝ),
          IsAlternatingForm η → ∀ (v : Fin m → ℝ), pullbackForm a η t v = 0))) ∧
    -- (4) Higgins–Mackenzie bracket compatibility holds automatically for every C¹ path `a`
    (∀ (r : ℕ) (C : Fin r → Fin r → Fin r → ℝ), IsSkewStructure C →
      ∀ (f₁ f₂ : ℝ → ℝ) (f₁' f₂' : ℝ) (a : ℝ → Fin r → ℝ) (a' : Fin r → ℝ) (t : ℝ),
        HasDerivAt f₁ f₁' t → HasDerivAt f₂ f₂' t →
        (∀ α : Fin r, HasDerivAt (fun s => a s α) (a' α) t) →
        ∀ α : Fin r,
          HasDerivAt (fun s => f₂ s * a s α) (f₂' * a t α + f₂ t * a' α) t ∧
          HasDerivAt (fun s => f₁ s * a s α) (f₁' * a t α + f₁ t * a' α) t ∧
          (f₁ t * (f₂' * a t α + f₂ t * a' α) - f₂ t * (f₁' * a t α + f₁ t * a' α)) +
            ∑ β : Fin r, ∑ γ : Fin r,
              (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ =
          pathBundleMorphism a t (f₁ t * f₂' - f₂ t * f₁') α) ∧
    -- (5) Concrete Lie algebroid instance `𝔰𝔬(3) ⋉ ℝ³`: circular rotation is an A-path
    (IsSkewStructure so3Bracket ∧
      ∀ (R ω t : ℝ),
        let γ : ℝ → Fin 3 → ℝ := fun s => ![R * Real.cos (ω * s), R * Real.sin (ω * s), 0]
        let γ' : Fin 3 → ℝ := ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), 0]
        let a : ℝ → Fin 3 → ℝ := fun _ => ![0, 0, ω]
        HasDerivAt γ γ' t ∧
        IsAPathAt so3Anchor (γ t) γ' a t ∧
        IsAnchorCompatible so3Anchor (γ t) γ' (pathBundleMorphism a) t) := by
  sorry

end OMA.S_mo_232534
