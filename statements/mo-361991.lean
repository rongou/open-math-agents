import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

namespace OMA.S_mo_361991

open Polynomial

/-- Ring of dual numbers `K[ε]/(ε²)` over a commutative ring `K`, represented as pairs `(re, eps)`. -/
structure DualNum (K : Type*) where
  re : K
  eps : K

section DualArithmetic

variable {K : Type*} [CommRing K]

/-- Addition in `K[ε]/(ε²)`. -/
def dualAdd (z w : DualNum K) : DualNum K :=
  ⟨z.re + w.re, z.eps + w.eps⟩

/-- Subtraction in `K[ε]/(ε²)`. -/
def dualSub (z w : DualNum K) : DualNum K :=
  ⟨z.re - w.re, z.eps - w.eps⟩

/-- Multiplication in `K[ε]/(ε²)` with `ε² = 0`. -/
def dualMul (z w : DualNum K) : DualNum K :=
  ⟨z.re * w.re, z.re * w.eps + z.eps * w.re⟩

/-- Canonical embedding `a ↦ a + 0·ε` of `K` into `K[ε]/(ε²)`. -/
def dualOfBase (a : K) : DualNum K :=
  ⟨a, 0⟩

/-- Pure nilpotent element `c·ε` in `K[ε]/(ε²)`. -/
def dualEps (c : K) : DualNum K :=
  ⟨0, c⟩

/-- Infinitesimal translation `(x', y') ↦ (x' + c·ε, y' + d·ε)` on `U × Spec(K[ε]/(ε²))`
corresponding to the Čech 1-cocycle `c ∂_x + d ∂_y ∈ H⁰(U' ∩ V', T_{S'})`. -/
def infTranslate (c d : K) (p : DualNum K × DualNum K) : DualNum K × DualNum K :=
  (dualAdd p.1 (dualEps c), dualAdd p.2 (dualEps d))

/-- Moving-center blow-up equation `(x - c·ε) Y = (y - d·ε) X` in `U × P¹ × Spec(K[ε]/(ε²))`
for the blow-up of `S × Spec(K[ε]/(ε²))` along the subscheme `x - c·ε = y - d·ε = 0`. -/
def movingBlowupEq (c d : K) (x y X Y : DualNum K) : Prop :=
  dualMul (dualSub x (dualEps c)) Y = dualMul (dualSub y (dualEps d)) X

/-- Trivial blow-up equation `x' Y = y' X` on `U' × Spec(K[ε]/(ε²))`. -/
def trivialBlowupEq (x' y' X Y : DualNum K) : Prop :=
  dualMul x' Y = dualMul y' X

end DualArithmetic

noncomputable section

section TangentSequence

variable {K : Type*} [CommRing K]

/-- Coordinate ring `K[u][x]` of the affine blow-up chart `U₀` (`X ≠ 0`, `y = x u`, `E = {x = 0}`),
and identically `K[v][y]` of the chart `U₁` (`Y ≠ 0`, `x = y v`, `E = {y = 0}`). -/
abbrev ChartRing (K : Type*) [CommRing K] := Polynomial (Polynomial K)

/-- Differential `dβ₀ : T_{S'}|_{U₀} → (β* T_S)|_{U₀}` on chart `U₀` (`y = x u`):
`α ∂_x + β ∂_u ↦ α (β* ∂_x + u β* ∂_y) + β (x β* ∂_y)`. -/
def dBeta0 (α β : ChartRing K) : ChartRing K × ChartRing K :=
  (α, C (X : Polynomial K) * α + X * β)

/-- Cokernel map `q₀ : (β* T_S)|_{U₀} → O_E(-E)|_{U₀} ≅ K[u]` (in local frame `X`):
`f β* ∂_x + g β* ∂_y ↦ (g - u f)|_{x = 0}`. -/
def q0 (fg : ChartRing K × ChartRing K) : Polynomial K :=
  fg.2.eval 0 - (X : Polynomial K) * fg.1.eval 0

/-- Differential `dβ₁ : T_{S'}|_{U₁} → (β* T_S)|_{U₁}` on chart `U₁` (`x = y v`):
`γ ∂_y + δ ∂_v ↦ γ (v β* ∂_x + β* ∂_y) + δ (y β* ∂_x)`. -/
def dBeta1 (γ δ : ChartRing K) : ChartRing K × ChartRing K :=
  (C (X : Polynomial K) * γ + X * δ, γ)

/-- Cokernel map `q₁ : (β* T_S)|_{U₁} → O_E(-E)|_{U₁} ≅ K[v]` (in local frame `Y`):
`f β* ∂_x + g β* ∂_y ↦ (v g - f)|_{y = 0}`. -/
def q1 (fg : ChartRing K × ChartRing K) : Polynomial K :=
  (X : Polynomial K) * fg.2.eval 0 - fg.1.eval 0

/-- Constant vector field `c β* ∂_x + d β* ∂_y` on `U' = β⁻¹(U)` viewed on either chart. -/
def constVec (c d : K) : ChartRing K × ChartRing K :=
  (C (C c), C (C d))

/-- Local representation of a global section `a X + b Y ∈ H⁰(E, O_E(-E))` on chart `U₀`
(where `Y = u X`, giving `a + b u ∈ K[u]`). -/
def sectionU0 (a b : K) : Polynomial K :=
  C a + C b * X

/-- Local representation of `a X + b Y ∈ H⁰(E, O_E(-E))` on chart `U₁`
(where `X = v Y`, giving `a v + b ∈ K[v]`). -/
def sectionU1 (a b : K) : Polynomial K :=
  C a * X + C b

end TangentSequence

end

/-- Explicit description of the Kodaira–Spencer connecting homomorphism
`∂ : H⁰(O_E(-E)) → H¹(T_{S'})` for the blow-up `β : S' → S` of a smooth surface at a point `s`
(`mo-361991`).

Over any commutative ring `K`, in local coordinates `(x, y)` on an affine chart `U` centered at `s`
with homogeneous coordinates `(X : Y)` on `E ≅ P¹` (`x Y = y X`) and dual numbers `K[ε]/(ε²)`:
1. **Exactness of `0 → T_{S'} → β* T_S → O_E(-E) → 0` on both charts**:
   On `U₀` (`y = x u`), `dβ₀` is injective, `q₀` is surjective, and `ker q₀ = im dβ₀`.
   On `U₁` (`x = y v`), `dβ₁` is injective, `q₁` is surjective, and `ker q₁ = im dβ₁`.
   On the overlap `U₀₁` (`Y = u X`, `v u = 1`), the two cokernel maps satisfy the exact
   `O_E(1)`-transition identity `(v g - f) Y = (g - u f) X`.
2. **Unique Lift & Explicit Moving-Center Formula `(c, d) = (-b, a)`**:
   For any section `a X + b Y ∈ H⁰(E, O_E(-E))`, a constant vector field
   `c β* ∂_x + d β* ∂_y` lifts `a X + b Y` under `q₀` and `q₁` if and only if
   `c = -b` and `d = a`. Thus the Čech 1-cocycle `∂(a X + b Y)` on `{U', S \ {s}}` is
   `(-b) ∂_x + a ∂_y`.
3. **Explicit First-Order Deformation over `Spec(K[ε]/(ε²))`**:
   The infinitesimal translation gluing `infTranslate c d` satisfies the group law
   `Φ_{c₁, d₁} ∘ Φ_{c₂, d₂} = Φ_{c₁+c₂, d₁+d₂}`, is invertible with inverse `Φ_{-c, -d}`,
   maps the trivial blow-up `x' Y = y' X` isomorphically onto the moving-center blow-up
   `(x - c·ε) Y = (y - d·ε) X` along `x - c·ε = y - d·ε = 0`, and reduces at `ε = 0` to
   `x Y = y X`. For `(c, d) = (-b, a)`, the deformed blow-up equation is
   `(x + b·ε) Y = (y - a·ε) X`, whose chart equations on `U₀` (`Y = u X`) and `U₁` (`X = v Y`)
   are `y = x u + (a + b u) ε` and `x = y v - (a v + b) ε`.
4. **Coboundary / Global-Lift Criterion**:
   On `U₀`, a constant vector field `c β* ∂_x + d β* ∂_y` lies in `T_{S'}(U₀)` (`im dβ₀`)
   iff `c = 0 ∧ d = 0`; hence `∂(a X + b Y)` vanishes in `H¹(S', T_{S'})` precisely when
   `(-b) ∂_x + a ∂_y` differs from a global vector field on `S` by a section of `T_{S'}`. -/
theorem main :
    ∀ (K : Type*) [CommRing K],
      -- 1. Exactness of 0 -> T_{S'} -> beta^* T_S -> O_E(-E) -> 0 on U_0, U_1, and overlap
      (((∀ α₁ β₁ α₂ β₂ : ChartRing K, dBeta0 α₁ β₁ = dBeta0 α₂ β₂ → α₁ = α₂ ∧ β₁ = β₂) ∧
        (∀ p : Polynomial K, ∃ fg : ChartRing K × ChartRing K, q0 fg = p) ∧
        (∀ fg : ChartRing K × ChartRing K, q0 fg = 0 ↔ ∃ α β : ChartRing K, dBeta0 α β = fg)) ∧
       ((∀ γ₁ δ₁ γ₂ δ₂ : ChartRing K, dBeta1 γ₁ δ₁ = dBeta1 γ₂ δ₂ → γ₁ = γ₂ ∧ δ₁ = δ₂) ∧
        (∀ p : Polynomial K, ∃ fg : ChartRing K × ChartRing K, q1 fg = p) ∧
        (∀ fg : ChartRing K × ChartRing K, q1 fg = 0 ↔ ∃ γ δ : ChartRing K, dBeta1 γ δ = fg)) ∧
       (∀ f g u v X Y : K, Y = u * X → v * u = 1 → (v * g - f) * Y = (g - u * f) * X)) ∧
      -- 2. Unique constant lift: q_0(constVec c d) = a + b u ∧ q_1(constVec c d) = a v + b ↔ c = -b ∧ d = a
      (∀ a b c d : K,
        (q0 (constVec c d) = sectionU0 a b ∧ q1 (constVec c d) = sectionU1 a b) ↔
          (c = -b ∧ d = a)) ∧
      -- 3. Explicit dual-number gluing & moving-center blow-up (x + b ε) Y = (y - a ε) X
      ((∀ c₁ d₁ c₂ d₂ : K, ∀ p : DualNum K × DualNum K,
          infTranslate c₁ d₁ (infTranslate c₂ d₂ p) = infTranslate (c₁ + c₂) (d₁ + d₂) p) ∧
       (∀ c d : K, ∀ p : DualNum K × DualNum K,
          infTranslate c d (infTranslate (-c) (-d) p) = p ∧
          infTranslate (-c) (-d) (infTranslate c d p) = p) ∧
       (∀ c d : K, ∀ x' y' X Y : DualNum K,
          movingBlowupEq c d (infTranslate c d (x', y')).1 (infTranslate c d (x', y')).2 X Y ↔
            trivialBlowupEq x' y' X Y) ∧
       (∀ c d : K, ∀ x y X Y : DualNum K,
          movingBlowupEq c d x y X Y → x.re * Y.re = y.re * X.re) ∧
       (∀ a b x y u v : K,
          (movingBlowupEq (-b) a ⟨x, 0⟩ ⟨y, a + b * u⟩ (dualOfBase 1) (dualOfBase u) ↔ y = x * u) ∧
          (movingBlowupEq (-b) a ⟨x, -(a * v + b)⟩ ⟨y, 0⟩ (dualOfBase v) (dualOfBase 1) ↔
            x = y * v))) ∧
      -- 4. Constant vector field lies in T_{S'}(U_0) iff c = 0 ∧ d = 0
      (∀ c d : K, (∃ α β : ChartRing K, dBeta0 α β = constVec c d) ↔ (c = 0 ∧ d = 0)) := by
  sorry

end OMA.S_mo_361991
