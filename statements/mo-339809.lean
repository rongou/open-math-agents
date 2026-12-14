import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Defs

/-!
# Discrete finite-propagation (Roe) *-algebra on a metric space

Source: https://mathoverflow.net/questions/339809 (question body).

In comparing the group convolution algebra with the equivariant Roe algebra, the question
considers the `*-algebra` of finite-propagation operators. In the discrete setting on a metric
space `X`, a kernel `K : X → X → ℂ` has propagation at most `r` if `K x y = 0` whenever
`dist x y > r`, and has finite row and column supports if `{y | K x y ≠ 0}` and
`{x | K x y ≠ 0}` are finite for every `x, y`. We state that kernels with finite propagation
and finite row/column support are closed under addition (propagation `≤ max r₁ r₂`), kernel
multiplication `kMul K₁ K₂ x z = ∑' y, K₁ x y * K₂ y z` (propagation `≤ r₁ + r₂`), and
adjoint `kAdj K x y = star (K y x)` (propagation `≤ r`), and that `kAdj` is an involutive
anti-homomorphism on `kMul`.

Credit: @yhay81

Not stated here: locally compact operators on `L²(G)` for a Lie group `G`, the embedding of
`C_c(G)` into the equivariant Roe algebra `ℂ[|G|]^G`, or maximal `C*`-completions.
-/

namespace OMA.S_mo_339809

/-- A kernel `K : X → X → ℂ` has propagation at most `r`. -/
def HasFiniteProp {X : Type} [Dist X] (K : X → X → ℂ) (r : ℝ) : Prop :=
  ∀ x y : X, r < dist x y → K x y = 0

/-- A kernel `K : X → X → ℂ` has finite row and column support. -/
def HasFinSupport {X : Type} (K : X → X → ℂ) : Prop :=
  (∀ x : X, {y : X | K x y ≠ 0}.Finite) ∧ (∀ y : X, {x : X | K x y ≠ 0}.Finite)

/-- Kernel composition `(K₁ * K₂)(x, z) = ∑' y, K₁ x y * K₂ y z`. -/
noncomputable def kMul {X : Type} (K₁ K₂ : X → X → ℂ) (x z : X) : ℂ :=
  ∑' y : X, K₁ x y * K₂ y z

/-- Kernel adjoint `K†(x, y) = star (K y x)`. -/
def kAdj {X : Type} (K : X → X → ℂ) (x y : X) : ℂ :=
  star (K y x)

theorem main :
    ∀ (X : Type) [MetricSpace X] (K₁ K₂ : X → X → ℂ) (r₁ r₂ : ℝ),
      HasFiniteProp K₁ r₁ → HasFiniteProp K₂ r₂ →
      HasFinSupport K₁ → HasFinSupport K₂ →
      HasFiniteProp (fun x y => K₁ x y + K₂ x y) (max r₁ r₂) ∧
      HasFinSupport (fun x y => K₁ x y + K₂ x y) ∧
      HasFiniteProp (kMul K₁ K₂) (r₁ + r₂) ∧
      HasFinSupport (kMul K₁ K₂) ∧
      HasFiniteProp (kAdj K₁) r₁ ∧
      HasFinSupport (kAdj K₁) ∧
      kAdj (kMul K₁ K₂) = kMul (kAdj K₂) (kAdj K₁) ∧
      kAdj (kAdj K₁) = K₁ := by
  sorry

end OMA.S_mo_339809
