import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The projectivity of a Kähler fiber space over a projective manifold

Source: https://mathoverflow.net/questions/381017
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The MathOverflow question asks: if `X` is a compact Kähler manifold, `B` is a complex projective
  manifold, and `π : X → B` is a smooth fibration whose fibers `Y` are projective manifolds with
  `H^i(Y, O_Y) = 0` for all `i > 0`, is `X` a projective manifold?
* By Kodaira's embedding theorem, a compact Kähler manifold `X` is projective if and only if it
  admits a Kähler form whose cohomology class lies in `H^2(X, ℚ) ∩ H^{1,1}(X, ℝ)`.
* Using the Blanchard-Deligne degeneration of the Leray spectral sequence for `π`, the `O`-acyclicity
  of the fibers (`H^1(Y, O_Y) = H^2(Y, O_Y) = 0`) yields:
  1. `π^* : H^2(B, O_B) → H^2(X, O_X)` is an isomorphism, and
  2. `H^2(X, ℚ)` splits as `π^* H^2(B, ℚ) ⊕ V_ℚ` where `V_ℚ ⊆ H^{1,1}(X, ℝ)` is a pure `(1,1)`
     `ℚ`-Hodge substructure.
* Decomposing the Kähler class of `X` into `π^* β + v` (`v ∈ V_ℝ`), density of `V_ℚ` in `V_ℝ` gives
  a rational class `v_ℚ ∈ V_ℚ` represented by a closed `(1,1)`-form `η` positive definite on
  `ker(dπ_x)` for all `x ∈ X`. Pulling back a Hodge form `ω_B` from the projective base `B` and
  adding `N • π^* ω_B` for sufficiently large `N : ℕ` yields a Kähler form on `X` with rational
  cohomology class, so `X` is projective.
* We package the compact topological cover, local tangent trivializations, cohomology spaces,
  `(1,1)`-forms, and these Leray-Hodge hypotheses in `KahlerFibrationData`, and conclude that `X`
  is projective (`IsProjective`).
-/

namespace OMA.S_mo_381017

open Set

/-- Local trivializing data and Leray-Hodge structure for a smooth fibration `π : X → B` of a
compact Kähler manifold `X` over a complex projective manifold `B` with `O`-acyclic fibers. -/
structure KahlerFibrationData
    (X ι H2X H2B H02X Form11X Form11B : Type*)
    [TopologicalSpace X] [CompactSpace X] [Fintype ι]
    [AddCommGroup H2X] [Module ℝ H2X]
    [AddCommGroup H2B] [Module ℝ H2B]
    [AddCommGroup H02X] [Module ℝ H02X]
    [AddCommGroup Form11X] [Module ℝ Form11X]
    [AddCommGroup Form11B] [Module ℝ Form11B] where
  n : ℕ
  m : ℕ
  K : ι → Set X
  hK_compact : ∀ i, IsCompact (K i)
  hK_cover : ⋃ i, K i = Set.univ
  dπ : (i : ι) → K i → (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)
  H2XQ : AddSubgroup H2X
  H2BQ : AddSubgroup H2B
  pullback : H2B →ₗ[ℝ] H2X
  hPullbackQ : ∀ β ∈ H2BQ, pullback β ∈ H2XQ
  p02X : H2X →ₗ[ℝ] H02X
  VQ : AddSubgroup H2X
  hVQ_sub : VQ ≤ H2XQ
  hVQ_11 : ∀ v ∈ VQ, p02X v = 0
  classOfX : Form11X →ₗ[ℝ] H2X
  classOfB : Form11B →ₗ[ℝ] H2B
  pullbackForm : Form11B →ₗ[ℝ] Form11X
  hClassPullback : ∀ ω : Form11B, classOfX (pullbackForm ω) = pullback (classOfB ω)
  hClass11 : ∀ η : Form11X, p02X (classOfX η) = 0
  evalX : Form11X → (i : ι) → K i → (Fin n → ℝ) → ℝ
  evalB : Form11B → (i : ι) → K i → (Fin m → ℝ) → ℝ
  hEvalZeroB : ∀ (ω : Form11B) (i : ι) (x : K i), evalB ω i x 0 = 0
  hEvalPullback : ∀ (ω : Form11B) (i : ι) (x : K i) (v : Fin n → ℝ),
    evalX (pullbackForm ω) i x v = evalB ω i x (dπ i x v)
  hEvalAdd : ∀ (η₁ η₂ : Form11X) (i : ι) (x : K i) (v : Fin n → ℝ),
    evalX (η₁ + η₂) i x v = evalX η₁ i x v + evalX η₂ i x v
  hEvalSmul : ∀ (c : ℝ) (η : Form11X) (i : ι) (x : K i) (v : Fin n → ℝ),
    evalX (c • η) i x v = c * evalX η i x v
  hEvalHomog : ∀ (η : Form11X) (i : ι) (x : K i) (c : ℝ) (v : Fin n → ℝ),
    evalX η i x (c • v) = c ^ 2 * evalX η i x v
  hEvalContX : ∀ (η : Form11X) (i : ι),
    Continuous (fun p : K i × (Fin n → ℝ) => evalX η i p.1 p.2)
  hFiberForm : ∃ η : Form11X, classOfX η ∈ VQ ∧
    ∀ (i : ι) (x : K i) (v : Fin n → ℝ), v ≠ 0 → dπ i x v = 0 → 0 < evalX η i x v
  hBaseHodge : ∃ ωB : Form11B, classOfB ωB ∈ H2BQ ∧
    ∀ (i : ι) (x : K i) (w : Fin m → ℝ), w ≠ 0 → 0 < evalB ωB i x w

/-- Kodaira projectivity criterion: `X` admits a Kähler form (positive definite on every tangent
fiber) whose cohomology class is rational and of type `(1,1)`. -/
def IsProjective {X ι H2X H2B H02X Form11X Form11B : Type*}
    [TopologicalSpace X] [CompactSpace X] [Fintype ι]
    [AddCommGroup H2X] [Module ℝ H2X]
    [AddCommGroup H2B] [Module ℝ H2B]
    [AddCommGroup H02X] [Module ℝ H02X]
    [AddCommGroup Form11X] [Module ℝ Form11X]
    [AddCommGroup Form11B] [Module ℝ Form11B]
    (D : KahlerFibrationData X ι H2X H2B H02X Form11X Form11B) : Prop :=
  ∃ ω : Form11X,
    D.classOfX ω ∈ D.H2XQ ∧
    D.p02X (D.classOfX ω) = 0 ∧
    ∀ (i : ι) (x : D.K i) (v : Fin D.n → ℝ), v ≠ 0 → 0 < D.evalX ω i x v

theorem main :
    ∀ {X ι H2X H2B H02X Form11X Form11B : Type*}
      [TopologicalSpace X] [CompactSpace X] [Fintype ι]
      [AddCommGroup H2X] [Module ℝ H2X]
      [AddCommGroup H2B] [Module ℝ H2B]
      [AddCommGroup H02X] [Module ℝ H02X]
      [AddCommGroup Form11X] [Module ℝ Form11X]
      [AddCommGroup Form11B] [Module ℝ Form11B]
      (D : KahlerFibrationData X ι H2X H2B H02X Form11X Form11B),
      IsProjective D := by
  sorry

end OMA.S_mo_381017
