import Mathlib.Probability.IdentDistribIndep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strong uniqueness implies weak uniqueness for mean field FBSDE

Source: https://mathoverflow.net/questions/456354
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The MathOverflow question considers a mean-field FBSDE on `[0, T]` driven by a `d`-dimensional
  Brownian motion `W` (written `B_t` in the first sentence and `W_t` in the display) with initial
  random variable `ξ`:
    `X_ξ(t) = ξ + ∫_0^t b(X_ξ(s), Y_ξ(s)) ds + σ W_t`,
    `Y_ξ(t) = g(X_ξ(T)) + ∫_t^T f(X_ξ(s), L(X_ξ(s)), Y_ξ(s)) ds - ∫_t^T Z_ξ(s) dW_s`,
  where `L(X_ξ(s))` is the law of `X_ξ(s)`.
* We represent a standard (non-mean-field) FBSDE with a frozen deterministic measure flow
  `μ : ℝ → Measure (Fin d → ℝ)` via `IsFrozenFBSDE`, abstracting the Itô integral
  `∫_t^T Z(s) dW_s` as `itoInt Z t`. A mean-field FBSDE solution (`IsMeanFieldFBSDE`) is then a
  frozen FBSDE solution with `μ s = Measure.map (fun ω => X ω s) ℙ`.
* Following the question's framing (deducing weak uniqueness for the mean-field FBSDE from strong
  uniqueness of the mean-field FBSDE and the Yamada-Watanabe theorem for standard FBSDEs as in
  Delarue 2002), `StrongUniquenessMF` states that `ξ₁ =ᵐ[ℙ] ξ₂` implies
  `(X₁(t), Y₁(t), Z₁(t)) = (X₂(t), Y₂(t), Z₂(t))` a.s. for all `t ∈ [0, T]`, and
  `YamadaWatanabeFrozen` states that for any frozen measure flow `μ` admitting a solution for `ξ₁`
  independent of `W`, there is a measurable solution functional `Φ` on `(ξ, W)` representing the
  solution for `ξ₁` a.s. and yielding a frozen-`μ` solution for any `ξ₂` independent of `W` with
  the same law as `ξ₁`.
* The conclusion asserts that if `ξ₁` and `ξ₂` are independent of `W` and have the same law
  (`IdentDistrib ξ₁ ξ₂ ℙ ℙ`), then `L(X₁(s)) = L(X₂(s))` for all `s ∈ [0, T]`.
-/

namespace OMA.S_mo_456354

open MeasureTheory ProbabilityTheory Set

/-- A solution `(X, Y, Z)` to the standard (non-mean-field) FBSDE on `[0, T]` with frozen
measure flow `μ`, initial condition `ξ`, driving process `W`, and Itô integral operator
`itoInt`. -/
def IsFrozenFBSDE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d k : ℕ} (T : ℝ)
    (b : (Fin d → ℝ) → (Fin k → ℝ) → (Fin d → ℝ)) (σ : ℝ)
    (g : (Fin d → ℝ) → (Fin k → ℝ))
    (f : (Fin d → ℝ) → Measure (Fin d → ℝ) → (Fin k → ℝ) → (Fin k → ℝ))
    (itoInt : (Ω → ℝ → Fin k → Fin d → ℝ) → ℝ → Ω → (Fin k → ℝ))
    (W : Ω → ℝ → (Fin d → ℝ)) (μ : ℝ → Measure (Fin d → ℝ))
    (ξ : Ω → (Fin d → ℝ))
    (X : Ω → ℝ → (Fin d → ℝ)) (Y : Ω → ℝ → (Fin k → ℝ))
    (Z : Ω → ℝ → (Fin k → Fin d → ℝ)) : Prop :=
  AEMeasurable (fun ω => (X ω, Y ω, Z ω)) P ∧
  (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
    X ω t = ξ ω + (∫ s in (0 : ℝ)..t, b (X ω s) (Y ω s)) + σ • W ω t) ∧
  (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
    Y ω t = g (X ω T) + (∫ s in t..T, f (X ω s) (μ s) (Y ω s)) - itoInt Z t ω)

/-- A solution `(X, Y, Z)` to the mean-field FBSDE on `[0, T]` with initial condition `ξ`,
where the measure argument in `f` is the marginal law `s ↦ Measure.map (fun ω => X ω s) P`. -/
def IsMeanFieldFBSDE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d k : ℕ} (T : ℝ)
    (b : (Fin d → ℝ) → (Fin k → ℝ) → (Fin d → ℝ)) (σ : ℝ)
    (g : (Fin d → ℝ) → (Fin k → ℝ))
    (f : (Fin d → ℝ) → Measure (Fin d → ℝ) → (Fin k → ℝ) → (Fin k → ℝ))
    (itoInt : (Ω → ℝ → Fin k → Fin d → ℝ) → ℝ → Ω → (Fin k → ℝ))
    (W : Ω → ℝ → (Fin d → ℝ))
    (ξ : Ω → (Fin d → ℝ))
    (X : Ω → ℝ → (Fin d → ℝ)) (Y : Ω → ℝ → (Fin k → ℝ))
    (Z : Ω → ℝ → (Fin k → Fin d → ℝ)) : Prop :=
  IsFrozenFBSDE P T b σ g f itoInt W (fun s => Measure.map (fun ω => X ω s) P) ξ X Y Z

/-- Strong (pathwise) uniqueness for the mean-field FBSDE: a.s. equal initial conditions yield
a.s. equal solution values at every `t ∈ [0, T]`. -/
def StrongUniquenessMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d k : ℕ} (T : ℝ)
    (b : (Fin d → ℝ) → (Fin k → ℝ) → (Fin d → ℝ)) (σ : ℝ)
    (g : (Fin d → ℝ) → (Fin k → ℝ))
    (f : (Fin d → ℝ) → Measure (Fin d → ℝ) → (Fin k → ℝ) → (Fin k → ℝ))
    (itoInt : (Ω → ℝ → Fin k → Fin d → ℝ) → ℝ → Ω → (Fin k → ℝ))
    (W : Ω → ℝ → (Fin d → ℝ)) : Prop :=
  ∀ (ξ₁ ξ₂ : Ω → (Fin d → ℝ))
    (X₁ X₂ : Ω → ℝ → (Fin d → ℝ)) (Y₁ Y₂ : Ω → ℝ → (Fin k → ℝ))
    (Z₁ Z₂ : Ω → ℝ → (Fin k → Fin d → ℝ)),
    ξ₁ =ᵐ[P] ξ₂ →
    IsMeanFieldFBSDE P T b σ g f itoInt W ξ₁ X₁ Y₁ Z₁ →
    IsMeanFieldFBSDE P T b σ g f itoInt W ξ₂ X₂ Y₂ Z₂ →
    ∀ t ∈ Icc (0 : ℝ) T,
      (fun ω => (X₁ ω t, Y₁ ω t, Z₁ ω t)) =ᵐ[P] (fun ω => (X₂ ω t, Y₂ ω t, Z₂ ω t))

/-- Yamada-Watanabe property for the standard (frozen-measure) FBSDE (Delarue 2002): for any
frozen measure flow `μ` and solution `(X₁, Y₁, Z₁)` with initial condition `ξ₁` independent of `W`,
there is a measurable solution functional `Φ` on `(ξ, W)` representing `(X₁, Y₁, Z₁)` a.s. and
producing a frozen-`μ` solution for any `ξ₂` independent of `W` with the same law as `ξ₁`. -/
def YamadaWatanabeFrozen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d k : ℕ} (T : ℝ)
    (b : (Fin d → ℝ) → (Fin k → ℝ) → (Fin d → ℝ)) (σ : ℝ)
    (g : (Fin d → ℝ) → (Fin k → ℝ))
    (f : (Fin d → ℝ) → Measure (Fin d → ℝ) → (Fin k → ℝ) → (Fin k → ℝ))
    (itoInt : (Ω → ℝ → Fin k → Fin d → ℝ) → ℝ → Ω → (Fin k → ℝ))
    (W : Ω → ℝ → (Fin d → ℝ)) : Prop :=
  ∀ (μ : ℝ → Measure (Fin d → ℝ)) (ξ₁ : Ω → (Fin d → ℝ))
    (X₁ : Ω → ℝ → (Fin d → ℝ)) (Y₁ : Ω → ℝ → (Fin k → ℝ))
    (Z₁ : Ω → ℝ → (Fin k → Fin d → ℝ)),
    ξ₁ ⟂ᵢ[P] W →
    IsFrozenFBSDE P T b σ g f itoInt W μ ξ₁ X₁ Y₁ Z₁ →
    ∃ Φ : (Fin d → ℝ) × (ℝ → Fin d → ℝ) →
        (ℝ → Fin d → ℝ) × (ℝ → Fin k → ℝ) × (ℝ → Fin k → Fin d → ℝ),
      Measurable Φ ∧
      (fun ω => (X₁ ω, Y₁ ω, Z₁ ω)) =ᵐ[P] (fun ω => Φ (ξ₁ ω, W ω)) ∧
      ∀ (ξ₂ : Ω → (Fin d → ℝ)),
        ξ₂ ⟂ᵢ[P] W → IdentDistrib ξ₁ ξ₂ P P →
        IsFrozenFBSDE P T b σ g f itoInt W μ ξ₂
          (fun ω => (Φ (ξ₂ ω, W ω)).1)
          (fun ω => (Φ (ξ₂ ω, W ω)).2.1)
          (fun ω => (Φ (ξ₂ ω, W ω)).2.2)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {d k : ℕ} (T : ℝ)
      (b : (Fin d → ℝ) → (Fin k → ℝ) → (Fin d → ℝ)) (σ : ℝ)
      (g : (Fin d → ℝ) → (Fin k → ℝ))
      (f : (Fin d → ℝ) → Measure (Fin d → ℝ) → (Fin k → ℝ) → (Fin k → ℝ))
      (itoInt : (Ω → ℝ → Fin k → Fin d → ℝ) → ℝ → Ω → (Fin k → ℝ))
      (W : Ω → ℝ → (Fin d → ℝ))
      (ξ₁ ξ₂ : Ω → (Fin d → ℝ))
      (X₁ X₂ : Ω → ℝ → (Fin d → ℝ)) (Y₁ Y₂ : Ω → ℝ → (Fin k → ℝ))
      (Z₁ Z₂ : Ω → ℝ → (Fin k → Fin d → ℝ)),
      AEMeasurable W P →
      ξ₁ ⟂ᵢ[P] W →
      ξ₂ ⟂ᵢ[P] W →
      IdentDistrib ξ₁ ξ₂ P P →
      StrongUniquenessMF P T b σ g f itoInt W →
      YamadaWatanabeFrozen P T b σ g f itoInt W →
      IsMeanFieldFBSDE P T b σ g f itoInt W ξ₁ X₁ Y₁ Z₁ →
      IsMeanFieldFBSDE P T b σ g f itoInt W ξ₂ X₂ Y₂ Z₂ →
      ∀ s ∈ Icc (0 : ℝ) T,
        Measure.map (fun ω => X₁ ω s) P = Measure.map (fun ω => X₂ ω s) P := by
  sorry

end OMA.S_mo_456354
