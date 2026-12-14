import Mathlib

/-!
Milstein and Itô–Stratonovich corrections for two finite-dimensional noise
models.
Source: https://mathoverflow.net/questions/448123
Credit: @thomasharvey94
-/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace OMA.S_mo_448123

abbrev State (n : ℕ) := Fin n → ℝ
abbrev NoiseMap (n m : ℕ) := Fin n → Fin m → ℝ

/-- The site's proposed pointwise scaling of a correlated additive driver. -/
noncomputable def localField {n m : ℕ} (A : NoiseMap n m) (x : State n)
    (e : Fin m) (i : Fin n) : ℝ := A i e * Real.sqrt (x i)

noncomputable def driverCov {n m : ℕ} (A : NoiseMap n m) (i j : Fin n) : ℝ :=
  ∑ e, A i e * A j e

noncomputable def driverStep {n m : ℕ} (A : NoiseMap n m) (z : State m)
    (i : Fin n) : ℝ := ∑ e, A i e * z e

noncomputable def localMixed {n m : ℕ} (A : NoiseMap n m) (e f : Fin m)
    (i : Fin n) : ℝ := A i e * A i f / 2

/-- The symmetric second-order increment, valid for commuting fields. -/
noncomputable def localMilstein {n m : ℕ} (A : NoiseMap n m) (dt : ℝ)
    (z : State m) (i : Fin n) : ℝ :=
  (∑ e, ∑ f, localMixed A e f i * (z e * z f - if e = f then dt else 0)) / 2

/-- Positive values enter the head cell and leave the tail cell. -/
def incidence {n m : ℕ} (tail head : Fin m → Fin n) (i : Fin n) (e : Fin m) : ℝ :=
  (if i = head e then 1 else 0) - (if i = tail e then 1 else 0)

/-- The face variance is twice the arithmetic mean times the face weight. -/
def faceVariance {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e : Fin m) : ℝ := w e * (x (tail e) + x (head e))

noncomputable def faceField {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e : Fin m) (i : Fin n) : ℝ :=
  incidence tail head i e * Real.sqrt (faceVariance tail head w x e)

noncomputable def faceMixed {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e f : Fin m) (i : Fin n) : ℝ :=
  incidence tail head i e * (w e / (2 * Real.sqrt (faceVariance tail head w x e))) *
    (faceField tail head w x f (tail e) + faceField tail head w x f (head e))

noncomputable def faceCov {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (i j : Fin n) : ℝ :=
  ∑ e, incidence tail head i e * incidence tail head j e * faceVariance tail head w x e

noncomputable def faceStep {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (z : State m) (i : Fin n) : ℝ :=
  ∑ e, faceField tail head w x e i * z e

noncomputable def faceSecondOrder {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (J : Fin m → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ e, ∑ f, faceMixed tail head w x e f i * J f e

/-- The pointwise correlated approximation has a centered, diagonal-variance
Milstein term. The conservative finite-volume version has zero Stratonovich
drift shift, with ordered cross-face terms in general. Positive initial density
alone gives no positivity guarantee for a Gaussian timestep. -/
theorem main :
    (∀ (n m : ℕ) (A : NoiseMap n m) (x : State n), (∀ i, 0 < x i) →
      (∀ e f i, HasDerivAt
        (fun t : ℝ => localField A (fun j => x j + t * localField A x f j) e i)
        (localMixed A e f i) 0 ∧ localMixed A e f i = localMixed A f e i) ∧
      (∀ dt z i, localMilstein A dt z i = (driverStep A z i ^ 2 - dt * driverCov A i i) / 4) ∧
      (∀ i, (∑ e, localMixed A e e i) / 2 = driverCov A i i / 4) ∧
      (∀ i j, x i * driverCov A i j = x j * driverCov A j i ↔
        (x i - x j) * driverCov A i j = 0)) ∧
    (∀ (x r s : ℝ), 0 ≤ x →
      x + Real.sqrt x * r + (r ^ 2 - s) / 4 = (Real.sqrt x + r / 2) ^ 2 - s / 4) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n m : ℕ)
      (A : NoiseMap n m) (x : State n) (Z : Fin m → Ω → ℝ) (dt : ℝ),
      (∀ e, Integrable (Z e) μ) →
      (∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ) →
      (∀ e, ∫ ω, Z e ω ∂μ = 0) →
      (∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) →
        (∀ i, ∫ ω, Real.sqrt (x i) * driverStep A (fun e => Z e ω) i ∂μ = 0) ∧
        (∀ i j, ∫ ω, (Real.sqrt (x i) * driverStep A (fun e => Z e ω) i) *
            (Real.sqrt (x j) * driverStep A (fun e => Z e ω) j) ∂μ =
          (dt * driverCov A i j) * Real.sqrt (x i) * Real.sqrt (x j))) ∧
    (∀ (n m : ℕ) (tail head : Fin m → Fin n) (w : State m) (x : State n),
      (∀ e f i, 0 < faceVariance tail head w x e → HasDerivAt
        (fun t : ℝ => faceField tail head w (fun j => x j + t * faceField tail head w x f j) e i)
        (faceMixed tail head w x e f i) 0) ∧
      (∀ i, (∑ e, faceMixed tail head w x e e i) / 2 = 0) ∧
      (∀ z, (∑ i, faceStep tail head w x z i) = 0) ∧
      (∀ J, (∑ i, faceSecondOrder tail head w x J i) = 0)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n m : ℕ)
      (tail head : Fin m → Fin n) (w : State m) (x : State n) (Z : Fin m → Ω → ℝ) (dt : ℝ),
      (∀ e, 0 ≤ faceVariance tail head w x e) → (∀ e, Integrable (Z e) μ) →
      (∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ) →
      (∀ e, ∫ ω, Z e ω ∂μ = 0) →
      (∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) →
        (∀ i, ∫ ω, faceStep tail head w x (fun e => Z e ω) i ∂μ = 0) ∧
        (∀ i j, ∫ ω, faceStep tail head w x (fun e => Z e ω) i *
            faceStep tail head w x (fun e => Z e ω) j ∂μ = dt * faceCov tail head w x i j)) ∧
    (faceMixed (fun e : Fin 2 => e.castSucc) (fun e => e.succ) (fun _ => 1) (fun _ => 1/2)
        0 1 0 ≠
      faceMixed (fun e : Fin 2 => e.castSucc) (fun e => e.succ) (fun _ => 1) (fun _ => 1/2)
        1 0 0) ∧
    (∀ (u v drift : ℝ), 0 < u → 0 < v → ∀ (dt : ℝ≥0), dt ≠ 0 →
      0 < gaussianReal 0 dt {z | u + drift +
        faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
          (![u, v] : State 2) (fun _ => z) 0 < 0}) := by sorry

end OMA.S_mo_448123
