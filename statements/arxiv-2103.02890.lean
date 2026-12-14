import Mathlib

/-!
Source: https://arxiv.org/pdf/2103.02890v1, equation (1.1) and Theorem 1.1.

Let (B_n) be the complex unit ball and (S_n) its boundary sphere, for (n ge 1).
Let (V_alpha) be the normalized weighted volume on (B_n), with density proportional
to ((1-|z|^2)^alpha), and let (sigma) be normalized surface measure on (S_n).
Use the paper's strict approach region
(Gamma(zeta)={zin B_n:|1-langle z,zetaangle|<1-|z|^2}).
Write (ho(z)=mu(D(z,r))/V_alpha(D(z,r))), with (D(z,r)) the Bergman ball.
The operator (A_{mu,s}f) is the (1/s) power of the integral of
(|f(z)|^s/(1-|z|)^n) over (Gamma(zeta)) against (mu).

For every (alpha>-1), positive (r,s,p,q), and positive Borel measure (mu),
the operator from (A^p_alpha) to (L^q(sigma)) is bounded exactly under the
following criterion in each range:

* (ple s, ple q): (ho(z)/(1-|z|)^{(n+1+alpha)(s-p)/p+n(q-s)/q})
  is uniformly bounded on (B_n).
* (s<ple q): (ho^{p/(p-s)}dV_alpha) is a
  (p(q-s)/(q(p-s)))-Carleson measure.
* (max(s,q)<p): the integral of (ho^{p/(p-s)}/(1-|z|)^n) over
  (Gamma(zeta)) against (V_alpha) belongs to (L^{q(p-s)/(s(p-q))}(sigma)).
* (q<ple s): the supremum over (Gamma(zeta)) of
  (ho(z)(1-|z|)^{(alpha+1)(s-p)/p}) belongs to (L^{pq/(s(p-q))}(sigma)).

The measure on the ball is represented by a Borel measure on the ambient space, used
only on subsets of the ball. The claim quantifies over positive Borel measures as
stated in the source, with no local finiteness hypothesis.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal InnerProductSpace

namespace OMA.S_arxiv_2103_02890

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

def ball (n : ℕ) : Set (Space n) := Metric.ball 0 1

abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

noncomputable def normalize {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure X :=
  (μ Set.univ)⁻¹ • μ

noncomputable def weightedVolume (n : ℕ) (α : ℝ) : Measure (Space n) :=
  normalize ((volume.restrict (ball n)).withDensity fun z =>
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α))

noncomputable def surface (n : ℕ) : Measure (Sphere n) :=
  normalize ((volume : Measure (Space n)).toSphere)

def approach {n : ℕ} (ζ : Sphere n) : Set (Space n) :=
  {z | z ∈ ball n ∧ ‖1 - ⟪z, (ζ : Space n)⟫_ℂ‖ < 1 - ‖z‖ ^ 2}

-- The pseudohyperbolic radius is the hyperbolic tangent of the Bergman radius
-- in the normalization where the Bergman distance is arctanh of that pseudodistance.
noncomputable def bergmanBall {n : ℕ} (a : Space n) (r : ℝ) : Set (Space n) :=
  {z | z ∈ ball n ∧
    Real.sqrt (1 - ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) <
      Real.tanh r}

noncomputable def rho {n : ℕ} (α : ℝ) (μ : Measure (Space n)) (r : ℝ)
    (z : Space n) : ℝ≥0∞ :=
  μ (bergmanBall z r) / weightedVolume n α (bergmanBall z r)

noncomputable def pIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, f x ^ p ∂μ

def inLp {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ)
    (f : X → ℝ≥0∞) : Prop :=
  AEMeasurable f μ ∧ pIntegral μ p f < ⊤

noncomputable def area {n : ℕ} (μ : Measure (Space n)) (s : ℝ)
    (f : Space n → ℂ) (ζ : Sphere n) : ℝ≥0∞ :=
  (∫⁻ z in approach ζ, ENNReal.ofReal ‖f z‖ ^ s / (ENNReal.ofReal (1 - ‖z‖)) ^ n ∂μ) ^
    (1 / s)

def areaBounded {n : ℕ} (α p q s : ℝ) (μ : Measure (Space n)) : Prop :=
  ∃ C : ℝ≥0, ∀ f : Space n → ℂ, DifferentiableOn ℂ f (ball n) →
    let N := pIntegral (weightedVolume n α) p (fun z => ENNReal.ofReal ‖f z‖)
    N < ⊤ →
    inLp (surface n) q (area μ s f) ∧
      pIntegral (surface n) q (area μ s f) ^ (1 / q) ≤ (C : ℝ≥0∞) * N ^ (1 / p)

def carleson {n : ℕ} (b : ℝ) (ν : Measure (Space n)) : Prop :=
  ν (ball n) < ⊤ ∧ ∃ C : ℝ≥0, ∀ (ζ : Sphere n) (δ : ℝ), 0 < δ →
    ν {z | z ∈ ball n ∧ ‖1 - ⟪z, (ζ : Space n)⟫_ℂ‖ < δ} ≤
      (C : ℝ≥0∞) * (ENNReal.ofReal δ) ^ ((n : ℝ) * b)

theorem main :
    ∀ (n : ℕ) (α r s p q : ℝ) (μ : Measure (Space n)),
    0 < n → -1 < α → 0 < r → 0 < s → 0 < p → 0 < q →
    let ρ := rho α μ r
    let B := areaBounded α p q s μ
    ((p ≤ s → p ≤ q → (B ↔
      ∃ C : ℝ≥0, ∀ z ∈ ball n,
        ρ z / (ENNReal.ofReal (1 - ‖z‖)) ^
          ((((n : ℝ) + 1 + α) * (s - p)) / p + (n : ℝ) * (q - s) / q) ≤ C)) ∧
     (s < p → p ≤ q → (B ↔
      carleson (p * (q - s) / (q * (p - s)))
        ((weightedVolume n α).withDensity fun z => ρ z ^ (p / (p - s))))) ∧
     (s < p → q < p → (B ↔
      inLp (surface n) (q * (p - s) / (s * (p - q))) fun ζ =>
        ∫⁻ z in approach ζ, ρ z ^ (p / (p - s)) / (ENNReal.ofReal (1 - ‖z‖)) ^ n
          ∂(weightedVolume n α))) ∧
     (q < p → p ≤ s → (B ↔
      inLp (surface n) (p * q / (s * (p - q))) fun ζ =>
        ⨆ z : approach ζ, ρ z * (ENNReal.ofReal (1 - ‖(z : Space n)‖)) ^
          ((α + 1) * (s - p) / p))))
    := by sorry

end OMA.S_arxiv_2103_02890
