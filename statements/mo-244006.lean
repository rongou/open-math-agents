import Mathlib

/-!
# Boundary behavior for time-inhomogeneous one-dimensional Itô diffusions

The coefficient field, even when specified for all future times, does not
determine the behavior of a solution at an accessible boundary under the stated
hypotheses. On [0,1] take g(w)=(2-3 cos w+cos³ w)/4. Starting from the phase
of any interior point, fold a Brownian motion by g. Compare this motion with the
same process stopped upon its first visit to zero. The two drift and variance
functions are identical throughout the interval. At time one the ordinary
process is above zero almost surely. The stopped process has a positive atom at
zero. This difference distinguishes an absorbing lower boundary from one that
allows return to the interior after being hit. Both models can hit the boundary.

The proof checks the Gaussian transition semigroup and its generator on C²
tests, the first-hitting-time stopping rule, continuity of both processes and
the probability comparison. For the SDE interpretation use the usual Itô
formula for g applied to Brownian motion and the stopped stochastic integral
identity. Its drift is g''/2=b∘g and the square of its noise coefficient is
(g')²=a∘g. After the first hit, both stochastic characteristics of the stopped
path are zero, equal to b(0) and a(0). One may absorb the sign of the noise
coefficient into the Brownian driver for the usual nonnegative volatility.
A smooth translation l(t) gives both solutions the same moving interval
[l(t),l(t)+1], drift l'(t)+b(x-l(t)), and variance a(x-l(t)).
The result includes the general coordinate change for arbitrary differentiable
separated boundaries. Additional boundary conditions or hypotheses ensuring
uniqueness can restrict the possible behaviors.

Source: https://mathoverflow.net/questions/244006/boundary-behavior-for-ito-diffusions
Question by Mr. Jefferson's Ghost. For special time-inhomogeneous Feller
models see https://doi.org/10.1007/s10955-021-02777-3 .
Formalization by @jh005479-sudo.
-/

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace OMA.S_mo_244006

def profile (c : ℝ) : ℝ := (2 - 3*c + c^3)/4

def folded (w : ℝ) : ℝ := profile (cos w)

def driftC (c : ℝ) : ℝ := (9/8 : ℝ)*c*(1-c^2)

def varianceC (c : ℝ) : ℝ := (9/16 : ℝ)*(1-c^2)^3

def coordinate (x : ℝ) : ℝ := 2 * sin (arcsin (1-2*x)/3)

def drift (x : ℝ) : ℝ := driftC (coordinate x)

def variance (x : ℝ) : ℝ := varianceC (coordinate x)

def gaussianStep (f : ℝ → ℝ) (x e : ℝ) : ℝ :=
  ∫ z, f (x + e*z) ∂gaussianReal 0 1

def phase (x : ℝ) : ℝ := arccos (coordinate x)

def evolution (t : ℝ≥0) (x : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, f (folded (phase x+z)) ∂gaussianReal 0 t

def hitsBy (u : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := ∃ s ≤ t, u s = 0

def absorb (u : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact if hitsBy u t then 0 else u t

def beforeHit (u : ℝ≥0 → ℝ) (t : ℝ≥0) (v : ℝ) : ℝ := by
  classical
  exact if hitsBy u t then 0 else v

def firstZero (u : ℝ≥0 → ℝ) : WithTop ℝ≥0 := by
  classical
  exact if h : ∃ s, u s = 0 then ↑(sInf {s | u s = 0}) else ⊤

theorem main :
    (∀ {l w : ℝ → ℝ} {t x dl dw : ℝ}, HasDerivAt l dl t → HasDerivAt w dw t → w t ≠ 0 →
      HasDerivAt (fun u => (x-l u)/w u) (-(dl+((x-l t)/w t)*dw)/w t) t ∧
      HasDerivAt (fun z => (z-l t)/w t) (1/w t) x) ∧
    (∀ x l w dl dw b a ft fy fyy : ℝ, 0 < w →
      (ft - fy*(dl+((x-l)/w)*dw)/w) + b*(fy/w) + a/2*(fyy/w^2) =
        ft + ((b-dl-((x-l)/w)*dw)/w)*fy + (a/w^2)/2*fyy) ∧
    (Continuous drift ∧ Continuous variance ∧ drift 0=0 ∧ drift 1=0 ∧ variance 0=0 ∧ variance 1=0 ∧
      ∀ x ∈ Ioo (0:ℝ) 1, 0 < variance x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, folded (phase x)=x) ∧
    (∀ (x : ℝ) (s t : ℝ≥0) {f : ℝ → ℝ≥0∞}, Measurable f →
      evolution (s+t) x f = evolution s x (fun y => evolution t y f)) ∧
    (∀ (f d dd : ℝ → ℝ), (∀ y, HasDerivAt f (d y) y) → (∀ y, HasDerivAt d (dd y) y) →
      Continuous dd → ∀ w : ℝ,
      Tendsto (fun t : ℝ => ((∫ z, f (folded (w+z)) ∂gaussianReal 0 t.toNNReal)-f (folded w))/t)
        (𝓝[>] 0) (𝓝 (drift (folded w)*d (folded w)+variance (folded w)/2*dd (folded w)))) ∧
    (∀ w : ℝ, HasDerivAt folded ((3/4:ℝ)*(sin w)^3) w ∧
      HasDerivAt (fun z : ℝ => (3/4:ℝ)*(sin z)^3) (2 * drift (folded w)) w ∧
      ((3/4:ℝ)*(sin w)^3)^2 = variance (folded w)) ∧
    (∀ (b : ℝ≥0 → ℝ) (t : ℝ≥0), let u := fun s => folded (b s)
      drift (absorb u t) = beforeHit u t (drift (u t)) ∧
      variance (absorb u t) = (beforeHit u t ((3/4:ℝ)*(sin (b t))^3))^2) ∧
    (∀ (u : ℝ≥0 → ℝ), Continuous u → ∀ T, hitsBy u T →
      ∃ τ ≤ T, u τ = 0 ∧ (∀ t, hitsBy u t ↔ τ ≤ t) ∧ (∀ t, absorb u t = u (min t τ))) ∧
    (∀ {Ω : Type} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ),
      Adapted F X → (∀ ω, Continuous (fun s => X s ω)) →
      IsStoppingTime F (fun ω => firstZero (fun s => X s ω))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → ∀ x ∈ Ioo (0:ℝ) 1, ∀ (l : ℝ≥0 → ℝ),
        let u := fun ω t => folded (phase x+B t ω)
        (∀ᵐ ω ∂P, l 0 + absorb (u ω) 0 = l 0 + x ∧ l 0 + u ω 0 = l 0 + x) ∧
        (∀ᵐ ω ∂P, l 1 < l 1 + u ω 1) ∧
        0 < P {ω | l 1 + absorb (u ω) 1 = l 1} ∧
        (Continuous l → ∀ᵐ ω ∂P,
          Continuous (fun t => l t + absorb (u ω) t) ∧ Continuous (fun t => l t + u ω t))) := by
  sorry

end OMA.S_mo_244006
