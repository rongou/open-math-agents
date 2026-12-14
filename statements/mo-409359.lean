import Mathlib

/-!
# Joint law of Brownian integrals with reciprocal weights

GJC20 asks for the joint law of the terminal integral with weight 1/a
and the running maximum of the integral with weight a, driven by one
Brownian motion. Time is normalized to the unit interval, with physical
horizon T. The first assertion identifies the integration-by-parts
path with its left-endpoint stochastic sums, uniformly at the grid
points. The second determines the joint law on all bounded continuous
tests by finite integrals over independent centered Gaussian increments
of variance T/n.

The third gives the exponential expectation as exp(V/2) times a single
standard Brownian boundary probability. The clock at u is the integral
of a squared up to physical time T*u. The barrier there is z+T*u.
The last assertion computes the expectation by finite Gaussian integrals
and two ordered limits. The continuous threshold approximations include
the strict inequality at any z. The formula applies at T=0 as well.

Source: https://mathoverflow.net/questions/409359
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped unitInterval Topology BigOperators NNReal ENNReal BoundedContinuousFunction Classical
noncomputable section
namespace OMA.S_mo_409359

abbrev Path := C(unitInterval, ℝ)

def clip (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

def primitive (v : Path) : Path where
  toFun u := ∫ x in (0:ℝ)..u, v (clip x)
  continuous_toFun := by
    have h : Continuous (fun x : ℝ => v (clip x)) := v.continuous.comp (continuous_projIcc (h:=zero_le_one))
    exact (intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) 0).comp continuous_subtype_val

def transform (f d w : Path) : Path :=
  f*w - ContinuousMap.const _ (f 0*w 0) - primitive (d*w)

def peak (w : Path) : ℝ := sSup (range w)

def time (N i : ℕ) : ℝ := (i:ℝ)/N

def node (N i : ℕ) : unitInterval := clip (time N i)

def leftGain (f w : Path) (N j : ℕ) : ℝ := ∑ i ∈ Finset.range j,
  f (node N i)*(w (node N (i+1))-w (node N i))

def running (f : Path) {N : ℕ} (x : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, if hi : i < N then f (node N (i+1)) * x ⟨i, hi⟩ else 0

def maximum {N : ℕ} (u : Fin (N+1) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty u

def finitePair (g f : Path) (N : ℕ) (x : Fin N → ℝ) : ℝ × ℝ :=
  (running g x N, maximum (fun j : Fin (N+1) => running f x j))

def noises (T : ℝ≥0) (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 (T/N))

def sample {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : Path :=
  if h : Continuous (fun t => B t ω) then
    ⟨fun u => B (T * unitInterval.toNNReal u) ω,
      h.comp (continuous_const.mul unitInterval.toNNReal_continuous)⟩ else 0

def observables (g dg f df w : Path) : ℝ × ℝ := (transform g dg w 1,peak (transform f df w))

def varianceLimit (T : ℝ≥0) (g : Path) : ℝ :=
  (T:ℝ) * ∫ t in (0:ℝ)..1, (g (clip t))^2

def ramp (k : ℕ) (z y : ℝ) := min 1 ((k:ℝ)*max (z-y) 0)

def barrierGrid (T : ℝ≥0) (f : Path) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  maximum (fun j : Fin (n+1) => running f x j - (j.val:ℝ)*((T:ℝ)/n))

def weightedValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : Ω → ℝ×ℝ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, if (Q ω).2 < z then ENNReal.ofReal (Real.exp (-(Q ω).1)) else 0 ∂P

def barrierIntegral (T : ℝ≥0) (f : Path) (z : ℝ) (k n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ramp k z (barrierGrid T f n x)) ∂noises T n

def clockTime (T : ℝ≥0) (f : Path) (u : unitInterval) : ℝ≥0 :=
  ⟨(T:ℝ)*primitive (f*f) u, mul_nonneg T.2
    (intervalIntegral.integral_nonneg_of_forall u.2.1 (fun x => mul_self_nonneg _))⟩

def window (T : ℝ≥0) (a : C(ℝ,ℝ)) : Path :=
  ⟨fun u => a ((T:ℝ)*(u:ℝ)),a.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

def derivativeWindow (T : ℝ≥0) (da : C(ℝ,ℝ)) : Path := ContinuousMap.const _ (T:ℝ)*window T da

def reciprocal (f : Path) (hf : ∀ u,f u≠0) : Path :=
  ⟨fun u => (f u)⁻¹,f.continuous.inv₀ hf⟩

def reciprocalDerivative (f df : Path) (hf : ∀ u,f u≠0) : Path :=
  -df * (reciprocal f hf)^2

theorem main :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (a da : C(ℝ,ℝ))
    (hs : ∀ u : unitInterval, HasDerivAt a (da ((T:ℝ)*(u:ℝ))) ((T:ℝ)*(u:ℝ)))
    (ha : ∀ u : unitInterval, 1≤a ((T:ℝ)*(u:ℝ)) ∧ a ((T:ℝ)*(u:ℝ))≤2),
    let f := window T a
    let df := derivativeWindow T da
    let hp : ∀ u,f u ≠ 0 := fun u => ne_of_gt (zero_lt_one.trans_le (ha u).1)
    let g := reciprocal f hp
    let dg := reciprocalDerivative f df hp
    (∀ (w : Path) (ε : ℝ), 0<ε → ∀ᶠ n : ℕ in atTop, ∀ j≤n,
      |leftGain g w n j - transform g dg w (node n j)| < ε ∧
      |leftGain f w n j - transform f df w (node n j)| < ε) ∧
    (∀ φ : (ℝ×ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ x,φ (finitePair g f n x) ∂noises T n) atTop
      (𝓝 (∫ ω,φ (observables g dg f df (sample B T ω)) ∂P))) ∧
    (∀ z : ℝ, (∫ ω, if peak (transform f df (sample B T ω)) < z
      then Real.exp (-(transform g dg (sample B T ω) 1)) else 0 ∂P) =
      Real.exp (varianceLimit T g/2) * (P {ω | ∀ u : unitInterval,
        B (clockTime T f u) ω < z+(T:ℝ)*(u:ℝ)}).toReal) ∧
    (∀ z : ℝ, ∃ b : ℕ → ℝ≥0∞, (∀ k,Tendsto (barrierIntegral T f z k) atTop (𝓝 (b k))) ∧
      Tendsto (fun k => ENNReal.ofReal (Real.exp (varianceLimit T g/2))*b k) atTop
      (𝓝 (weightedValue P (fun ω => observables g dg f df (sample B T ω)) z))) := by
  sorry

end OMA.S_mo_409359
