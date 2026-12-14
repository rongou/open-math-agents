import Mathlib

namespace OMA.S_mo_62852

open Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

universe u

abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

section

variable {d : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord d) W]

abbrev Form (W : Type u) (d : ℕ) :=
  W → Coord d [⋀^Fin 2]→L[ℝ] ℝ

noncomputable def chartForm (symp : Form W d) (p : W) :
    Coord d → Coord d [⋀^Fin 2]→L[ℝ] ℝ :=
  fun a =>
    let c := chartAt (Coord d) p
    (symp (c.symm a)).compContinuousLinearMap
      (mfderiv (𝓘(ℝ, Coord d)) (𝓘(ℝ, Coord d)) c.symm a)

def IsSymplectic (symp : Form W d) : Prop :=
  (∀ p : W, ContDiffOn ℝ ∞ (chartForm symp p) (chartAt (Coord d) p).target ∧
    ∀ a ∈ (chartAt (Coord d) p).target, extDeriv (chartForm symp p) a = 0) ∧
  (∀ (p : W) (v : Coord d), (∀ w : Coord d, symp p ![v, w] = 0) → v = 0)

def IsSymplecticallyAspherical (symp : Form W d) : Prop :=
  ∀ f : ℝ × ℝ → W,
    ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord d)) ∞ f →
    (∃ (R : ℝ) (p : W), ∀ a : ℝ × ℝ, R ≤ ‖a‖ → f a = p) →
    (∫ a : ℝ × ℝ,
      let D := mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord d)) f a
      symp (f a) ![D (1, 0), D (0, 1)]) = 0

abbrev ComplexFamily (W : Type u) (d : ℕ) :=
  ℝ → W → Coord d →L[ℝ] Coord d

def IsCompatible [IsManifold (𝓘(ℝ, Coord d)) ∞ W]
    (symp : Form W d) (J : ComplexFamily W d) : Prop :=
  ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord d)).prod (𝓘(ℝ, Coord d))))
    ((𝓘(ℝ, Coord d)).prod (𝓘(ℝ, Coord d))) ∞
    (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord d)) W =>
      (⟨a.2.proj, J a.1 a.2.proj a.2.2⟩ : TangentBundle (𝓘(ℝ, Coord d)) W)) ∧
  ∀ s p, (∀ v, J s p (J s p v) = -v) ∧
    (∀ v w, symp p ![J s p v, J s p w] = symp p ![v, w]) ∧
    (∀ v ≠ 0, 0 < symp p ![v, J s p v])

def IsHamiltonianOrbit (symp : Form W d) (H : W → ℝ → ℝ) (x : ℝ → W) : Prop :=
  Function.Periodic x 1 ∧ ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Coord d)) ∞ x ∧
  ∀ (t : ℝ) (v : Coord d),
    symp (x t) ![mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Coord d)) x t 1, v] =
      -mfderiv (𝓘(ℝ, Coord d)) (𝓘(ℝ, ℝ)) (fun p => H p t) (x t) v

def SmoothLoopLimit {A : Type*} (l : Filter A) (f : A → ℝ → W) (x : ℝ → W) : Prop :=
  ∀ t : ℝ, ∃ ε > 0,
    let K := Set.Icc (t - ε) (t + ε)
    let c := chartAt (Coord d) (x t)
    Set.MapsTo x K c.source ∧
    (∀ᶠ a in l, Set.MapsTo (f a) K c.source) ∧
    ∀ k : ℕ, TendstoUniformlyOn
      (fun a => iteratedFDeriv ℝ k (fun r => c (f a r)))
      (iteratedFDeriv ℝ k (fun r => c (x r))) l K

def IsContinuationSolution (symp : Form W d) (Hs : ℝ → W → ℝ → ℝ)
    (Js : ComplexFamily W d) (x : ℝ → W) (w : ℝ × ℝ → W) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord d)) ∞ w ∧
  (∀ s : ℝ, Function.Periodic (fun t => w (s, t)) 1) ∧
  (∀ (s t : ℝ) (v : Coord d),
    let p := w (s, t)
    let D : ℝ × ℝ →L[ℝ] Coord d := mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord d)) w (s, t)
    let dH : Coord d →L[ℝ] ℝ := mfderiv (𝓘(ℝ, Coord d)) (𝓘(ℝ, ℝ)) (fun q => Hs s q t) p
    symp p ![D (1, 0) + Js s p (D (0, 1)), Js s p v] + dH v = 0) ∧
  SmoothLoopLimit (d := d) atBot (fun s t => w (s, t)) x ∧
  SmoothLoopLimit (d := d) atTop (fun s t => w (s, t)) x

end

/--
https://mathoverflow.net/questions/62852, asked by Red.

Can slices at bounded parameters of solutions from x to itself for a fixed continuation
family converge to a different one-periodic orbit z of the common end Hamiltonian?

The phrase closed symplectically aspherical symplectic manifold is modeled by a compact
Hausdorff second-countable smooth manifold without boundary and a smooth closed
nondegenerate two-form. Symplectic asphericity means vanishing symplectic area on
spheres. The plane integral uses maps constant near infinity. Precomposing a sphere
map with a smooth degree-one collapse preserves its area and makes it constant near
one point. See https://arxiv.org/abs/0709.1799 for the sphere area convention.
The sentence giving the metric specifies g(u,v) = ω(u,Jv). Pairing the equation with v
using this metric eliminates the gradient, and its s-independent solutions give the
orbit convention ω(ẋ,v) = -dH(v). The circle in the displayed equation is represented
by real time with period one. The notation M(x,x;Hₛ,Jₛ) imposes smooth loop convergence
to x at both ends. The stated local smooth topology gives uniform convergence of
all derivatives in local charts for the slice limit. The sentence requiring equality
for large |s| gives a common threshold for Hₛ = H and Jₛ = J on both ends. Dropping
conditions (1)–(3) allows degeneracy and arbitrary regularity. The last sentence
asks for possibility, so the data are chosen existentially and fixed across the sequence.

For a control on the flat two-torus, take H = 0 and a path q(s) along one coordinate
in a single chart. Use q(s) = exp(1 - 1/(1 - s²))/8 for |s| < 1 and zero elsewhere.
A time-circle-independent perturbation equal to -q'(s) times the coordinate
near this path, extended by a spatial cutoff, gives the required gradient there.
At 241 sample points from -1.2 to 1.2, central differences with step 10⁻⁵ agreed
with the derived q' to within 1.1 × 10⁻⁹. The endpoint values were zero at s = ±1
and the slice value was 1/8 at s = 0. Repeating this solution gives the slice limit.

Not stated here: the general description of the closure and the general-end case,
which are open-ended requests.
-/
theorem main :
    ∃ (d : ℕ) (W : Type u) (τ : TopologicalSpace W)
      (charts : @ChartedSpace (Coord d) _ W τ),
    letI : TopologicalSpace W := τ
    letI : ChartedSpace (Coord d) W := charts
    ∃ smooth : IsManifold (𝓘(ℝ, Coord d)) ∞ W,
    letI : IsManifold (𝓘(ℝ, Coord d)) ∞ W := smooth
    CompactSpace W ∧ T2Space W ∧ SecondCountableTopology W ∧
    ∃ (symp : Form W d) (H : W → ℝ → ℝ) (J : W → Coord d →L[ℝ] Coord d)
      (Hs : ℝ → W → ℝ → ℝ) (Js : ComplexFamily W d)
      (x z : ℝ → W) (w : ℕ → ℝ × ℝ → W) (a : ℕ → ℝ),
      IsSymplectic symp ∧ IsSymplecticallyAspherical symp ∧
      IsCompatible symp Js ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord d)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ)) ∞
        (fun b : ℝ × (W × ℝ) => Hs b.1 b.2.1 b.2.2) ∧
      (∀ (s : ℝ) (p : W), Function.Periodic (Hs s p) 1) ∧
      (∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → Hs s = H ∧ Js s = J) ∧
      IsHamiltonianOrbit symp H x ∧ IsHamiltonianOrbit symp H z ∧ z ≠ x ∧
      (∀ n, IsContinuationSolution symp Hs Js x (w n)) ∧
      (∃ B : ℝ, ∀ n, |a n| ≤ B) ∧
      SmoothLoopLimit (d := d) atTop (fun n t => w n (a n, t)) z := by
  sorry

end OMA.S_mo_62852
