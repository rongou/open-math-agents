import Mathlib

namespace OMA.S_mo_311936

open Set MeasureTheory
open scoped BigOperators ENNReal Manifold ContDiff

abbrev Coordinates (m : ℕ) := Fin m → ℂ

abbrev ProjectiveSpace (n : ℕ) := Projectivization ℂ (Coordinates (n + 1))

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coordinates m) X]

def chartPart (x : X) (V : Set X) : Set (Coordinates m) :=
  (chartAt (Coordinates m) x).target ∩ (chartAt (Coordinates m) x).symm ⁻¹' V

def IsAnalyticOfCodimTwo (V : Set X) : Prop :=
  IsClosed V ∧ ∀ x : X,
    let A := chartPart x V
    (A = ∅ ∨ (2 ≤ m ∧ dimH A ≤ (2 * (m - 2) : ℕ))) ∧
    ∀ z ∈ (chartAt (Coordinates m) x).target,
      ∃ U : Set (Coordinates m), IsOpen U ∧ z ∈ U ∧
        U ⊆ (chartAt (Coordinates m) x).target ∧
        ∃ k : ℕ, ∃ g : Coordinates m → Coordinates k,
          AnalyticOnNhd ℂ g U ∧ U ∩ A = {w ∈ U | g w = 0}

def hermitianValue (G : Matrix (Fin m) (Fin m) ℂ) (v w : Coordinates m) : ℂ :=
  ∑ i, ∑ j, star (v i) * G i j * w j

def formValue (G : Matrix (Fin m) (Fin m) ℂ) (v w : Coordinates m) : ℝ :=
  (hermitianValue G v w).im

def IsKahlerMetric (G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ (x : X) (i j : Fin m),
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun z => G x z i j) (chartAt (Coordinates m) x).target) ∧
  (∀ (x : X) z, z ∈ (chartAt (Coordinates m) x).target →
    (G x z).conjTranspose = G x z ∧
    ∀ v : Coordinates m, v ≠ 0 → 0 < (hermitianValue (G x z) v v).re) ∧
  (∀ (x y p : X), p ∈ (chartAt (Coordinates m) x).source →
    p ∈ (chartAt (Coordinates m) y).source →
    let e := chartAt (Coordinates m) x
    let ey := chartAt (Coordinates m) y
    let D := fderiv ℂ (ey ∘ e.symm) (e p)
    ∀ v w, hermitianValue (G x (e p)) v w =
      hermitianValue (G y (ey p)) (D v) (D w)) ∧
  ∀ (x : X) z, z ∈ (chartAt (Coordinates m) x).target → ∀ (u v w : Coordinates m),
    fderiv ℝ (fun a => formValue (G x a) v w) z u +
    fderiv ℝ (fun a => formValue (G x a) w u) z v +
    fderiv ℝ (fun a => formValue (G x a) u v) z w = 0

def IsKahlerVolume [MeasurableSpace X]
    (G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ) (μ : Measure X) : Prop :=
  ∀ x : X,
    let e := chartAt (Coordinates m) x
    Measure.map e (μ.restrict e.source) =
      (volume.restrict e.target).withDensity
        (fun z => ENNReal.ofReal ((m.factorial : ℝ) * (G x z).det.re))

def IsLocalLift (V : Set X) (f : X → ProjectiveSpace n) (x : X)
    (z : Coordinates m) (s : Coordinates m → Coordinates (n + 1)) : Prop :=
  ∃ U : Set (Coordinates m), IsOpen U ∧ z ∈ U ∧ U ⊆ chartPart x Vᶜ ∧
    AnalyticOnNhd ℂ s U ∧
    ∀ w ∈ U, ∃ h : s w ≠ 0,
      Projectivization.mk ℂ (s w) h = f ((chartAt (Coordinates m) x).symm w)

def IsHolomorphicOff (V : Set X) (f : X → ProjectiveSpace n) : Prop :=
  ∀ x : X, ∀ z ∈ chartPart (m := m) x Vᶜ, ∃ s, IsLocalLift V f x z s

def standardHermitian {k : ℕ} (v w : Coordinates k) : ℂ :=
  ∑ i, star (v i) * w i

noncomputable def fubiniStudyPullback (s : Coordinates m → Coordinates (n + 1))
    (z : Coordinates m) : Matrix (Fin m) (Fin m) ℂ :=
  let a := s z
  let b := standardHermitian a a
  let ds := fderiv ℂ s z
  let D := fun i : Fin m => ds (Pi.single i 1)
  fun i j => standardHermitian (D i) (D j) / b -
    standardHermitian (D i) a * standardHermitian a (D j) / b ^ 2

noncomputable def mixedDensity (V : Set X) (f : X → ProjectiveSpace n)
    (hf : IsHolomorphicOff (m := m) V f)
    (G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ) (x : X) : ℝ≥0∞ := by
  classical
  let z := chartAt (Coordinates m) x x
  exact if hz : z ∈ chartPart x Vᶜ then
    let s := Classical.choose (hf x z hz)
    ENNReal.ofReal (((G x z)⁻¹ * fubiniStudyPullback s z).trace.re / (m : ℝ))
  else 0

/--
Source https://mathoverflow.net/questions/311936, asked by ben.

For a compact complex manifold with Kähler form ω and a holomorphic map to
complex projective space away from a closed analytic subvariety V of complex
codimension at least two, the integral of the pullback of the Fubini–Study
form wedged with ω^(m−1) is finite. Integrating its zero extension over the
manifold gives the same result as integrating over the complement of V.

The question defines rational maps as holomorphic maps off such a subvariety.
Values assigned on V are immaterial. Complex codimension is encoded by the
real Hausdorff dimension bound in complex charts, with the empty set allowed
in every dimension. The notation X^m gives the complex dimension m, taken
positive as in the displayed power ω^(m−1) in the question. The asker
acknowledges the degree issue in the comments. The power ω^(m−1) comes from
the displayed energy identity and reduces to ω in the surface case.

The question specifies the Fubini–Study form without a scale. The chosen
normalization is Euclidean at the origin of the standard affine chart.
Local nonvanishing holomorphic homogeneous lifts describe holomorphicity
on this chart domain and supply the Fubini–Study pullback matrix.
In coordinates the Kähler form is the imaginary part of the Hermitian
metric. Its power ω^m has Lebesgue density m! det G. The mixed form divided
by ω^m is the trace of G⁻¹ times the pullback matrix divided by m.

Numerical controls used the map [1:z₁] with a constant diagonal source
metric in dimensions 1, 2 and 3. The density times the volume coefficient
agreed with the direct wedge coefficient and was unchanged by rescaling
the lift by z₁ at z₁ = 1 + 2i. For [z₁:z₂] on the punctured flat surface,
the computed pullback trace agreed with 1/(|z₁|² + |z₂|²), whose radial
integral over the unit ball in ℂ² is π².

For related graph-volume formulas, see Lemma 8.1 of Neji,
https://arxiv.org/abs/2611.18954.

Not stated here: the reference request and the proposed Sobolev regularity
and energy identity, since this statement addresses the integral question.
-/
theorem main :
    ∀ [T2Space X] [SecondCountableTopology X] [CompactSpace X]
      [IsManifold 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) X] [MeasurableSpace X] [BorelSpace X]
      (hm : 0 < m) (V : Set X) (hV : IsAnalyticOfCodimTwo (m := m) V)
      (f : X → ProjectiveSpace n) (hf : IsHolomorphicOff (m := m) V f)
      (G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ) (hG : IsKahlerMetric G)
      (μ : Measure X) (hμ : IsKahlerVolume G μ),
      (∫⁻ x, mixedDensity V f hf G x ∂μ) =
        (∫⁻ x in Vᶜ, mixedDensity V f hf G x ∂μ) ∧
      (∫⁻ x in Vᶜ, mixedDensity V f hf G x ∂μ) < ⊤ := by
  sorry

end OMA.S_mo_311936
