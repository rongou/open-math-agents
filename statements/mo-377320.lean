import Mathlib

/-!
# Boundary Sobolev regularity for a harmonic Robin solution

MathOverflow question by kaithkolesidou, https://mathoverflow.net/questions/377320

If the non-tangential maximal function of the gradient of a harmonic Robin solution
is in boundary Lᵖ, does the non-tangential boundary trace of the solution belong to
W^{1,p} of the boundary?

The question points to the attached paper and reproduces (1.2)–(1.4) from Lanzani
and Shen, https://doi.org/10.1081/PDE-120028845. An archived copy of the
linked PDF is at
https://web.archive.org/web/20210506192930id_/http://www.ms.uky.edu/~shenz/s30.pdf.
The sentence leading to (1.2)
specifies 1 < p ≤ 2 and refers to (1.7)–(1.8) for the coefficient assumptions.
Theorem 4.3, cited just after (1.2), specifies a bounded Lipschitz domain in
ℝⁿ with n ≥ 3 and connected boundary. Here d = n − 1. The paper's standing
condition (1.6) is that the coefficient is nonnegative and nonzero as an
almost-everywhere class. Its sentence preceding (1.5) specifies surface measure
and almost-everywhere non-tangential boundary relations. We use restricted
d-dimensional Hausdorff measure for surface measure. In (1.5) the outward unit
normal is taken at the boundary point and held fixed in the interior limit.
The cone uses the strict inequality and factor 2 in (1.4), and the supremum
in (1.3) is taken in the extended nonnegative reals, with empty supremum zero.

Local charts express the Lipschitz-domain convention in Theorem 4.3 using
orthonormal coordinates with the interior above the graph. A scalar Lipschitz
graph can be extended to the full coordinate space. The question's
W^{1,p}(∂Ω) means surface Lᵖ membership and locally Lᵖ first weak derivatives
in those graph coordinates, as in the paper's definition of Lᵖ₁ at the start of
Section 2. Smaller coordinate balls suffice by locality and compactness of
the boundary. Values of the ambient functions away from their stated domains
play no role.

Not stated here: Explanations of terminology and reference recommendations, which
are expository requests. The central claim is the implication about W^{1,p}.

Controls run: On the unit ball in ℝ³, sampled radial approaches for a constant
and for u(x) = x₁. Compared the cone condition against distance to the sphere,
the gradient norms against the maximal values 0 and 1, and the Robin expression
for b = 1 against the boundary data 1 and 2q₁, respectively. Compared finite
differences of the two traces in an upper hemisphere graph chart against
their coordinate derivatives (0, 0) and (1, 0). Checked the chart
normal sign on a tilted plane against its defining affine equation.
-/

namespace OMA.S_mo_377320

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Append the vertical coordinate to Euclidean graph coordinates. -/
noncomputable def withHeight {d : ℕ} (z : E d) (t : ℝ) : E (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => z i) t)

/-- A graph description of the domain in a cylinder centered at a boundary point. -/
structure BoundaryChart {d : ℕ} (Ω : Set (E (d + 1))) (q : E (d + 1)) where
  axes : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1)
  radius : ℝ
  height : ℝ
  radius_pos : 0 < radius
  height_pos : 0 < height
  graph : E d → ℝ
  graph_zero : graph 0 = 0
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K graph
  graph_inside : ∀ z ∈ Metric.ball 0 radius, graph z ∈ Ioo (-height) height
  domain_above : ∀ z ∈ Metric.ball 0 radius, ∀ t ∈ Ioo (-height) height,
    q + axes (withHeight z t) ∈ Ω ↔ graph z < t

def IsBoundedLipschitzDomain {d : ℕ} (Ω : Set (E (d + 1))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ q ∈ frontier Ω, Nonempty (BoundaryChart Ω q)

noncomputable def surfaceMeasure {d : ℕ} (Ω : Set (E (d + 1))) :
    Measure (E (d + 1)) :=
  (Measure.hausdorffMeasure (d : ℝ)).restrict (frontier Ω)

def approachRegion {d : ℕ} (Ω : Set (E (d + 1))) (q : E (d + 1)) :
    Set (E (d + 1)) :=
  {x ∈ Ω | dist x q < 2 * Metric.infDist x (frontier Ω)}

noncomputable def gradientMaximal {d : ℕ} (Ω : Set (E (d + 1)))
    (u : E (d + 1) → ℝ) (q : E (d + 1)) : ℝ≥0∞ :=
  ⨆ x : approachRegion Ω q, ENNReal.ofReal ‖gradient u (x : E (d + 1))‖

def IsOutwardUnitNormal {d : ℕ} (Ω : Set (E (d + 1)))
    (q normal : E (d + 1)) : Prop :=
  ∃ chart : BoundaryChart Ω q,
    DifferentiableAt ℝ chart.graph 0 ∧
      let v := withHeight (gradient chart.graph 0) (-1)
      normal = chart.axes (‖v‖⁻¹ • v)

def RobinCoefficient {d : ℕ} (Ω : Set (E (d + 1))) (p : ℝ)
    (b : E (d + 1) → ℝ) : Prop :=
  let σ := surfaceMeasure Ω
  (∀ᵐ q ∂σ, 0 ≤ b q) ∧ ¬ (b =ᵐ[σ] 0) ∧
    if d = 2 ∧ p = 2 then
      ∃ s : ℝ, 2 < s ∧ MemLp b (ENNReal.ofReal s) σ
    else
      MemLp b (d : ℝ≥0∞) σ

def SatisfiesRobin {d : ℕ} (Ω : Set (E (d + 1))) (u b f : E (d + 1) → ℝ) : Prop :=
  ∀ᵐ q ∂surfaceMeasure Ω, ∃ normal : E (d + 1),
    IsOutwardUnitNormal Ω q normal ∧
      Tendsto (fun x => inner ℝ (gradient u x) normal + b q * u x)
        (𝓝[approachRegion Ω q] q) (𝓝 (f q))

def WeakSobolevOn {d : ℕ} (p : ℝ) (D : Set (E d)) (v : E d → ℝ) : Prop :=
  let μ := (volume : Measure (E d)).restrict D
  MemLp v (ENNReal.ofReal p) μ ∧
    ∃ g : E d → E d, MemLp g (ENNReal.ofReal p) μ ∧
      ∀ (i : Fin d) (φ : E d → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        (∫ z, v z * (fderiv ℝ φ z) (EuclideanSpace.single i 1) ∂μ) =
          -(∫ z, g z i * φ z ∂μ)

def BoundarySobolev {d : ℕ} (Ω : Set (E (d + 1))) (p : ℝ)
    (v : E (d + 1) → ℝ) : Prop :=
  MemLp v (ENNReal.ofReal p) (surfaceMeasure Ω) ∧
    ∀ q ∈ frontier Ω, ∀ chart : BoundaryChart Ω q, ∀ r : ℝ,
      0 < r → r < chart.radius →
        WeakSobolevOn p (Metric.ball 0 r)
          (fun z => v (q + chart.axes (withHeight z (chart.graph z))))

theorem main :
    ∀ (d : ℕ) (Ω : Set (E (d + 1))) (p : ℝ) (u b f : E (d + 1) → ℝ),
      2 ≤ d → IsBoundedLipschitzDomain Ω → IsConnected (frontier Ω) →
      1 < p → p ≤ 2 → RobinCoefficient Ω p b →
      MemLp f (ENNReal.ofReal p) (surfaceMeasure Ω) →
      InnerProductSpace.HarmonicOnNhd u Ω → SatisfiesRobin Ω u b f →
      MemLp (gradientMaximal Ω u) (ENNReal.ofReal p) (surfaceMeasure Ω) →
      ∃ v : E (d + 1) → ℝ,
        (∀ᵐ q ∂surfaceMeasure Ω, Tendsto u (𝓝[approachRegion Ω q] q) (𝓝 (v q))) ∧
        BoundarySobolev Ω p v := by
  sorry

end OMA.S_mo_377320
