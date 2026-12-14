import Mathlib

open Set Metric Filter
open scoped Topology

namespace OMA.S_mo_429848

noncomputable section

/-!
# A projective cone obstructs moving graphs away from the singular locus

Source: https://mathoverflow.net/questions/429848

Use the affine line as the source. The target is the projective cone over the
quadratic Veronese embedding of projective space. Its homogeneous coordinates
are a scalar and a symmetric matrix, and its equations are symmetry and the
vanishing of the two-by-two minors. The projectivization carries the quotient
topology of the nonzero complex vectors.

The source is the smooth affine line and its compactification is the
projective line. The homogeneous equations give a projective variety.
The surjective polynomial parametrization in the theorem comes from the
irreducible open subset of affine space where the coordinates are not
all zero. The diagonal charts are affine spaces of dimension n.
They cover the complement of the vertex, which has no local holomorphic
retraction in its scalar chart. This gives singular codimension n. The
test morphism has a global polynomial lift and meets the singular locus
only at the origin, a divisor on the affine line. In this dimension the
moving condition requires avoidance on the affine source.

For the Chow question, the coefficient projective space of bidegree (d,d)
forms gives the fixed-degree Chow topology for curves in the Segre
embedding. The theorem proves closed incidence, concentration of supports
over the closed unit disk, and impossibility of moving graph cycles.
-/

abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ
abbrev Coord (n : ℕ) := Option (Fin n × Fin n)
abbrev Vec (n : ℕ) := Coord n → ℂ
abbrev CoordProj (ι : Type*) := Projectivization ℂ (ι → ℂ)
abbrev Proj (n : ℕ) := CoordProj (Coord n)

def entry {n : ℕ} (v : Vec n) (i j : Fin n) : ℂ := v (some (i, j))

def RankOneSym {n : ℕ} (A : Mat n) : Prop :=
  (∀ i j, A i j = A j i) ∧
  (∀ i j k l, A i k * A j l = A i l * A j k)

def ConeVector {n : ℕ} (v : Vec n) : Prop := RankOneSym (entry v)

instance {ι : Type*} : TopologicalSpace (CoordProj ι) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

noncomputable def ratio {ι : Type*} (a b : ι) : CoordProj ι → ℂ :=
  Projectivization.lift (fun v => v.val a / v.val b) (by
    intro v w c h
    have hc : c ≠ 0 := by
      intro hc
      apply v.property
      simpa [hc] using h
    have ha := congrFun (h) a
    have hb := congrFun (h) b
    change v.val a = c * w.val a at ha
    change v.val b = c * w.val b at hb
    rw [ha, hb, mul_div_mul_left _ _ hc])

def Chart {ι : Type*} (a : ι) : Set (CoordProj ι) :=
  {p | ∃ (v : ι → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p ∧ v a ≠ 0}

def cone {n : ℕ} : Set (Proj n) :=
  {p | ∃ (v : Vec n) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p ∧ ConeVector v}

abbrev Y (n : ℕ) := {p : Proj n // p ∈ cone}

def homogeneous {n : ℕ} (z : ℂ) (A : Mat n) : Vec n
  | none => z
  | some (i, j) => A i j

def affineLift {n : ℕ} (A : Mat n) : {v : Vec n // v ≠ 0} :=
  ⟨homogeneous 1 A, fun h => one_ne_zero (congrFun h none)⟩

def affinePoint {n : ℕ} (A : Mat n) (hA : RankOneSym A) : Y n :=
  let v := affineLift A
  ⟨Projectivization.mk ℂ v.val v.property, ⟨v.val, v.property, rfl, hA⟩⟩

def axis {n : ℕ} (a : Fin n) (z : ℂ) : Mat n :=
  fun i j => if i = a ∧ j = a then z else 0

def axisMatrix {n : ℕ} (a : Fin n) (z : ℂ) : {A : Mat n // RankOneSym A} := by
  refine ⟨axis a z, ?_, ?_⟩
  · intro i j
    simp [axis, and_comm]
  · intro i j k l
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      by_cases hk : k = a <;> by_cases hl : l = a <;> simp [axis, hi, hj, hk, hl]

def vertex (n : ℕ) : Y n := affinePoint 0 ⟨by simp, by simp⟩

def ruling {n : ℕ} (a : Fin n) (z : ℂ) : Y n :=
  affinePoint (axisMatrix a z).val (axisMatrix a z).property

noncomputable def normalized {ι : Type*} (a : ι) (p : CoordProj ι) : ι → ℂ :=
  fun b => ratio b a p

def diagLift {n : ℕ} (k : Fin n) (z : ℂ) (b : {i : Fin n // i ≠ k} → ℂ) : Vec n :=
  let u (i : Fin n) := if h : i = k then 1 else b ⟨i, h⟩
  homogeneous z (fun i j => u i * u j)

def Velocity {n : ℕ} (A : Mat n) : Prop :=
  ∃ g : ℂ → Mat n, g 0 = 0 ∧ HasDerivAt g A 0 ∧
    ∀ᶠ z in 𝓝 0, RankOneSym (g z)

/-- Holomorphicity in the scalar affine chart is a necessary local condition
for a morphism of complex varieties. -/
def HolomorphicInScalarChart {n : ℕ} (f : ℂ → Y n) : Prop :=
  ∀ i j, DifferentiableOn ℂ (fun z => ratio (some (i, j)) none (f z).val)
    {z | (f z).val ∈ Chart none}

/-- A morphism to projective space given by polynomials without a common zero. -/
def HasPolynomialLift {n : ℕ} (f : ℂ → Y n) : Prop :=
  ∃ P : Coord n → Polynomial ℂ, ∀ z : ℂ,
    ∃ hv : (fun c => (P c).eval z) ≠ 0,
      Projectivization.mk ℂ (fun c => (P c).eval z) hv = (f z).val

/-- Every graph contained in this open neighborhood over the closed unit disk
meets the vertex if its scalar-chart coordinates are holomorphic. -/
def GraphNeighborhoodObstruction {n : ℕ} (f : C(ℂ, Y n)) : Prop :=
  ∃ U : Set (ℂ × Y n), IsOpen U ∧
    MapsTo (fun z => (z, f z)) (closedBall 0 1) U ∧
    ∀ g : C(ℂ, Y n), HolomorphicInScalarChart g →
      MapsTo (fun z => (z, g z)) (closedBall 0 1) U →
      ∃ z ∈ closedBall (0 : ℂ) 1, g z = vertex n

/-- The coordinate space of the Segre embedding of the compactified
source times the target projective space. -/
abbrev SegreCoord (n : ℕ) := Fin 2 × Coord n

abbrev Covector (n : ℕ) := SegreCoord n → ℂ

def segre {n : ℕ} (s t : ℂ) (v : Vec n) : Covector n :=
  fun i => (if i.1 = 0 then s else t) * v i.2

def pairing {n : ℕ} (l w : Covector n) : ℂ := ∑ i, l i * w i

/-- The monomials of degree d in one block of hyperplane coordinates. -/
abbrev DegreeMonomial (n d : ℕ) :=
  {e : SegreCoord n → Fin (d + 1) // ∑ i, (e i : ℕ) = d}

abbrev ChowIndex (n d : ℕ) := DegreeMonomial n d × DegreeMonomial n d

abbrev ChowCoords (n d : ℕ) := CoordProj (ChowIndex n d)

def chowEval {n d : ℕ} (F : ChowIndex n d → ℂ) (l r : Covector n) : ℂ :=
  ∑ e, F e * (∏ i, l i ^ (e.1.val i : ℕ)) * (∏ i, r i ^ (e.2.val i : ℕ))

/-- Chow form of a curve support, in the usual coordinates on the product
of the two dual projective spaces. Zero covectors are allowed in this
description of the affine cones over the dual projective spaces. -/
def IsChowForm {n d : ℕ} (F : ChowCoords n d)
    (S : Set (Covector n)) : Prop :=
  ∃ (v : ChowIndex n d → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = F ∧ ∀ l r,
      chowEval v l r = 0 ↔ ∃ w ∈ S, pairing l w = 0 ∧ pairing r w = 0

/-- The representative Segre vectors of the projective ruling graph.
The two source coordinates are homogeneous, so the point at infinity
is included. -/
def rulingGraph {n : ℕ} (a : Fin n) : Set (Covector n) :=
  {w | ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ w = segre s t (homogeneous s (axis a t))}

/-- The projective points of the support contain the graph over the affine
source. This is the inclusion needed for graph closures. -/
def IsGraphSupport {n : ℕ} (S : Set (Covector n)) (g : C(ℂ, Y n)) : Prop :=
  ∀ z : ℂ, ∃ (v : Vec n) (hv : v ≠ 0) (c : ℂ),
    Projectivization.mk ℂ v hv = (g z).val ∧ c ≠ 0 ∧ c • segre 1 z v ∈ S

def Incident {n d : ℕ} (F : ChowCoords n d) (z : ℂ) (p : Y n) : Prop :=
  ∀ i : Coord n, p.val ∈ Chart i → ∀ j : ChowIndex n d, F ∈ Chart j →
    ∀ l r : Covector n, let w := segre 1 z (normalized i p.val)
      pairing l w = 0 → pairing r w = 0 → chowEval (normalized j F) l r = 0

/-- A degree-d family of graph cycles cannot converge in Chow coordinates
to the closure of the ruling graph if the maps avoid the vertex. -/
def NoMovingChowGraphs {n : ℕ} (a : Fin n) : Prop :=
  ∀ (d : ℕ) (F : ChowCoords n d), IsChowForm F (rulingGraph a) →
    ¬ ∃ (Fseq : ℕ → ChowCoords n d) (g : ℕ → C(ℂ, Y n))
        (S : ℕ → Set (Covector n)),
      (∀ m, IsChowForm (Fseq m) (S m) ∧ IsGraphSupport (S m) (g m) ∧
        HolomorphicInScalarChart (g m) ∧ ∀ z, g m z ≠ vertex n) ∧
      Tendsto Fseq atTop (𝓝 F)

/-- The local rank-one equations in each diagonal chart are the graph of
a polynomial map in the scalar and the remaining pivot-column coordinates.
At the vertex of the scalar chart a differentiable local retraction
would have a derivative with additive image, contradicting the velocities. -/
def ScalarChartRetract {n : ℕ} : Prop :=
  ∃ R : Mat n → Mat n, DifferentiableAt ℂ R 0 ∧
    (∀ᶠ A in 𝓝 (0 : Mat n), RankOneSym (R A)) ∧
    (∀ᶠ A in 𝓝 (0 : Mat n), RankOneSym A → R A = A)

/-- The embedded analytic smoothness criterion, in a projective coordinate
chart. A smooth complex submanifold is locally the image of a holomorphic
retraction, by projecting in coordinates that straighten the submanifold. -/
def AnalyticallySmoothAt {n : ℕ} (p : Y n) : Prop :=
  ∃ i : Coord n, p.val ∈ Chart i ∧ ∃ R : Vec n → Vec n, ∃ U : Set (Vec n),
    IsOpen U ∧ normalized i p.val ∈ U ∧ DifferentiableOn ℂ R U ∧
    (∀ᶠ v in 𝓝 (normalized i p.val), ConeVector (R v) ∧ R v i = 1) ∧
    (∀ᶠ v in 𝓝 (normalized i p.val), ConeVector v ∧ v i = 1 → R v = v)

def singularLocus (n : ℕ) : Set (Y n) := {p | ¬ AnalyticallySmoothAt p}

/-- Counterexamples with target dimension n ≥ 2, including the
fixed-degree closed-incidence and compactness statements for graph cycles. -/
theorem main : ∀ (n : ℕ), 2 ≤ n → ∃ a : Fin n,
    (∀ p : Y n, ∃ (s : ℂ) (w : Fin n → ℂ)
      (hv : homogeneous s (fun i j => w i * w j) ≠ 0),
      Projectivization.mk ℂ _ hv = p.val) ∧
    (∀ p : Y n, p ≠ vertex n ↔ ∃ k : Fin n, p.val ∈ Chart (some (k, k))) ∧
    (∀ (k : Fin n) (p : Y n), p.val ∈ Chart (some (k, k)) ↔
      ∃! d : ℂ × ({i : Fin n // i ≠ k} → ℂ),
        ∃ hv : diagLift k d.1 d.2 ≠ 0, Projectivization.mk ℂ _ hv = p.val) ∧
    (∀ k : Fin n, Module.finrank ℂ (ℂ × ({i : Fin n // i ≠ k} → ℂ)) = n) ∧
    singularLocus n = {vertex n} ∧
    vertex n ∈ closure (singularLocus n)ᶜ ∧
    (∀ f : ℂ → Y n, HasPolynomialLift f → HolomorphicInScalarChart f) ∧
    (∀ d : ℕ, IsClosed {q : ChowCoords n d × (ℂ × Y n) |
      Incident q.1 q.2.1 q.2.2}) ∧
    (∀ (d : ℕ) (F : ChowCoords n d), IsChowForm F (rulingGraph a) →
      ∀ U : Set (ℂ × Y n), IsOpen U →
        MapsTo (fun z => (z, ruling a z)) (closedBall 0 1) U →
        ∀ᶠ G in 𝓝 F, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, Incident G z p → (z, p) ∈ U) ∧
    NoMovingChowGraphs a ∧
    ∃ f : C(ℂ, Y n), (∀ z, f z = ruling a z) ∧ HasPolynomialLift f ∧
      HolomorphicInScalarChart f ∧ f ⁻¹' singularLocus n = {0} ∧
      IsGraphSupport (rulingGraph a) f ∧
      (∀ (d : ℕ) (F : ChowCoords n d), IsChowForm F (rulingGraph a) →
        ∀ z p, Incident F z p ↔ p = f z) ∧
      GraphNeighborhoodObstruction f ∧
      ¬ ∃ u : ℕ → C(ℂ, Y n), (∀ m, HolomorphicInScalarChart (u m)) ∧
        (∀ m z, u m z ∉ singularLocus n) ∧ Tendsto u atTop (𝓝 f) := by
  sorry

end
end OMA.S_mo_429848
