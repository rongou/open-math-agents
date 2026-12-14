import Mathlib

namespace OMA.S_mo_423024

open Bundle Manifold
open scoped BigOperators Bundle ContDiff ENNReal Manifold

universe u

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev Model (n : ℕ) := 𝓘(ℝ, Euc n)

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (Model n) ∞ M]

abbrev Metric (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (Model n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (Model n) ∞ (Euc n) (TangentSpace (Model n) : M → Type)

abbrev Connection (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (Model n) ∞ M] :=
  CovariantDerivative (Model n) (Euc n) (TangentSpace (Model n) : M → Type)

/-- The smooth torsion-free connection compatible with the given metric. -/
def IsLeviCivita (g : Metric n M) (cov : Connection n M) :
    Prop :=
  letI : RiemannianBundle (TangentSpace (Model n) : M → Type) :=
    ⟨g.toRiemannianMetric⟩
  CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ cov.IsMetricCompatible ∧ ∀ x, cov.torsion x = 0

/-- Evaluate the curvature tensor using local smooth extensions of its arguments. -/
noncomputable def curvature (cov : Connection n M) {x : M}
    (a b c : TangentSpace (Model n) x) : TangentSpace (Model n) x :=
  let A := FiberBundle.extend (Euc n) a
  let B := FiberBundle.extend (Euc n) b
  let C := FiberBundle.extend (Euc n) c
  cov (fun y ↦ cov C y (B y)) x a - cov (fun y ↦ cov C y (A y)) x b -
    cov C x (VectorField.mlieBracket (Model n) A B x)

/-- The square of the Riemannian tensor norm is the sum of squared components
in an orthonormal basis. -/
def CurvatureBound (g : Metric n M) (cov : Connection n M) : Prop :=
  ∀ (x : M) (e : Module.Basis (Fin n) ℝ (TangentSpace (Model n) x)),
    (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) →
    (∑ i, ∑ j, ∑ k, ∑ l, (g.inner x (curvature cov (e i) (e j) (e k)) (e l)) ^ 2) ≤ 1

noncomputable def velocity (c : ℝ → M) (t : ℝ) : TangentSpace (Model n) (c t) :=
  mfderiv 𝓘(ℝ, ℝ) (Model n) c t 1

/-- Differentiate the components in a fixed local trivialization, then add the
connection term for the section with those components held constant at time t. -/
noncomputable def derivativeAlong (cov : Connection n M) (c : ℝ → M)
    (V : (t : ℝ) → TangentSpace (Model n) (c t)) (t : ℝ) :
    TangentSpace (Model n) (c t) :=
  let T := trivializationAt (Euc n) (TangentSpace (Model n) : M → Type) (c t)
  let components := fun s ↦ T.continuousLinearMapAt ℝ (c s) (V s)
  T.symmL ℝ (c t) (deriv components t) +
    cov (FiberBundle.extend (Euc n) (V t)) (c t) (velocity c t)

def IsGeodesic (cov : Connection n M) (c : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (Model n) ∞ c ∧
    ∀ t, derivativeAlong cov c (velocity c) t = 0

def IsExponential (cov : Connection n M) (exp : TangentBundle (Model n) M → M) :
    Prop :=
  ContMDiff ((Model n).prod 𝓘(ℝ, Euc n)) (Model n) ∞ exp ∧
    ∀ (x : M) (v : TangentSpace (Model n) x),
      let c := fun s : ℝ ↦ exp ⟨x, s • v⟩
      ∃ h : c 0 = x, IsGeodesic cov c ∧ (h ▸ velocity c 0) = v

noncomputable def injectivityRadius (g : Metric n M)
    (exp : TangentBundle (Model n) M → M) : ℝ≥0∞ :=
  ⨅ x : M, sSup ((ENNReal.ofReal) '' {r : ℝ | 0 < r ∧
    let ball := {v : Euc n | g.inner x v v < r ^ 2}
    let expAt := fun v : Euc n ↦ exp ⟨x, v⟩
    Set.InjOn expAt ball ∧ IsLocalDiffeomorphOn (Model n) (Model n) ∞ expAt ball})

def IsParallelNormal (g : Metric n M) (cov : Connection n M) (γ : ℝ → M)
    (V : (t : ℝ) → TangentSpace (Model n) (γ t)) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) ((Model n).prod 𝓘(ℝ, Euc n)) ∞
    (fun t ↦ (⟨γ t, V t⟩ : TangentBundle (Model n) M)) ∧
  ∀ t, derivativeAlong cov γ V t = 0 ∧ g.inner (γ t) (V t) (velocity γ t) = 0

/-- The energy of the normal exponential variation in the direction with base
speed a and vertical component W t. The starting normal vector is V t. -/
noncomputable def pullbackEnergy (g : Metric n M) (exp : TangentBundle (Model n) M → M)
    (γ : ℝ → M) (V W : (t : ℝ) → TangentSpace (Model n) (γ t))
    (t a : ℝ) : ℝ :=
  let c := fun s : ℝ ↦ exp ⟨γ (t + s * a), V (t + s * a) + s • W (t + s * a)⟩
  g.inner (c 0) (velocity c 0) (velocity c 0)

end Geometry

/--
Enhao Lan, Using Rauch comparison theorem to get a comparison of two metric.
https://mathoverflow.net/questions/423024

The upper metric comparison in the red line of Topping, Lemma 8.4.1. There is a
positive universal upper radius, at most the initial value 1 in Topping’s
proof, such that on every open normal disk bundle of
radius at most that value, the pullback metric of the normal exponential map
is at most four times the flat metric defined by parallel translation.

Topping starts with a closed Riemannian manifold satisfying |Rm| ≤ 1.
CompactSpace and the boundaryless Euclidean model express closedness, and
CurvatureBound uses the full tensor norm. The proof reduces to inj(M) < π and
takes a closed geodesic loop of length 2 inj(M). The loop is written on its
unit-speed parameter lift, so its length is the specified period. The smooth
Levi-Civita connection and exponential are supplied by their defining
properties, with the injectivity radius computed as the infimum of the
radii of the maximal fiber disks on which the exponential is a diffeomorphism
onto its image.

In (8.4.3), the flat metric is the product metric after parallel translation.
Thus a tangent vector at (γ t, V t) has unrestricted base component a and
normal component W t, giving flat energy a² + g(W t,W t). The parallel
normal fields V and W describe those components on the real parameter lift.
The question writes the pullback as the energy of the differential and
specifies |V t| < r, so the comparison uses the velocity of the exponential
variation and a strict disk inequality.

Not stated here: immersion, surjectivity and the volume estimate, since the
question singles out the upper metric comparison. The proposed Jacobi-field
construction is a route to that inequality.

Numerical controls. On the flat torus of periods π and 2π with the shortest
coordinate loop, the pullback and flat energies both give 13 for direction
(2, −3), compared with the bound 52. On the round projective plane of radius
√2, with the projected great circle and normal length 0.49, the product
coordinates give pullback energy 4 cos²(0.49/√2) + 9 ≈ 12.538711 against 52.
At normal length zero both models give 13. For the projective-plane test at
0.49, pure base and vertical unit directions give about 0.884678 and 1,
respectively, against 4.
-/
theorem main :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (Model n) ∞ M] [T2Space M] [CompactSpace M]
      (g : Metric n M) (cov : Connection n M) (exp : TangentBundle (Model n) M → M),
      IsLeviCivita g cov → IsExponential cov exp → CurvatureBound g cov →
      ∀ (L : ℝ), 0 < L → ENNReal.ofReal L = 2 * injectivityRadius g exp →
        injectivityRadius g exp < ENNReal.ofReal Real.pi →
      ∀ (γ : ℝ → M), IsGeodesic cov γ → Function.Periodic γ L →
        (∀ t, g.inner (γ t) (velocity γ t) (velocity γ t) = 1) →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (V W : (t : ℝ) → TangentSpace (Model n) (γ t)),
        IsParallelNormal g cov γ V → IsParallelNormal g cov γ W →
      ∀ t a : ℝ, g.inner (γ t) (V t) (V t) < r ^ 2 →
        pullbackEnergy g exp γ V W t a ≤ 4 * (a ^ 2 + g.inner (γ t) (W t) (W t)) := by
  sorry

end OMA.S_mo_423024
