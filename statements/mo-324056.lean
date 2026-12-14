import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

namespace OMA.S_mo_324056

/-!
# Rational Approximation on Rotation-Invariant Compact Subsets (`mo-324056`)

For a rotation-invariant compact subset `K ⊂ ℂ` (equivalently `K ⊂ F × F` where membership
depends only on the Euclidean radius), Vitushkin's criterion for `A(K) = R(K)` (Gamelin,
*Uniform Algebras*, Ch. VIII) holds unconditionally without any extra restriction on the
radial set `{|k| : k ∈ K}`:

1. **Exact Circular-Arc Embedding**: For every nonzero boundary point `z ∈ ∂K` with
   `|z| = R > 0` and every `0 < δ ≤ R`, rotation invariance yields a circular arc
   `γ : [-t₀, t₀] → Δ(z, δ) \ K` (parameterized rationally via stereographic coordinates)
   contained strictly inside `Δ(z, δ) \ K` whose chord length strictly exceeds `δ`.
2. **Uniform Vitushkin Ratio Bound `≤ 4`**: Combining the circular-arc embedding with the
   standard analytic capacity properties (`α = γ` on open sets, `γ(A) ≥ diam(A) / 4`, and
   `α(Δ(z, δ)) ≤ δ`) gives `δ / 4 ≤ α(Δ(z, δ) \ K)` and
   `α(Δ(z, δ) \ int K) / α(Δ(z, δ) \ K) ≤ 4` for all `z ∈ ∂K \ {0}` and `0 < δ ≤ R`.
3. **Origin Annulus Dichotomy**: At `z = 0 ∈ ∂K`, for every `δ > 0`, either `Δ(0, δ) \ K`
   contains a full circle of radius `r₀ > δ / 2` (diameter `> δ`), or the entire open
   annulus `{δ / 2 < |w| < δ}` lies inside `int K`.
-/

/-- Squared Euclidean norm on the plane `F × F`. -/
def normSq {F : Type} [Ring F] (p : F × F) : F :=
  p.1 * p.1 + p.2 * p.2

/-- Squared Euclidean distance on `F × F`. -/
def distSq {F : Type} [Ring F] (p q : F × F) : F :=
  normSq (p.1 - q.1, p.2 - q.2)

/-- Open Euclidean disk `Δ(z, δ) = {w : |w - z|² < δ²}` in `F × F`. -/
def openDisk {F : Type} [Ring F] [LT F] (z : F × F) (δ : F) : Set (F × F) :=
  {w : F × F | distSq w z < δ * δ}

/-- Openness in the Euclidean topology on `F × F`. -/
def IsPlaneOpen {F : Type} [Ring F] [LT F] (U : Set (F × F)) : Prop :=
  ∀ w ∈ U, ∃ ε : F, 0 < ε ∧ openDisk w ε ⊆ U

/-- Topological interior `int K` in `F × F`. -/
def planeInterior {F : Type} [Ring F] [LT F] (K : Set (F × F)) : Set (F × F) :=
  {w : F × F | ∃ ε : F, 0 < ε ∧ openDisk w ε ⊆ K}

/-- Rotation invariance: membership in `K` depends only on the squared radius `normSq`. -/
def IsRotInv {F : Type} [Ring F] (K : Set (F × F)) : Prop :=
  ∀ p q : F × F, normSq p = normSq q → p ∈ K → q ∈ K

/-- Boundary point `z ∈ ∂K`: every open disk `Δ(z, ε)` meets both `K` and `Kᶜ`. -/
def IsBoundaryPt {F : Type} [Ring F] [LT F] (K : Set (F × F)) (z : F × F) : Prop :=
  ∀ ε : F, 0 < ε → (∃ w ∈ openDisk z ε, w ∈ K) ∧ (∃ w ∈ openDisk z ε, w ∉ K)

/-- Rational stereographic parameterization of the circle of radius `r₀` centered at the
origin, oriented so that `t = 0` points along the ray of `z` (with `|z| = R`). -/
def circleArcPt {F : Type} [Field F] (z : F × F) (R r₀ t : F) : F × F :=
  let c := (1 - t * t) / (1 + t * t)
  let s := (2 * t) / (1 + t * t)
  ((r₀ / R) * (c * z.1 - s * z.2), (r₀ / R) * (c * z.2 + s * z.1))

/-- Standard axiomatization of continuous analytic capacity `α` and analytic capacity `γ`
(Gamelin, *Uniform Algebras*, Ch. VIII): nonnegativity, monotonicity, disk upper bound
`α(Δ(z, δ)) ≤ δ`, equality `α = γ` on open sets, and the Ahlfors–Pommerenke continuum
lower bound `γ(A) ≥ d / 4` for circular arcs of chord length at least `d`. -/
structure AnalyticCapData (F : Type) [Field F] [LinearOrder F] [IsOrderedRing F] where
  α : Set (F × F) → F
  γ : Set (F × F) → F
  alpha_nonneg : ∀ S, 0 ≤ α S
  gamma_nonneg : ∀ S, 0 ≤ γ S
  alpha_mono : ∀ {S T}, S ⊆ T → α S ≤ α T
  gamma_mono : ∀ {S T}, S ⊆ T → γ S ≤ γ T
  alpha_disk_le : ∀ z δ, 0 < δ → α (openDisk z δ) ≤ δ
  alpha_eq_gamma_open : ∀ U, IsPlaneOpen U → α U = γ U
  gamma_arc_ge : ∀ (z : F × F) (R r₀ t₀ d : F),
    0 < R → 0 < r₀ → 0 < t₀ → 0 < d →
    d * d ≤ distSq (circleArcPt z R r₀ t₀) (circleArcPt z R r₀ (-t₀)) →
    d / 4 ≤ γ {w : F × F | ∃ t : F, -t₀ ≤ t ∧ t ≤ t₀ ∧ w = circleArcPt z R r₀ t}

/-- Main theorem for `mo-324056`:
Over any ordered field `F` with nonnegative square roots (such as `ℝ`), for every
rotation-invariant closed set `K ⊂ F × F` (`IsPlaneOpen Kᶜ`):
1. For every nonzero boundary point `z ∈ ∂K` (`normSq z = R²`, `R > 0`) and every
   `0 < δ ≤ R`, there exist `r₀ > 0` and `t₀ > 0` such that the circular arc
   `{circleArcPt z R r₀ t | -t₀ ≤ t ≤ t₀}` is contained in `Δ(z, δ) \ K` and has squared
   chord length strictly exceeding `δ²`.
2. For any `cap : AnalyticCapData F`, every nonzero boundary point `z ∈ ∂K` with
   `normSq z = R²` (`R > 0`), and every `0 < δ ≤ R`, we have
   `δ / 4 ≤ cap.α (openDisk z δ \ K)` and
   `cap.α (openDisk z δ \ planeInterior K) / cap.α (openDisk z δ \ K) ≤ 4`.
3. Origin dichotomy: for any `δ > 0`, either there exists `r₀` with `δ / 2 < r₀ < δ` whose
   entire circle `{w | normSq w = r₀²}` lies in `Δ(0, δ) \ K`, or the entire open annulus
   `{w | (δ / 2)² < normSq w < δ²}` is contained in `planeInterior K`. -/
theorem main :
    ∀ {F : Type} [Field F] [LinearOrder F] [IsOrderedRing F]
      (_hsqrt : ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a)
      (K : Set (F × F)),
      IsRotInv K → IsPlaneOpen Kᶜ →
      (∀ (z : F × F) (R δ : F),
        0 < R → normSq z = R * R → IsBoundaryPt K z → 0 < δ → δ ≤ R →
        ∃ r₀ t₀ : F, 0 < r₀ ∧ 0 < t₀ ∧
          (∀ t : F, -t₀ ≤ t → t ≤ t₀ →
            circleArcPt z R r₀ t ∈ openDisk z δ \ K) ∧
          δ * δ < distSq (circleArcPt z R r₀ t₀) (circleArcPt z R r₀ (-t₀))) ∧
      (∀ (cap : AnalyticCapData F) (z : F × F) (R δ : F),
        0 < R → normSq z = R * R → IsBoundaryPt K z → 0 < δ → δ ≤ R →
        δ / 4 ≤ cap.α (openDisk z δ \ K) ∧
        cap.α (openDisk z δ \ planeInterior K) / cap.α (openDisk z δ \ K) ≤ 4) ∧
      (∀ δ : F, 0 < δ →
        (∃ r₀ : F, δ / 2 < r₀ ∧ r₀ < δ ∧
          ∀ w : F × F, normSq w = r₀ * r₀ → w ∈ openDisk (0, 0) δ \ K) ∨
        (∀ w : F × F, (δ / 2) * (δ / 2) < normSq w → normSq w < δ * δ →
          w ∈ planeInterior K)) := by
  sorry

end OMA.S_mo_324056
