import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Choose.Basic

/-!
# MathOverflow 58566: Degrees of Compactifications of Affine Space

Let `k` be a field (not necessarily algebraically closed) and `V ⊂ ℙⁿ_k` a smooth projective
variety such that for some (or every) point `p ∈ V`, the complement `V \ T_p V` is isomorphic to
an affine space. Does this force `V` to be a quadric (`deg V = 2`), or can higher degrees occur?

We show that higher degrees occur **both** for smooth curves (at **every** point `p ∈ V`, for
**every** degree `d ≥ 2`) and for smooth projective **surfaces** (`dim V = 2`, `deg V = 3 > 2`):

1. **Rational normal curves `C_d ⊂ ℙᵈ_k` of every degree `d ≥ 2`**:
   - The Veronese embedding `ν_d : ℙ¹_k ↪ ℙᵈ_k` is injective over any field `k`.
   - At **every** point `p = ν_d([a : b]) ∈ C_d`, the projective tangent line `T_p C_d ⊂ ℙᵈ_k`
     lies in the osculating hyperplane `L_{d, p}(z) = ∑_{j=0}^d C(d, j) b^{d-j} (-a)^j z_j = 0`,
     whose intersection with `C_d` is precisely `{p}`.
   - Hence `C_d \ T_p C_d = C_d \ {p} ≅ 𝔸¹_k` at **every** point `p ∈ C_d`.
   - Over any field `k` containing `d` distinct elements `r : Fin d → k`, the hyperplane
     corresponding to `∏_i (s - r_i t)` meets `C_d` in exactly `d` distinct points (witnessing
     degree `d` for every `d ≥ 2`, not just quadrics `d = 2`).

2. **Smooth cubic rational normal surface scroll `S_{1,2} ⊂ ℙ⁴_k` (`dim = 2`, `deg = 3`)**:
   - Defined in `ℙ⁴_k` by the three `2 × 2` minors `q₀ = z₀z₂ - z₁²`, `q₁ = z₀z₄ - z₁z₃`,
     `q₂ = z₁z₄ - z₂z₃`.
   - Covered by the four standard affine charts `U₀, U₂, U₃, U₄`, on each of which the coordinate
     ring `k[z₀, ..., z₄] / (q₀, q₁, q₂, z_i - 1)` is `k`-algebra isomorphic to `k[a, b]`,
     establishing smoothness of `S_{1,2}` as a projective surface over any field `k`.
   - At `p₀ = [0 : 0 : 0 : 1 : 0] ∈ S_{1,2}`, the Jacobian kernel gives the projective tangent
     plane `T_{p₀} S_{1,2} = V₊(z₁, z₂) ⊂ ℙ⁴_k`, and the complement `S_{1,2} \ T_{p₀} S_{1,2}`
     coincides with the affine chart `S_{1,2} ∩ {z₂ ≠ 0}`, whose coordinate ring is `k`-algebra
     isomorphic to `k[a, b]` (`𝔸²_k`).
   - Over any field `k` of characteristic `0`, the codimension-`2` linear `2`-plane
     `V₊(z₄ - z₃ - 2z₀, z₂ - 2z₀ - z₃) ⊂ ℙ⁴_k` meets `S_{1,2}` in exactly `3` distinct points
     (witnessing `deg S_{1,2} = 3 > 2`).
-/

namespace OMA.S_mo_58566

section RationalNormalCurves

variable {k : Type*} [Field k]

/-- The Veronese vector `(v₀^d, v₀^{d-1} v₁, ..., v₁^d) ∈ k^{d+1}` for `v ∈ k²`. -/
def veroneseVec (d : ℕ) (v : Fin 2 → k) : Fin (d + 1) → k :=
  fun j => v 0 ^ (d - j.val) * v 1 ^ j.val

/-- The directional derivative of `veroneseVec d` at `v` in direction `w`. -/
def veroneseDeriv (d : ℕ) (v w : Fin 2 → k) : Fin (d + 1) → k :=
  fun j =>
    ((d - j.val : ℕ) : k) * v 0 ^ (d - j.val - 1) * w 0 * v 1 ^ j.val +
      (j.val : k) * v 0 ^ (d - j.val) * v 1 ^ (j.val - 1) * w 1

/-- The osculating linear form `L_{d, v}(z) = ∑_{j=0}^d C(d, j) v₁^{d-j} (-v₀)^j z_j`. -/
def osculatingForm (d : ℕ) (v : Fin 2 → k) (z : Fin (d + 1) → k) : k :=
  ∑ j : Fin (d + 1), (Nat.choose d j.val : k) * v 1 ^ (d - j.val) * (-v 0) ^ j.val * z j

/-- Membership of a projective point `q ∈ ℙᵈ_k` in the projective tangent line `T_{ν_d(p)} C_d`,
defined as the span of `veroneseVec d v` and `veroneseDeriv d v w` for representative `v` of `p`
and tangent direction `w`. -/
def inVeroneseTangent (d : ℕ) (p : Projectivization k (Fin 2 → k))
    (q : Projectivization k (Fin (d + 1) → k)) : Prop :=
  ∃ (w : Fin 2 → k) (a b : k),
    q.rep = a • veroneseVec d p.rep + b • veroneseDeriv d p.rep w

/-- A hyperplane linear form on `ℙᵈ_k` whose pullback to `ℙ¹_k` is `∏_{i : Fin d} (s - r_i t)`,
constructed from the coefficients of `∏_{i : Fin d} (X - C (r_i))`. -/
noncomputable def rootsHyperplane (d : ℕ) (r : Fin d → k) (z : Fin (d + 1) → k) : k :=
  ∑ j : Fin (d + 1),
    ((∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))).coeff (d - j.val)) * z j

end RationalNormalCurves

section CubicScroll

variable {k : Type*} [CommRing k]

/-- The three defining `2 × 2` minors of the smooth cubic surface scroll `S_{1,2} ⊂ ℙ⁴_k`. -/
noncomputable def scrollMinor : Fin 3 → MvPolynomial (Fin 5) k
  | ⟨0, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  | ⟨1, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3
  | ⟨2, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3

/-- The defining ideal of the affine chart `S_{1,2} ∩ {z_i ≠ 0}` inside `k[z₀, ..., z₄]`,
obtained by setting `z_i = 1`. -/
noncomputable def scrollChartIdeal (i : Fin 5) : Ideal (MvPolynomial (Fin 5) k) :=
  Ideal.span {scrollMinor 0, scrollMinor 1, scrollMinor 2, MvPolynomial.X i - 1}

/-- Membership of a projective point `x ∈ ℙ⁴_k` in the cubic surface scroll `S_{1,2}`. -/
def onCubicScroll {k : Type*} [Field k] (x : Projectivization k (Fin 5 → k)) : Prop :=
  ∀ m : Fin 3, MvPolynomial.eval x.rep (scrollMinor m) = 0

/-- Membership of a projective point `x ∈ ℙ⁴_k` in the Jacobian tangent space `T_p S_{1,2}` at a
homogeneous representative `p ∈ k⁵`, defined by the vanishing of the three linearized minor
equations `∑_j (∂q_m/∂z_j)(p) · x_j = 0`. -/
def inScrollTangentAt {k : Type*} [Field k] (p : Fin 5 → k)
    (x : Projectivization k (Fin 5 → k)) : Prop :=
  ∀ m : Fin 3,
    (∑ j : Fin 5, MvPolynomial.eval p (MvPolynomial.pderiv j (scrollMinor m)) * x.rep j) = 0

/-- The reference point `p₀ = (0, 0, 0, 1, 0)` on the `(-1)`-curve of `S_{1,2}`. -/
def scrollBaseVec {k : Type*} [Field k] : Fin 5 → k :=
  ![0, 0, 0, 1, 0]

/-- The codimension-`2` linear `2`-plane `V₊(z₄ - z₃ - 2z₀, z₂ - 2z₀ - z₃) ⊂ ℙ⁴_k` intersecting
`S_{1,2}` transversely in `3` points over any field of characteristic `0`. -/
def inCubicSectionPlane {k : Type*} [Field k] (x : Projectivization k (Fin 5 → k)) : Prop :=
  x.rep 4 - x.rep 3 - 2 * x.rep 0 = 0 ∧ x.rep 2 - 2 * x.rep 0 - x.rep 3 = 0

end CubicScroll

/-- The property `V \ T_p V ≅ 𝔸ᵐ_k` does **not** force `V` to be a quadric (`deg V = 2`):
1. For **every** field `k` and **every** degree `d ≥ 2`, the rational normal curve `C_d ⊂ ℙᵈ_k`
   is embedded injectively via `veroneseVec d`, satisfies `C_d ∩ T_p C_d = {p}` and
   `C_d \ T_p C_d ≃ 𝔸¹_k` at **every** point `p ∈ C_d` (via the osculating hyperplane), and meets
   a generic hyperplane `rootsHyperplane d r` in exactly `d` distinct points whenever `k` has `d`
   distinct elements `r : Fin d → k`.
2. For **every** field `k`, the cubic rational normal surface scroll `S_{1,2} ⊂ ℙ⁴_k` is covered by
   four standard affine charts `U₀, U₂, U₃, U₄` whose coordinate rings are all `k`-algebra
   isomorphic to `k[a, b]`; at `p₀ = [0 : 0 : 0 : 1 : 0] ∈ S_{1,2}`, its Jacobian tangent plane is
   `V₊(z₁, z₂)`, its complement `S_{1,2} \ T_{p₀} S_{1,2}` equals the affine chart `S_{1,2} ∩ {z₂ ≠ 0}`
   (which is algebraically isomorphic to `𝔸²_k`), and whenever `CharZero k`, the linear `2`-plane
   `inCubicSectionPlane` intersects `S_{1,2}` in exactly `3` distinct points (`deg S_{1,2} = 3`). -/
theorem main :
    (∀ (k : Type*) [Field k],
      -- (1) Rational normal curves C_d ⊂ ℙᵈ_k for every degree d ≥ 2
      (∀ (d : ℕ), 2 ≤ d →
        ∃ (ν : Projectivization k (Fin 2 → k) → Projectivization k (Fin (d + 1) → k)),
          (∀ (v : Fin 2 → k) (hv : v ≠ 0),
            ∃ hvv : veroneseVec d v ≠ 0,
              ν (Projectivization.mk k v hv) = Projectivization.mk k (veroneseVec d v) hvv) ∧
          Function.Injective ν ∧
          -- At EVERY point p, the osculating hyperplane contains T_{ν(p)} C_d and cuts C_d only at p
          (∀ (p : Projectivization k (Fin 2 → k)),
            (∀ (q : Projectivization k (Fin (d + 1) → k)),
              inVeroneseTangent d p q → osculatingForm d p.rep q.rep = 0) ∧
            (∀ (q : Projectivization k (Fin 2 → k)),
              inVeroneseTangent d p (ν q) ↔ q = p) ∧
            Nonempty ({q : Projectivization k (Fin 2 → k) // ¬ inVeroneseTangent d p (ν q)} ≃ k)) ∧
          -- Exact degree d hyperplane section witness whenever k has d distinct elements
          (∀ (r : Fin d → k), Function.Injective r →
            Nonempty ({q : Projectivization k (Fin 2 → k) //
              rootsHyperplane d r (ν q).rep = 0} ≃ Fin d))) ∧
      -- (2) Smooth cubic rational normal surface scroll S_{1,2} ⊂ ℙ⁴_k (dim 2, deg 3)
      ((∀ x : Projectivization k (Fin 5 → k), onCubicScroll x →
          x.rep 0 ≠ 0 ∨ x.rep 2 ≠ 0 ∨ x.rep 3 ≠ 0 ∨ x.rep 4 ≠ 0) ∧
       (∀ i ∈ ({0, 2, 3, 4} : Finset (Fin 5)),
          Nonempty ((MvPolynomial (Fin 5) k ⧸ scrollChartIdeal (k := k) i) ≃ₐ[k]
            MvPolynomial (Fin 2) k)) ∧
       (∃ hp0 : scrollBaseVec (k := k) ≠ 0,
          onCubicScroll (Projectivization.mk k scrollBaseVec hp0)) ∧
       (∀ x : Projectivization k (Fin 5 → k),
          inScrollTangentAt scrollBaseVec x ↔ x.rep 1 = 0 ∧ x.rep 2 = 0) ∧
       (∀ x : Projectivization k (Fin 5 → k), onCubicScroll x →
          (¬ inScrollTangentAt scrollBaseVec x ↔ x.rep 2 ≠ 0)) ∧
       Nonempty ({x : Projectivization k (Fin 5 → k) //
          onCubicScroll x ∧ ¬ inScrollTangentAt scrollBaseVec x} ≃ (Fin 2 → k)))) ∧
    -- (2b) Exact degree-3 linear 2-plane section of S_{1,2} in characteristic 0
    (∀ (k : Type*) [Field k] [CharZero k],
      Nonempty ({x : Projectivization k (Fin 5 → k) //
        onCubicScroll x ∧ inCubicSectionPlane x} ≃ Fin 3)) := by
  sorry

end OMA.S_mo_58566
