import Mathlib

namespace OMA.S_mo_292970

/-- A point in `ℝ³ ≅ 𝔰𝔬(3)*`. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- Standard dot product on `ℝ³`. -/
def dot3 (a b : Vec3) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Standard cross product on `ℝ³ ≅ 𝔰𝔬(3)`. -/
def cross3 (a b : Vec3) : Vec3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

/-- The Kirillov–Kostant–Souriau (KKS) symplectic 2-form on the regular coadjoint
orbit `O_r = {p ∈ ℝ³ | ‖p‖² = r²}` of `SO(3)`. -/
noncomputable def kksForm (r : ℝ) (p v₁ v₂ : Vec3) : ℝ :=
  dot3 p (cross3 v₁ v₂) / r ^ 2

/-- Action of the maximal torus `T = S¹` on `ℝ³` by rotation around the `z`-axis. -/
noncomputable def torusAction3 (θ : ℝ) (p : Vec3) : Vec3 :=
  (p.1 * Real.cos θ - p.2.1 * Real.sin θ,
   p.1 * Real.sin θ + p.2.1 * Real.cos θ,
   p.2.2)

/-- Isotropy action of `T = S¹` on `T_{p₀} O_r ≅ ℝ²`. -/
noncomputable def torusAction2 (θ : ℝ) (u v : ℝ) : ℝ × ℝ :=
  (u * Real.cos θ - v * Real.sin θ,
   u * Real.sin θ + v * Real.cos θ)

/-- Explicit local normal form map `φ : D_r → O_r` at the torus fixed point `(0, 0, r)`,
given by the Lambert azimuthal equal-area projection. -/
noncomputable def normalFormMap (r u v : ℝ) : Vec3 :=
  let s := Real.sqrt (r - (u ^ 2 + v ^ 2) / 4)
  (u * s, v * s, r - (u ^ 2 + v ^ 2) / 2)

/-- Partial derivative `∂_u φ(u, v)` of the local normal form map on `u² + v² < 4r`. -/
noncomputable def normalFormDu (r u v : ℝ) : Vec3 :=
  let s := Real.sqrt (r - (u ^ 2 + v ^ 2) / 4)
  (s - u ^ 2 / (4 * s), -(u * v) / (4 * s), -u)

/-- Partial derivative `∂_v φ(u, v)` of the local normal form map on `u² + v² < 4r`. -/
noncomputable def normalFormDv (r u v : ℝ) : Vec3 :=
  let s := Real.sqrt (r - (u ^ 2 + v ^ 2) / 4)
  (-(u * v) / (4 * s), s - v ^ 2 / (4 * s), -v)

/-- Explicit local normal form symplectomorphism at a torus fixed point of a regular
coadjoint orbit `O_r ⊂ 𝔰𝔬(3)*`: for every `r > 0`, the map `normalFormMap r` maps the
open symplectic disk `D_r = {(u, v) | u² + v² < 4r}` onto `O_r \ {(0, 0, -r)}`, is
`T`-equivariant, intertwines the moment map `μ(x, y, z) = z` with `r - (u² + v²)/2`,
and pulls back the KKS form to the standard symplectic form `du ∧ dv`. -/
theorem main :
    ∀ r : ℝ, 0 < r →
      (∀ u v : ℝ, u ^ 2 + v ^ 2 < 4 * r →
        dot3 (normalFormMap r u v) (normalFormMap r u v) = r ^ 2 ∧
        (normalFormMap r u v).2.2 = r - (u ^ 2 + v ^ 2) / 2 ∧
        kksForm r (normalFormMap r u v) (normalFormDu r u v) (normalFormDv r u v) = 1 ∧
        (∀ θ : ℝ,
          let uv' := torusAction2 θ u v
          normalFormMap r uv'.1 uv'.2 = torusAction3 θ (normalFormMap r u v))) ∧
      (∀ p : Vec3, dot3 p p = r ^ 2 → p.2.2 > -r →
        ∃ u v : ℝ, u ^ 2 + v ^ 2 < 4 * r ∧ normalFormMap r u v = p) := by
  sorry

end OMA.S_mo_292970
