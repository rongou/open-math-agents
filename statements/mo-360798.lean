import Mathlib.Logic.Basic

/-!
# Nef and Effective Cones of a Minimal Conic Bundle (mo-360798)

Let `π : S → C` be a minimal conic bundle over a field of characteristic zero,
so `S` is a smooth projective surface of Picard rank `2` with fiber class `F`
and anticanonical class `-K_S` satisfying `F² = 0`, `(-K_S) · F = 2`, and
`(-K_S)² = K_S² = d`.

In the basis `(-K_S, F)` of `N¹(S)_ℚ ≅ ℚ × ℚ`, every divisor class is written
as `x(-K_S) + y F = (x, y)` with intersection pairing
`inter d (x₁, y₁) (x₂, y₂) = d x₁ x₂ + 2 x₁ y₂ + 2 y₁ x₂`.
Because `ρ(S) = 2` and `F` is a nef effective isotropic class, the Mori cone
`NE(S)` and the nef cone `Nef(S)` are two-dimensional dual cones sharing the
fiber ray `ℝ≥0 F`. Writing the second extremal ray of `NE(S)` as
`ray μ = (-K_S) + μ F`, we establish:

1. **Exact cone duality and Kleiman ample interior**:
   `Nef(S) = DualCone d (InCone F (ray μ)) = InCone F (ray (dualSlope d μ))`
   with `dualSlope d μ = -(d / 2) - μ`, and the ample cone
   `StrictDualCone d (InCone F (ray μ))` equals the strict interior
   `InStrictCone F (ray (dualSlope d μ))`.
2. **Uniqueness and extremality of a negative curve**:
   Any two horizontal classes of negative self-intersection meet negatively,
   so at most one irreducible curve `C₀` has `C₀² < 0`; when it exists, it
   spans the second extremal ray of `NE(S)` and its orthogonal nef ray has
   strictly positive self-intersection.
3. **Self-duality of the positive light cone and double conic bundles**:
   The positive light cone `PosCone d` equals `InCone F (ray (-d / 4))` and is
   self-dual; any second conic-bundle fiber `F'` (`F'² = 0`, `F' · F > 0`)
   forces `Nef(S) = NE(S) = PosCone d`.
4. **No-negative-curve sandwich**:
   All classes in `InCone F (ray μ)` have non-negative self-intersection iff
   `-(d / 4) ≤ μ`, in which case `InCone F (ray μ) ⊆ PosCone d ⊆ Nef(S)`.
5. **Anticanonical nefness and ampleness criterion**:
   `-K_S` is nef iff `-(d / 2) ≤ μ`, ample iff `-(d / 2) < μ`, and never ample
   when `d ≤ 0` and `μ ≤ -(d / 4)`.
6. **Explicit families over `C = ℙ¹`**:
   - Hirzebruch surfaces `𝔽_e` (`d = 8`, `e : Nat`): negative section
     `C₀(e) = (1/2, -1 - e/2)` with `C₀² = -e`, `Nef(𝔽_e) = Cone(F, C₀ + e F)`,
     `-K` nef iff `e ≤ 2`, and `-K` ample iff `e ≤ 1`.
   - Minimal del Pezzo double conic bundles (`d ∈ {4, 2, 1}`): explicit second
     fiber `F' = (4/d)(-K_S) - F` gives `Nef(S) = NE(S) = Cone(F, F')` and
     `-K_S ∈ Amp(S)`.
-/

namespace OMA.S_mo_360798

/-- A rational divisor class `x(-K_S) + y F` in `N¹(S)_ℚ ≅ ℚ × ℚ`. -/
abbrev DivClass := Rat × Rat

/-- The fiber class `F = (0, 1)`. -/
def classF : DivClass := (0, 1)

/-- The anticanonical class `-K_S = (1, 0)`. -/
def classAntiK : DivClass := (1, 0)

/-- Addition of divisor classes in `N¹(S)_ℚ`. -/
def classAdd (u v : DivClass) : DivClass := (u.1 + v.1, u.2 + v.2)

/-- Scalar multiplication of a divisor class by a rational number. -/
def classScale (c : Rat) (u : DivClass) : DivClass := (c * u.1, c * u.2)

/-- The intersection pairing on a rank-2 conic bundle with `K_S² = d`:
`F² = 0`, `(-K_S) · F = 2`, `(-K_S)² = d`. -/
def inter (d : Rat) (u v : DivClass) : Rat :=
  d * u.1 * v.1 + 2 * u.1 * v.2 + 2 * u.2 * v.1

/-- Self-intersection number `u² = u · u`. -/
def selfInter (d : Rat) (u : DivClass) : Rat := inter d u u

/-- The closed convex cone spanned by `E₁` and `E₂` over `ℚ≥0`. -/
def InCone (E₁ E₂ D : DivClass) : Prop :=
  ∃ a b : Rat, 0 ≤ a ∧ 0 ≤ b ∧ D = classAdd (classScale a E₁) (classScale b E₂)

/-- The open (strict) convex cone spanned by `E₁` and `E₂` over `ℚ>0`. -/
def InStrictCone (E₁ E₂ D : DivClass) : Prop :=
  ∃ a b : Rat, 0 < a ∧ 0 < b ∧ D = classAdd (classScale a E₁) (classScale b E₂)

/-- The dual (nef) cone of a cone `K` with respect to `inter d`. -/
def DualCone (d : Rat) (K : DivClass → Prop) (D : DivClass) : Prop :=
  ∀ E : DivClass, K E → 0 ≤ inter d D E

/-- The strict dual (ample, via Kleiman's criterion) cone of `K`. -/
def StrictDualCone (d : Rat) (K : DivClass → Prop) (D : DivClass) : Prop :=
  ∀ E : DivClass, K E → E ≠ (0, 0) → 0 < inter d D E

/-- The horizontal ray `(-K_S) + μ F` of slope `μ`. -/
def ray (μ : Rat) : DivClass := (1, μ)

/-- The dual slope `-(d / 2) - μ` whose ray is orthogonal to `ray μ`. -/
def dualSlope (d μ : Rat) : Rat := -(d / 2) - μ

/-- The positive light cone `{D | D · F ≥ 0, D · H₀ ≥ 0, D² ≥ 0}` where
`H₀ = ray (1 - d / 4)` satisfies `H₀ · F = 2 > 0` and `H₀² = 4 > 0`. -/
def PosCone (d : Rat) (D : DivClass) : Prop :=
  0 ≤ inter d D classF ∧ 0 ≤ inter d D (ray (1 - d / 4)) ∧ 0 ≤ selfInter d D

/-- The minimal negative section `C₀(e) = (1/2)(-K_S) + (-1 - e/2) F` on the
Hirzebruch surface `𝔽_e` (`K_S² = 8`). -/
def hirzebruchSection (e : Nat) : DivClass :=
  (1 / 2, -1 - (e : Rat) / 2)

/-- Complete characterization of the nef, ample, and effective cones of a
minimal conic bundle `π : S → C` (in general and over `C = ℙ¹`). -/
theorem main :
    -- 1. Exact duality of 2D conic-bundle cones and Kleiman ample interior
    (∀ d μ : Rat,
      inter d (ray (dualSlope d μ)) (ray μ) = 0 ∧
      (∀ D : DivClass,
        DualCone d (InCone classF (ray μ)) D ↔
          InCone classF (ray (dualSlope d μ)) D) ∧
      (∀ D : DivClass,
        StrictDualCone d (InCone classF (ray μ)) D ↔
          InStrictCone classF (ray (dualSlope d μ)) D)) ∧
    -- 2. Uniqueness and extremality of a negative curve
    (∀ d : Rat,
      (∀ E₁ E₂ : DivClass,
        0 < inter d E₁ classF → 0 < inter d E₂ classF →
        selfInter d E₁ < 0 → selfInter d E₂ < 0 →
        inter d E₁ E₂ < 0) ∧
      (∀ E₀ : DivClass,
        0 < inter d E₀ classF → selfInter d E₀ < 0 →
        let μ₀ := E₀.2 / E₀.1
        μ₀ < -(d / 4) ∧
        -(d / 4) < dualSlope d μ₀ ∧
        0 < selfInter d (ray (dualSlope d μ₀)) ∧
        (∀ E : DivClass,
          0 < inter d E classF → 0 ≤ inter d E E₀ →
          InCone classF (ray (dualSlope d μ₀)) E ∧
          InCone classF (ray μ₀) E))) ∧
    -- 3. Self-duality of the positive light cone and double conic bundles
    (∀ d : Rat,
      (∀ D : DivClass, PosCone d D ↔ InCone classF (ray (-(d / 4))) D) ∧
      (∀ D : DivClass, DualCone d (PosCone d) D ↔ PosCone d D) ∧
      (∀ F' : DivClass,
        0 < inter d F' classF → selfInter d F' = 0 →
        F' = classScale F'.1 (ray (-(d / 4))) ∧
        (∀ D : DivClass, InCone classF F' D ↔ PosCone d D) ∧
        (∀ D : DivClass, DualCone d (InCone classF F') D ↔ PosCone d D))) ∧
    -- 4. No-negative-curve sandwich: NE(S) ⊆ PosCone ⊆ Nef(S)
    (∀ d μ : Rat,
      ((∀ E : DivClass, InCone classF (ray μ) E → 0 ≤ selfInter d E) ↔
        -(d / 4) ≤ μ) ∧
      (-(d / 4) ≤ μ →
        (∀ D : DivClass, InCone classF (ray μ) D → PosCone d D) ∧
        (∀ D : DivClass, PosCone d D → DualCone d (InCone classF (ray μ)) D))) ∧
    -- 5. Anticanonical nefness and ampleness criterion (and d ≤ 0 obstruction)
    (∀ d μ : Rat,
      (DualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) ≤ μ) ∧
      (StrictDualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) < μ) ∧
      (d ≤ 0 → μ ≤ -(d / 4) →
        ¬ StrictDualCone d (InCone classF (ray μ)) classAntiK)) ∧
    -- 6. Explicit rational conic-bundle families over C = ℙ¹
    ((∀ e : Nat,
        let C₀ := hirzebruchSection e
        inter 8 C₀ classF = 1 ∧
        selfInter 8 C₀ = -(e : Rat) ∧
        inter 8 C₀ classAntiK = 2 - (e : Rat) ∧
        (∀ D : DivClass,
          DualCone 8 (InCone classF C₀) D ↔
            InCone classF (classAdd C₀ (classScale (e : Rat) classF)) D) ∧
        (DualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 2) ∧
        (StrictDualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 1)) ∧
     (∀ p : Rat × DivClass,
        (p = (4, (1, -1)) ∨ p = (2, (2, -1)) ∨ p = (1, (4, -1))) →
        selfInter p.1 p.2 = 0 ∧
        inter p.1 p.2 classAntiK = 2 ∧
        0 < inter p.1 p.2 classF ∧
        (∀ D : DivClass,
          DualCone p.1 (InCone classF p.2) D ↔ InCone classF p.2 D) ∧
        StrictDualCone p.1 (InCone classF p.2) classAntiK)) := by
  sorry

end OMA.S_mo_360798
