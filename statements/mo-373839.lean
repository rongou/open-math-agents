import Mathlib.Init

/-!
# Norm forms, slicing, and ideal classes (`mo-373839`)

For pure cubic orders `𝒪 = ℤ[∛D]` (`D ∈ ℤ`) with integral basis `{1, θ, θ²}` (`θ³ = D`) and norm
form `N_D(x₁, x₂, x₃) = x₁³ + D x₂³ + D² x₃³ - 3 D x₁ x₂ x₃`, we analyze the binary cubic forms
`f(x, y) = N_D(x, y, 0)` and `g(x, y) = N_D(A(x, y, 0)ᵀ)` obtained by restricting `N_D` and
`N_D ∘ A` (`A ∈ GL₃(ℤ)`) to the 2-dimensional slice `x₃ = 0`:

1. **Exact norm-form evaluation & multiplicativity**: `evalCubic (sliceForm D u v) x y =
   norm3 D (x u + y v)` and `norm3 D (a ⋆_D b) = norm3 D a * norm3 D b` in `ℤ[∛D]`.
2. **Master Slicing Discriminant Formula**: For every `D ∈ ℤ` and `u, v ∈ ℤ³` with
   `norm3 D u ≠ 0`, the binary cubic discriminant of `g(x, y) = N_D(x u + y v)` equals
   `-27 D² · (N_D(w₃, w₂, w₁))²`, where `w = u × v` is the cross product of the slice basis.
   For `K = ℚ(∛2)` (`D = 2`), 2-adic infinite descent proves `N₂(u) = 0 ↔ u = 0`, so
   unconditionally for every `A ∈ GL₃(ℤ)`, `Disc(g) = Disc(f) · m²` with `m = N₂(w₃, w₂, w₁) ≠ 0`
   (the discriminant always scales by the square of a norm, reflecting an index-`|m|` suborder).
3. **`GL₂(ℤ)`-invariance on a fixed 2-plane**: Any unimodular change of basis of the same 2-plane
   preserves `Disc(sliceForm D u v)`.
4. **Explicit `GL₃(ℤ)` non-equivalence & imprimitivity witnesses for `ℤ[∛2]`**:
   - The standard slice `f(x, y) = x³ + 2 y³` has `Disc(f) = -108`.
   - An explicit `A₁ ∈ GL₃(ℤ)` produces `g₁(x, y) = x³ + 4 y³` with `Disc(g₁) = -432 = -108 · 2²`
     (an index-2 suborder, not `GL₂(ℤ)`-equivalent to `f`).
   - An explicit `A₂ ∈ GL₃(ℤ)` produces `g₂(x, y) = 2 x³ + 4 y³` with `Disc(g₂) = -1728 = -108 · 4²`
     and `2 ∣ g₂(x, y)` for all `x, y ∈ ℤ` (losing primitivity).
-/

namespace OMA.S_mo_373839

/-- Integer 3-vector `(x₁, x₂, x₃)` representing `x₁ + x₂ θ + x₃ θ² ∈ ℤ[∛D]`. -/
abbrev Vec3 := Int × Int × Int

/-- Ring multiplication in `ℤ[∛D]` (`θ³ = D`). -/
def mulRing (D : Int) (a b : Vec3) : Vec3 :=
  (a.1 * b.1 + D * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + D * a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

/-- Linear combination `x · u + y · v` in `ℤ³`. -/
def linComb3 (x : Int) (u : Vec3) (y : Int) (v : Vec3) : Vec3 :=
  (x * u.1 + y * v.1, x * u.2.1 + y * v.2.1, x * u.2.2 + y * v.2.2)

/-- Norm form `N_D(x₁, x₂, x₃) = x₁³ + D x₂³ + D² x₃³ - 3 D x₁ x₂ x₃` of `ℤ[∛D]`. -/
def norm3 (D : Int) (v : Vec3) : Int :=
  v.1 * v.1 * v.1 + D * v.2.1 * v.2.1 * v.2.1 + D * D * v.2.2 * v.2.2 * v.2.2 -
    3 * D * v.1 * v.2.1 * v.2.2

/-- Cross product `u × v` in `ℤ³`. -/
def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Dual-basis coordinate reversal `(w₁, w₂, w₃) ↦ (w₃, w₂, w₁)`. -/
def rev3 (v : Vec3) : Vec3 :=
  (v.2.2, v.2.1, v.1)

/-- Binary cubic form `a x³ + b x² y + c x y² + d y³` over `ℤ`. -/
structure BinCubic where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Evaluation `a x³ + b x² y + c x y² + d y³`. -/
def evalCubic (F : BinCubic) (x y : Int) : Int :=
  F.a * x * x * x + F.b * x * x * y + F.c * x * y * y + F.d * y * y * y

/-- Exact discriminant `b² c² - 4 a c³ - 4 b³ d - 27 a² d² + 18 a b c d` of a binary cubic. -/
def binDisc (F : BinCubic) : Int :=
  F.b * F.b * F.c * F.c - 4 * F.a * F.c * F.c * F.c - 4 * F.b * F.b * F.b * F.d -
    27 * F.a * F.a * F.d * F.d + 18 * F.a * F.b * F.c * F.d

/-- Binary cubic form `g(x, y) = N_D(x u + y v)` obtained by slicing `N_D` along `span(u, v)`. -/
def sliceForm (D : Int) (u v : Vec3) : BinCubic :=
  { a := norm3 D u
    b := 3 * (u.1 * u.1 * v.1 + D * u.2.1 * u.2.1 * v.2.1 + D * D * u.2.2 * u.2.2 * v.2.2 -
          D * (u.1 * u.2.1 * v.2.2 + u.1 * v.2.1 * u.2.2 + v.1 * u.2.1 * u.2.2))
    c := 3 * (u.1 * v.1 * v.1 + D * u.2.1 * v.2.1 * v.2.1 + D * D * u.2.2 * v.2.2 * v.2.2 -
          D * (u.1 * v.2.1 * v.2.2 + v.1 * u.2.1 * v.2.2 + v.1 * v.2.1 * u.2.2))
    d := norm3 D v }

/-- Integer `3 × 3` matrix stored by its three columns `(c1, c2, c3)`. -/
structure Mat3 where
  c1 : Vec3
  c2 : Vec3
  c3 : Vec3

/-- Determinant `c1 · (c2 × c3)` of a `3 × 3` integer matrix. -/
def det3 (A : Mat3) : Int :=
  let w := cross3 A.c2 A.c3
  A.c1.1 * w.1 + A.c1.2.1 * w.2.1 + A.c1.2.2 * w.2.2

/-- Membership in `GL₃(ℤ)` (`det A = ±1`). -/
def isGL3Z (A : Mat3) : Prop :=
  det3 A = 1 ∨ det3 A = -1

/-- Main theorem on norm-form slicing, discriminant scaling by norm squares, `GL₂(ℤ)`-invariance
on fixed planes, and explicit `GL₃(ℤ)` non-equivalence witnesses in `ℤ[∛2]`. -/
theorem main :
    (∀ D : Int, ∀ u v : Vec3, ∀ x y : Int,
      evalCubic (sliceForm D u v) x y = norm3 D (linComb3 x u y v) ∧
      norm3 D (mulRing D u v) = norm3 D u * norm3 D v) ∧
    (∀ D : Int, ∀ u v : Vec3, norm3 D u ≠ 0 →
      let m := norm3 D (rev3 (cross3 u v))
      binDisc (sliceForm D u v) = -27 * D * D * (m * m)) ∧
    ((∀ u : Vec3, norm3 2 u = 0 ↔ u = (0, 0, 0)) ∧
      ∀ A : Mat3, isGL3Z A →
        let m := norm3 2 (rev3 (cross3 A.c1 A.c2))
        m ≠ 0 ∧
        binDisc (sliceForm 2 A.c1 A.c2) =
          binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) * (m * m)) ∧
    (∀ D p q r s : Int, ∀ u v : Vec3,
      (p * s - q * r = 1 ∨ p * s - q * r = -1) →
      let u' := linComb3 p u r v
      let v' := linComb3 q u s v
      norm3 D u ≠ 0 → norm3 D u' ≠ 0 →
      binDisc (sliceForm D u' v') = binDisc (sliceForm D u v)) ∧
    (binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) = -108 ∧
      (∃ A1 : Mat3, isGL3Z A1 ∧
        binDisc (sliceForm 2 A1.c1 A1.c2) = -432 ∧
        binDisc (sliceForm 2 A1.c1 A1.c2) ≠ binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0))) ∧
      (∃ A2 : Mat3, isGL3Z A2 ∧
        binDisc (sliceForm 2 A2.c1 A2.c2) = -1728 ∧
        ∀ x y : Int, 2 ∣ evalCubic (sliceForm 2 A2.c1 A2.c2) x y)) := by
  sorry

end OMA.S_mo_373839
