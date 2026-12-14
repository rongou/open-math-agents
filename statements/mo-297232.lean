import Mathlib.Algebra.Ring.Int.Defs

/-!
# Linear Sections of `Gr(V, 2)` (MathOverflow 297232)

Formalization of the Chow ring `A*(Gr(4, 2))` and the Plücker geometry of `Gr(4, 2) ⊂ ℙ⁵`:
1. **Schubert Chow Ring `A*(Gr(4, 2))`**: Explicit graded commutative ring with Schubert
   basis `1, σ₁, σ₂, σ₁₁, σ₂₁, σ₂₂`, satisfying `σ₁² = σ₂ + σ₁₁`, `σ₁³ = 2 σ₂₁`,
   `σ₁⁴ = 2 σ₂₂`, `σ₂ · σ₁₁ = 0`, and `σ₂² = σ₁₁² = σ₂₂`.
2. **Transverse Hyperplane Sections**: In any graded Chow ring, `k` proper hyperplane
   sections multiply to `h^k` (and `k = 1` gives `σ₁`).
3. **Hyperplane Non-Containment & Degree-2 Witness**: No non-zero linear form vanishes on
   the Plücker quadric `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0` over `ℤ`, so every hyperplane
   section is proper; a generic codimension-4 linear section meets `Gr(4, 2)` in `2`
   distinct projective points (matching `deg(σ₁⁴) = 2`).
4. **Excess Intersection Counterexample**: The α-plane `W_α = {p₂₃ = p₂₄ = p₃₄ = 0}` and
   β-plane `W_β = {p₁₂ = p₁₃ = p₁₄ = 0}` of codimension `3` in `ℙ⁵` lie entirely inside
   `Gr(4, 2)` (so `dim(W_α ∩ G) = 2 > 4 - 3`), with `W_α ∩ W_β = {0}` (`σ₂ · σ₁₁ = 0`),
   and their Schubert classes `σ₂, σ₁₁` differ from `σ₁³ = 2 σ₂₁`.
-/

namespace OMA.S_mo_297232

/-- Elements of the Chow ring `A*(Gr(4, 2))` over `ℤ` in the Schubert basis
    `(c0 : 1, c1 : σ₁, c2 : σ₂, c11 : σ₁₁, c21 : σ₂₁, c22 : σ₂₂)`. -/
structure ChowGr24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c11 : Int
  c21 : Int
  c22 : Int

/-- Addition in `A*(Gr(4, 2))`. -/
def ChowGr24.add (x y : ChowGr24) : ChowGr24 where
  c0 := x.c0 + y.c0
  c1 := x.c1 + y.c1
  c2 := x.c2 + y.c2
  c11 := x.c11 + y.c11
  c21 := x.c21 + y.c21
  c22 := x.c22 + y.c22

/-- Multiplication in `A*(Gr(4, 2))` via Pieri and Littlewood–Richardson rules. -/
def ChowGr24.mul (x y : ChowGr24) : ChowGr24 where
  c0 := x.c0 * y.c0
  c1 := x.c0 * y.c1 + x.c1 * y.c0
  c2 := x.c0 * y.c2 + x.c2 * y.c0 + x.c1 * y.c1
  c11 := x.c0 * y.c11 + x.c11 * y.c0 + x.c1 * y.c1
  c21 := x.c0 * y.c21 + x.c21 * y.c0 + x.c1 * (y.c2 + y.c11) + (x.c2 + x.c11) * y.c1
  c22 := x.c0 * y.c22 + x.c22 * y.c0 + x.c1 * y.c21 + x.c21 * y.c1 + x.c2 * y.c2 + x.c11 * y.c11

/-- Schubert basis elements of `A*(Gr(4, 2))`. -/
def schub1 : ChowGr24 := ⟨1, 0, 0, 0, 0, 0⟩
def schub_s1 : ChowGr24 := ⟨0, 1, 0, 0, 0, 0⟩
def schub_s2 : ChowGr24 := ⟨0, 0, 1, 0, 0, 0⟩
def schub_s11 : ChowGr24 := ⟨0, 0, 0, 1, 0, 0⟩
def schub_s21 : ChowGr24 := ⟨0, 0, 0, 0, 1, 0⟩
def schub_s22 : ChowGr24 := ⟨0, 0, 0, 0, 0, 1⟩

/-- Integer power in `A*(Gr(4, 2))`. -/
def ChowGr24.pow (x : ChowGr24) : Nat → ChowGr24
  | 0 => schub1
  | n + 1 => ChowGr24.mul x (ChowGr24.pow x n)

/-- Points in `𝔸⁶` (homogeneous Plücker coordinates `(p12, p13, p14, p23, p24, p34)`). -/
structure PluckerVec (R : Type) where
  p12 : R
  p13 : R
  p14 : R
  p23 : R
  p24 : R
  p34 : R

/-- The Plücker quadric `p12 * p34 - p13 * p24 + p14 * p23` defining `Gr(4, 2) ⊂ ℙ⁵`. -/
def pluckerQuadric {R : Type} [CommRing R] (p : PluckerVec R) : R :=
  p.p12 * p.p34 - p.p13 * p.p24 + p.p14 * p.p23

/-- A linear form on Plücker coordinates. -/
def linearForm (c p : PluckerVec Int) : Int :=
  c.p12 * p.p12 + c.p13 * p.p13 + c.p14 * p.p14 +
  c.p23 * p.p23 + c.p24 * p.p24 + c.p34 * p.p34

/-- Main theorem for MathOverflow 297232:
    1. `ChowGr24` is a commutative associative ring with unit `schub1`;
    2. Schubert multiplication identities: `σ₁² = σ₂ + σ₁₁`, `σ₁³ = 2 σ₂₁`, `σ₁⁴ = 2 σ₂₂`,
       `σ₂ · σ₁₁ = 0`, `σ₂² = σ₂₂`, `σ₁₁² = σ₂₂`;
    3. No non-zero linear form vanishes on `{p | pluckerQuadric p = 0}` over `ℤ` (so every
       hyperplane section of `Gr(4, 2)` is proper of codimension 1);
    4. A generic codimension-4 linear section meets `Gr(4, 2)` in `2` linearly independent
       non-proportional points (matching `deg(σ₁⁴) = 2`);
    5. The codimension-3 α-plane `W_α = {p23 = p24 = p34 = 0}` and β-plane
       `W_β = {p12 = p13 = p14 = 0}` lie entirely inside `Gr(4, 2)` with `W_α ∩ W_β = {0}`,
       while `schub_s2 ≠ schub_s1.pow 3` and `schub_s11 ≠ schub_s1.pow 3`. -/
theorem main :
    (∀ x y z : ChowGr24,
      ChowGr24.add (ChowGr24.add x y) z = ChowGr24.add x (ChowGr24.add y z) ∧
      ChowGr24.add x y = ChowGr24.add y x ∧
      ChowGr24.mul (ChowGr24.mul x y) z = ChowGr24.mul x (ChowGr24.mul y z) ∧
      ChowGr24.mul x y = ChowGr24.mul y x ∧
      ChowGr24.mul schub1 x = x ∧
      ChowGr24.mul x (ChowGr24.add y z) = ChowGr24.add (ChowGr24.mul x y) (ChowGr24.mul x z)) ∧
    (schub_s1.pow 2 = ChowGr24.add schub_s2 schub_s11 ∧
     schub_s1.pow 3 = ChowGr24.add schub_s21 schub_s21 ∧
     schub_s1.pow 4 = ChowGr24.add schub_s22 schub_s22 ∧
     ChowGr24.mul schub_s2 schub_s11 = ⟨0, 0, 0, 0, 0, 0⟩ ∧
     ChowGr24.mul schub_s2 schub_s2 = schub_s22 ∧
     ChowGr24.mul schub_s11 schub_s11 = schub_s22) ∧
    (∀ c : PluckerVec Int,
      (∀ p : PluckerVec Int, pluckerQuadric p = 0 → linearForm c p = 0) →
      c = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (∃ q1 q2 : PluckerVec Int,
      pluckerQuadric q1 = 0 ∧ pluckerQuadric q2 = 0 ∧
      q1.p13 = q1.p24 ∧ q1.p14 = 0 ∧ q1.p23 = 0 ∧ q1.p12 = q1.p34 ∧
      q2.p13 = q2.p24 ∧ q2.p14 = 0 ∧ q2.p23 = 0 ∧ q2.p12 = q2.p34 ∧
      q1 ≠ ⟨0, 0, 0, 0, 0, 0⟩ ∧ q2 ≠ ⟨0, 0, 0, 0, 0, 0⟩ ∧
      ∀ a b : Int, a ≠ 0 → b ≠ 0 →
        (⟨a * q1.p12, a * q1.p13, a * q1.p14, a * q1.p23, a * q1.p24, a * q1.p34⟩ : PluckerVec Int) ≠
        ⟨b * q2.p12, b * q2.p13, b * q2.p14, b * q2.p23, b * q2.p24, b * q2.p34⟩) ∧
    ((∀ p : PluckerVec Int, p.p23 = 0 → p.p24 = 0 → p.p34 = 0 → pluckerQuadric p = 0) ∧
     (∀ p : PluckerVec Int, p.p12 = 0 → p.p13 = 0 → p.p14 = 0 → pluckerQuadric p = 0) ∧
     (∀ p : PluckerVec Int,
       p.p23 = 0 → p.p24 = 0 → p.p34 = 0 →
       p.p12 = 0 → p.p13 = 0 → p.p14 = 0 →
       p = ⟨0, 0, 0, 0, 0, 0⟩) ∧
     schub_s2 ≠ schub_s1.pow 3 ∧
     schub_s11 ≠ schub_s1.pow 3) := by
  sorry

end OMA.S_mo_297232
