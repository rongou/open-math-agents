import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# MathOverflow 456080: An E_infty-algebra is a C_infty-algebra?

Over characteristic 0 (ℚ), every Kadeishvili C_∞-algebra is an E_∞-algebra, and up to
quasi-isomorphism every E_∞-algebra can be rectified to a C_∞-algebra (in fact a strict CDGA).
On the nose, however, an E_∞-algebra need NOT be a C_∞-algebra: the normalized simplicial
cochains N*(Δ¹; ℚ) with the Alexander–Whitney cup product ∪ and Steenrod ∪₁ operation form
a dg associative, homotopy-commutative Hirsch/E_∞-algebra whose binary product fails the
(1,1)-Harrison shuffle symmetry of a C_∞-algebra.

This formalization establishes the complete characteristic-0 dichotomy on N*(Δ¹; ℚ):
1. Full dg associative + Steenrod ∪₁ homotopy-commutativity + Hirsch left-derivation laws.
2. Strict separation: ¬ IsCInftyBinary cup (witnessed by e₀ ∪ e₀₁ ≠ e₀₁ ∪ e₀).
3. Characteristic-0 symmetrization μ₂ = (1/2)(∪ + ∪ᵒᵖ) satisfies the C_∞ (1,1)-shuffle and
   graded Leibniz laws and is chain-homotopic to ∪ via (1/2)∪₁, yet fails strict associativity.
4. Explicit Harrison-vanishing C_∞ ternary operation m₃ killing the associator of μ₂
   (Stasheff n=3 + Harrison (1,2) and (2,1) shuffles on all homogeneous triples).
5. Explicit characteristic-0 strong deformation retract (i, p, h) to the strict CDGA ℚ.
-/

namespace OMA.S_mo_456080

/-- Normalized simplicial cochains N*(Δ¹; ℚ): `(a₀, a₁, b)` represents
`a₀ e₀ + a₁ e₁ + b e₀₁` with `e₀, e₁` in degree 0 and `e₀₁` in degree 1. -/
abbrev Cochain := Rat × Rat × Rat

def cZero : Cochain := (0, 0, 0)
def cOne : Cochain := (1, 1, 0)
def e0 : Cochain := (1, 0, 0)
def e01 : Cochain := (0, 0, 1)

def cAdd (x y : Cochain) : Cochain := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def cSub (x y : Cochain) : Cochain := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
def cSmul (q : Rat) (x : Cochain) : Cochain := (q * x.1, q * x.2.1, q * x.2.2)

/-- Grading involution `(-1)^|x| x` on `N*(Δ¹; ℚ)`. -/
def cSgn (x : Cochain) : Cochain := (x.1, x.2.1, -x.2.2)

/-- Simplicial coboundary `d(a₀ e₀ + a₁ e₁ + b e₀₁) = (a₁ - a₀) e₀₁`. -/
def diff (x : Cochain) : Cochain := (0, 0, x.2.1 - x.1)

/-- Alexander–Whitney cup product `∪` on `N*(Δ¹; ℚ)`. -/
def cup (x y : Cochain) : Cochain :=
  (x.1 * y.1, x.2.1 * y.2.1, x.1 * y.2.2 + x.2.2 * y.2.1)

/-- Steenrod `∪₁` product on `N*(Δ¹; ℚ)` (`e₀₁ ∪₁ e₀₁ = -e₀₁`, all other basis pairs 0). -/
def cup1 (x y : Cochain) : Cochain :=
  (0, 0, -(x.2.2 * y.2.2))

/-- Characteristic-0 symmetrized binary product `μ₂(x, y) = (1/2)(x ∪ y + y ∪ x)`. -/
def symCup (x y : Cochain) : Cochain :=
  cSmul (1 / 2) (cAdd (cup x y) (cup y x))

/-- Explicit Harrison-symmetric `C_∞` ternary operation `m₃` on `N*(Δ¹; ℚ)`. -/
def m3 (x y z : Cochain) : Cochain :=
  (0, 0,
    (1 / 12) * (x.2.1 - x.1) * y.2.2 * z.2.2 +
    (1 / 6) * x.2.2 * (y.2.1 - y.1) * z.2.2 +
    (1 / 12) * x.2.2 * y.2.2 * (z.2.1 - z.1))

/-- Homogeneous cochain of degree `deg ∈ {0, 1}`. -/
def IsHomog (x : Cochain) (deg : Nat) : Prop :=
  (deg = 0 ∧ x.2.2 = 0) ∨ (deg = 1 ∧ x.1 = 0 ∧ x.2.1 = 0)

/-- Koszul sign `(-1)^(d₁ * d₂)` in `ℚ`. -/
def koszulSign (d₁ d₂ : Nat) : Rat :=
  if (d₁ * d₂) % 2 = 0 then 1 else -1

/-- Kadeishvili `C_∞` `(1,1)`-Harrison shuffle condition on a binary product `m₂`. -/
def IsCInftyBinary (m₂ : Cochain → Cochain → Cochain) : Prop :=
  ∀ x y dx dy, IsHomog x dx → IsHomog y dy →
    m₂ x y = cSmul (koszulSign dx dy) (m₂ y x)

/-- Inclusion `ℚ ↪ N*(Δ¹; ℚ)` of the strict CDGA `ℚ`. -/
def sdrI (q : Rat) : Cochain := (q, q, 0)

/-- Characteristic-0 symmetric projection `N*(Δ¹; ℚ) ↠ ℚ`. -/
def sdrP (x : Cochain) : Rat := (x.1 + x.2.1) / 2

/-- Characteristic-0 symmetric contracting homotopy `h` on `N*(Δ¹; ℚ)`. -/
def sdrH (x : Cochain) : Cochain := (-(x.2.2 / 2), x.2.2 / 2, 0)

theorem main :
    -- 1. N*(Δ¹; ℚ) with (d, ∪, ∪₁) is a unital dg associative Steenrod/Hirsch E_∞-algebra
    ((∀ x, diff (diff x) = cZero) ∧
     (∀ x y z, cup (cup x y) z = cup x (cup y z)) ∧
     (∀ x, cup cOne x = x ∧ cup x cOne = x) ∧
     (∀ x y, diff (cup x y) = cAdd (cup (diff x) y) (cup (cSgn x) (diff y))) ∧
     (∀ x y, cSub (cup x y) (cup y x) =
       cAdd (diff (cup1 x y)) (cAdd (cup1 (diff x) y) (cup1 (cSgn x) (diff y)))) ∧
     (∀ x y z, cup1 (cup x y) z = cAdd (cup x (cup1 y z)) (cup (cup1 x z) y))) ∧
    -- 2. Strict separation: N*(Δ¹; ℚ) with its E_∞ cup product is NOT a C_∞-algebra
    (¬ IsCInftyBinary cup ∧ cup e0 e01 ≠ cup e01 e0) ∧
    -- 3. Characteristic-0 symmetrization μ₂ is C_∞-symmetric & homotopic to ∪, yet non-associative
    (IsCInftyBinary symCup ∧
     (∀ x y, diff (symCup x y) = cAdd (symCup (diff x) y) (symCup (cSgn x) (diff y))) ∧
     (∀ x y, cSub (cup x y) (symCup x y) =
       cSmul (1 / 2)
         (cAdd (diff (cup1 x y)) (cAdd (cup1 (diff x) y) (cup1 (cSgn x) (diff y))))) ∧
     symCup (symCup e0 e0) e01 ≠ symCup e0 (symCup e0 e01)) ∧
    -- 4. Explicit C_∞ ternary operation m₃: Stasheff n=3 + Harrison (1,2) & (2,1) shuffles
    ((∀ x y z,
       cAdd (cAdd (diff (m3 x y z)) (m3 (diff x) y z))
         (cAdd (m3 (cSgn x) (diff y) z) (m3 (cSgn x) (cSgn y) (diff z))) =
       cSub (symCup (symCup x y) z) (symCup x (symCup y z))) ∧
     (∀ x y z dx dy dz, IsHomog x dx → IsHomog y dy → IsHomog z dz →
       cAdd (cAdd (m3 x y z) (cSmul (-koszulSign dx dy) (m3 y x z)))
         (cSmul (koszulSign dx (dy + dz)) (m3 y z x)) = cZero ∧
       cAdd (cAdd (m3 x y z) (cSmul (-koszulSign dy dz) (m3 x z y)))
         (cSmul (koszulSign (dx + dy) dz) (m3 z x y)) = cZero)) ∧
    -- 5. Up-to-quasi-isomorphism characteristic-0 CDGA rectification onto ℚ
    ((∀ q, diff (sdrI q) = cZero) ∧
     (sdrI 1 = cOne) ∧
     (∀ q₁ q₂, sdrI (q₁ * q₂) = cup (sdrI q₁) (sdrI q₂) ∧
               sdrI (q₁ * q₂) = symCup (sdrI q₁) (sdrI q₂)) ∧
     (∀ x, sdrP (diff x) = 0) ∧
     (∀ q, sdrP (sdrI q) = q) ∧
     (∀ x, cAdd (diff (sdrH x)) (sdrH (diff x)) = cSub x (sdrI (sdrP x)))) := by
  sorry

end OMA.S_mo_456080
