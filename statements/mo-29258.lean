import Mathlib.Logic.Basic

/-!
# Distribution of associate primes modulo q in number fields (MO 29258)

Formalization of the complete algebraic and arithmetic resolution of MO 29258:

1. **Eisenstein integers `Z[omega]` (`omega^2 + omega + 1 = 0`) and their 6 units**:
   Concrete ring structure on `Z[omega]`, multiplicative norm `N(a + b omega) = a^2 - ab + b^2`,
   norm-preserving involutive complex conjugation `conj(a + b omega) = (a - b) - b omega`,
   the norm-3 prime `pi = 1 - omega` with `(3) = (pi^2)` and `N(pi^3) = 27`, and the exact
   classification `IsUnitE u <-> norm u = 1 <-> u in {+1, -1, +omega, -omega, +omega^2, -omega^2}`
   showing every nonzero element has exactly 6 distinct associates.

2. **Unique primary associate modulo `3 = (pi^2)` and 3-fold lift modulo `pi^3`**:
   - The 6 units of `Z[omega]` are pairwise incongruent modulo `3`.
   - Every element `x` coprime to `pi` has a unique associate `u * x` that is primary
     (`u * x == 2 (mod 3)`), and more generally a unique associate in each unit class mod `3`.
   - Modulo `pi^3`, every unit class mod `3` splits into exactly 3 pairwise incongruent
     unit classes `x + 3k` (`k : Fin 3`), yielding `18 = 6 * 3` unit classes modulo `pi^3`
     of which exactly `3` are primary (`3 / 18 = 1 / 6`).

3. **Equidistribution of the 6 associates via CRT modulus refinement (`q |-> 3q` and `q |-> q pi^3`)**:
   - Constructive Chinese Remainder Theorem for any modulus `q` coprime to `3`: every residue
     class `beta (mod q)` splits into exactly `6` residue classes mod `3q` (one per unit
     `u : Unit6`, with a unique primary lift `beta_u == 2 (mod 3)`) and exactly `18` residue
     classes mod `q pi^3` (of which `3` are primary).
   - Consequently, under the number-field PNT for arithmetic progressions (where refining a
     modulus by a coprime factor of totient `k` divides each class density by `k`), each of
     the 6 associate classes—and in particular the primary class—accounts for exactly `1/6`
     of the primes congruent to `beta (mod q)`, matching both the `3q` and `q pi^3` refinements.

4. **Upper half-plane symmetry (`Im(alpha) > 0` vs `Im(alpha) < 0`)**:
   - Every non-real-associate `x` has exactly 3 associates in the open upper half-plane
     (`b > 0`) and 3 in the open lower half-plane (`b < 0`), one from each opposite unit pair.
   - Complex conjugation `conj` is a norm-preserving involutive ring automorphism that
     preserves `IsPrimary` and congruence modulo any real modulus `q` to any real residue
     `beta` (in particular `3 | q` and `beta == 2 (mod 3)`), and bijectively swaps the
     upper and lower half-planes—pairing upper- and lower-half-plane primary primes 1-to-1.

5. **General number fields (Dirichlet unit-rank dichotomy)**:
   For any number field of signature `(r_1, r_2)` (`r_1 + 2 r_2 >= 1`), the Dirichlet unit
   rank `r_1 + r_2 - 1` is zero if and only if `(r_1, r_2) = (1, 0)` (`Q`) or `(0, 1)`
   (imaginary quadratic fields); in every other number field, `r_1 + r_2 - 1 >= 1`, so the
   unit group has infinite order and equidistribution over finitely many associates does not apply.
-/

namespace OMA.S_mo_29258

/-- An Eisenstein integer `a + b * omega`, where `omega^2 + omega + 1 = 0`
    and `Im(omega) = sqrt(3)/2 > 0`. -/
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq

/-- Additive identity `0`. -/
def zeroE : Eisenstein := ⟨0, 0⟩

/-- Multiplicative identity `1`. -/
def oneE : Eisenstein := ⟨1, 0⟩

/-- The integer `2` in `Z[omega]`. -/
def twoE : Eisenstein := ⟨2, 0⟩

/-- The integer `3` in `Z[omega]`. -/
def threeE : Eisenstein := ⟨3, 0⟩

/-- The primitive cube root of unity `omega`. -/
def omegaE : Eisenstein := ⟨0, 1⟩

/-- The norm-3 ramified prime `pi = 1 - omega` above `3`. -/
def piE : Eisenstein := ⟨1, -1⟩

/-- Negation in `Z[omega]`. -/
def negE (x : Eisenstein) : Eisenstein := ⟨-x.a, -x.b⟩

/-- Addition in `Z[omega]`. -/
def addE (x y : Eisenstein) : Eisenstein := ⟨x.a + y.a, x.b + y.b⟩

/-- Subtraction in `Z[omega]`. -/
def subE (x y : Eisenstein) : Eisenstein := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication in `Z[omega]` using `omega^2 = -1 - omega`. -/
def mulE (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation `conj(a + b * omega) = (a - b) - b * omega`. -/
def conjE (x : Eisenstein) : Eisenstein := ⟨x.a - x.b, -x.b⟩

/-- Algebraic norm `N(a + b * omega) = a^2 - a*b + b^2`. -/
def normE (x : Eisenstein) : Int := x.a * x.a - x.a * x.b + x.b * x.b

/-- Cube of the norm-3 prime `pi = 1 - omega`. -/
def piCubeE : Eisenstein := mulE piE (mulE piE piE)

/-- Divisibility in `Z[omega]`. -/
def DividesE (d x : Eisenstein) : Prop := ∃ k : Eisenstein, mulE d k = x

/-- Congruence modulo an element `m` in `Z[omega]`. -/
def CongMod (m x y : Eisenstein) : Prop := DividesE m (subE x y)

/-- Coprimality via a Bezout identity in `Z[omega]`. -/
def CoprimeE (x y : Eisenstein) : Prop :=
  ∃ s t : Eisenstein, addE (mulE s x) (mulE t y) = oneE

/-- Unit predicate in `Z[omega]`. -/
def IsUnitE (u : Eisenstein) : Prop := ∃ v : Eisenstein, mulE u v = oneE

/-- Explicit enumeration of the 6 units `{1, -1, omega, -omega, omega^2, -omega^2}`. -/
inductive Unit6 where
  | u1
  | uNeg1
  | uW
  | uNegW
  | uW2
  | uNegW2
  deriving DecidableEq

/-- Embedding of `Unit6` into `Z[omega]`. -/
def Unit6.toE : Unit6 → Eisenstein
  | .u1     => ⟨1, 0⟩
  | .uNeg1  => ⟨-1, 0⟩
  | .uW     => ⟨0, 1⟩
  | .uNegW  => ⟨0, -1⟩
  | .uW2    => ⟨-1, -1⟩
  | .uNegW2 => ⟨1, 1⟩

/-- Coprimality to `pi = 1 - omega` (equivalently to `3`). -/
def CoprimeToPi (x : Eisenstein) : Prop := ¬ DividesE piE x

/-- An Eisenstein integer is primary if `x == 2 (mod 3)`. -/
def IsPrimary (x : Eisenstein) : Prop := CongMod threeE x twoE

/-- Lift of a residue class mod `3` to one of its `3` lifts mod `pi^3`: `x + 3 * k`. -/
def liftModPiCube (x : Eisenstein) (k : Fin 3) : Eisenstein :=
  addE x (mulE ⟨(k.val : Int), 0⟩ threeE)

/-- Open upper half-plane condition `Im(a + b * omega) > 0`, i.e., `b > 0`. -/
def InUpperHalfPlane (x : Eisenstein) : Prop := 0 < x.b

/-- Open lower half-plane condition `Im(a + b * omega) < 0`, i.e., `b < 0`. -/
def InLowerHalfPlane (x : Eisenstein) : Prop := x.b < 0

/-- An element not associate to any rational integer (`a != 0`, `b != 0`, `a != b`). -/
def IsNonRealAssociate (x : Eisenstein) : Prop :=
  x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.a ≠ x.b

/-- An Eisenstein integer lying in `Z` (`b = 0`), fixed by complex conjugation. -/
def IsRealE (x : Eisenstein) : Prop := x.b = 0

/-- Abstract equidistributed prime-density law for arithmetic progressions in `Z[omega]`
    (modeling Theorem 1 of Barban-Davenport-Halberstam / PNT for APs in `Z[omega]`):
    for a modulus `m` and coprime residue `beta`, `dens m beta` is the scaled prime density,
    and refining `m` by a coprime modulus `r` with totient `k` divides the density by `k`. -/
structure PrimeDensityLaw where
  dens : Eisenstein → Eisenstein → Nat
  refine_three :
    ∀ q beta gamma : Eisenstein,
      CoprimeE q threeE → CoprimeE beta q → CoprimeToPi gamma →
      ∀ alpha : Eisenstein, CongMod q alpha beta → CongMod threeE alpha gamma →
      6 * dens (mulE q threeE) alpha = dens q beta
  refine_piCube :
    ∀ q beta gamma : Eisenstein,
      CoprimeE q threeE → CoprimeE beta q → CoprimeToPi gamma →
      ∀ alpha : Eisenstein, CongMod q alpha beta → CongMod piCubeE alpha gamma →
      18 * dens (mulE q piCubeE) alpha = dens q beta

/-- Dirichlet unit rank `r_1 + r_2 - 1` of a number field with signature `(r_1, r_2)`. -/
def dirichletUnitRank (r1 r2 : Nat) : Nat := r1 + r2 - 1

/-- Main theorem resolving MO 29258 in full. -/
theorem main :
    -- (1) Ring, minimal polynomial `omega^2 + omega + 1 = 0`, norm, conjugation, and `pi` identities
    (addE (addE (mulE omegaE omegaE) omegaE) oneE = zeroE) ∧
    (∀ x y : Eisenstein,
      addE x (negE x) = zeroE ∧
      mulE x y = mulE y x ∧
      normE (mulE x y) = normE x * normE y ∧
      0 ≤ normE x ∧
      (normE x = 0 ↔ x = zeroE) ∧
      conjE (conjE x) = x ∧
      conjE (mulE x y) = mulE (conjE x) (conjE y) ∧
      normE (conjE x) = normE x) ∧
    (normE piE = 3 ∧ normE piCubeE = 27 ∧
      ∀ x : Eisenstein, DividesE threeE x ↔ DividesE (mulE piE piE) x) ∧
    -- (2) Exact classification of the 6 units and 6 distinct associates
    (∀ u : Eisenstein, IsUnitE u ↔ normE u = 1) ∧
    (∀ x : Eisenstein, IsUnitE x ↔ ∃ u : Unit6, u.toE = x) ∧
    (∀ u v : Unit6, u.toE = v.toE → u = v) ∧
    (∀ x : Eisenstein, x ≠ zeroE →
      ∀ u v : Unit6, mulE u.toE x = mulE v.toE x → u = v) ∧
    -- (3) Unit-group isomorphism mod 3, unique primary associate, and 3-fold lift mod `pi^3`
    (∀ u v : Unit6, CongMod threeE u.toE v.toE → u = v) ∧
    (∀ x : Eisenstein, CoprimeToPi x →
      ∃ u : Unit6, IsPrimary (mulE u.toE x) ∧
        ∀ v : Unit6, IsPrimary (mulE v.toE x) → v = u) ∧
    (∀ x : Eisenstein, CoprimeToPi x →
      (∀ k : Fin 3, CoprimeToPi (liftModPiCube x k) ∧ CongMod threeE (liftModPiCube x k) x) ∧
      (∀ k1 k2 : Fin 3, CongMod piCubeE (liftModPiCube x k1) (liftModPiCube x k2) → k1 = k2) ∧
      (∀ y : Eisenstein, CongMod threeE y x →
        ∃ k : Fin 3, CongMod piCubeE y (liftModPiCube x k))) ∧
    -- (4) Constructive CRT and exact 1/6 equidistribution of associates (`3q` and `q * pi^3`)
    (∀ q beta gamma : Eisenstein, CoprimeE q threeE →
      ∃ alpha : Eisenstein,
        CongMod q alpha beta ∧ CongMod threeE alpha gamma ∧
        ∀ alpha' : Eisenstein,
          CongMod q alpha' beta → CongMod threeE alpha' gamma →
          CongMod (mulE q threeE) alpha' alpha) ∧
    (∀ (L : PrimeDensityLaw) (q beta : Eisenstein),
      CoprimeE q threeE → CoprimeE beta q →
      (∀ u : Unit6, ∃ alpha : Eisenstein,
        CongMod q alpha beta ∧ CongMod threeE alpha (mulE u.toE twoE) ∧
        6 * L.dens (mulE q threeE) alpha = L.dens q beta) ∧
      (∃ a0 a1 a2 : Eisenstein,
        CongMod q a0 beta ∧ IsPrimary a0 ∧
        CongMod q a1 beta ∧ IsPrimary a1 ∧
        CongMod q a2 beta ∧ IsPrimary a2 ∧
        ¬ CongMod piCubeE a0 a1 ∧ ¬ CongMod piCubeE a0 a2 ∧ ¬ CongMod piCubeE a1 a2 ∧
        6 * (L.dens (mulE q piCubeE) a0 + L.dens (mulE q piCubeE) a1 + L.dens (mulE q piCubeE) a2)
          = L.dens q beta)) ∧
    -- (5) Upper half-plane 3+3 associate split and 1-to-1 conjugation symmetry for primary primes
    (∀ x : Eisenstein, IsNonRealAssociate x →
      ((InUpperHalfPlane (mulE Unit6.u1.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNeg1.toE x)) ∨
       (InLowerHalfPlane (mulE Unit6.u1.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNeg1.toE x))) ∧
      ((InUpperHalfPlane (mulE Unit6.uW.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNegW.toE x)) ∨
       (InLowerHalfPlane (mulE Unit6.uW.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNegW.toE x))) ∧
      ((InUpperHalfPlane (mulE Unit6.uW2.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNegW2.toE x)) ∨
       (InLowerHalfPlane (mulE Unit6.uW2.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNegW2.toE x)))) ∧
    (∀ q beta x : Eisenstein, IsRealE q → IsRealE beta →
      (InUpperHalfPlane x ↔ InLowerHalfPlane (conjE x)) ∧
      (IsPrimary x ↔ IsPrimary (conjE x)) ∧
      (CongMod q x beta ↔ CongMod q (conjE x) beta) ∧
      normE (conjE x) = normE x) ∧
    -- (6) General number fields: Dirichlet unit-rank dichotomy
    (∀ r1 r2 : Nat, 1 ≤ r1 + 2 * r2 →
      (dirichletUnitRank r1 r2 = 0 ↔ (r1 = 1 ∧ r2 = 0) ∨ (r1 = 0 ∧ r2 = 1)) ∧
      (¬ ((r1 = 1 ∧ r2 = 0) ∨ (r1 = 0 ∧ r2 = 1)) ↔ 1 ≤ dirichletUnitRank r1 r2)) := by
  sorry

end OMA.S_mo_29258
