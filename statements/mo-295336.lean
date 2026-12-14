import Mathlib.Algebra.Field.Defs

/-!
# Genus Zero Diophantine Equations and Infinite Valuations (MO 295336)

For an affine genus-0 curve `C : f(X, Y) = 0` with homogenization `F(X, Y, Z) = 0`,
Poulakis defines `C_∞` as the set of discrete valuation rings of `ℚ̄(C)`
dominating the local ring `𝒪_P(C)` at a point at infinity `P = (x : y : 0) ∈ C`.
MO 295336 asks how to compute `C_∞` for any genus-0 curve and why `|C_∞|` can
differ from the number of projective points at infinity (Poulakis's correction
to Silverman).

We formalize the complete concrete theory and explicit Diophantine witnesses:
1. **Computing `C_∞` via rational parametrization**:
   For a birational parametrization `ν(u : v) = (P(u, v) : Q(u, v) : R(u, v))`
   of a genus-0 curve `F(X, Y, Z) = 0`, the places in `C_∞` are precisely the
   distinct projective roots of the denominator `R(u, v) = 0` (the poles of
   `(X(t), Y(t))`), each mapping under `ν` (after cancelling common factors) to
   a point at infinity on `C`.
2. **Smooth-at-infinity benchmark — Pell conic `X² - 2 Y² = 1`**:
   Homogenization `F_pell(X, Y, Z) = X² - 2 Y² - Z²` is parametrized by
   `(u² + 2 v² : 2 u v : u² - 2 v²)`. Over any field `k` (`2 ≠ 0`) with
   `s² = 2`, there are **2** distinct projective points at infinity `(±s : 1 : 0)`
   and **2** distinct infinite valuations `(±s : 1) ∈ C_∞`, matching the
   infinite Pell family `(x_n, y_n) ∈ ℤ²` with `x_n² - 2 y_n² = 1` and
   `x_n < x_{n+1}`.
3. **Singular-at-infinity witness — `Y² = X² (2 X² + 1)` (`|C_∞| = 2 > 1`)**:
   Homogenization `F_tac(X, Y, Z) = 2 X⁴ + X² Z² - Y² Z²` has:
   - a degree-4 rational parametrization
     `(2 u v (u² - 2 v²) : 2 u v (u² + 2 v²) : (u² - 2 v²)²)` with explicit
     birational inverse `t = (Y + X) / X² = u / v`, confirming genus `0`;
   - **only 1** projective point at infinity `(0 : 1 : 0)` (every nonzero
     solution to `F_tac(X, Y, 0) = 0` has `X = 0`);
   - yet **2** distinct infinite valuations `(±s : 1) ∈ C_∞` (distinct roots
     of `R(u, v) = (u² - 2 v²)² = 0` over any field with `2 ≠ 0, s² = 2`);
   - **infinitely many** distinct integer solutions `(X_n, Y_n) = (y_n, y_n x_n)`
     satisfying `Y_n² = X_n² (2 X_n² + 1)` and `X_n < X_{n+1}`, concretely
     illustrating Poulakis's correction of Silverman.
-/

namespace OMA.S_mo_295336

/-- Projective equivalence of nonzero pairs `(u₁, v₁) ~ (u₂, v₂)` in `ℙ¹(k)`:
`u₁ v₂ = u₂ v₁`. -/
def projEq1 {k : Type} [CommRing k] (p q : k × k) : Prop :=
  p.1 * q.2 = q.1 * p.2

/-- Projective equivalence of nonzero triples in `ℙ²(k)` via pairwise cross-products. -/
def projEq2 {k : Type} [CommRing k] (p q : k × k × k) : Prop :=
  p.1 * q.2.1 = q.1 * p.2.1 ∧
  p.1 * q.2.2 = q.1 * p.2.2 ∧
  p.2.1 * q.2.2 = q.2.1 * p.2.2

/-- Homogenized Pell conic `F_pell(X, Y, Z) = X² - 2 Y² - Z²`. -/
def pellHom {R : Type} [CommRing R] (X Y Z : R) : R :=
  X * X - 2 * (Y * Y) - Z * Z

/-- Rational parametrization of `F_pell`: `(u² + 2 v², 2 u v, u² - 2 v²)`. -/
def pellParam {R : Type} [CommRing R] (u v : R) : R × R × R :=
  (u * u + 2 * (v * v), 2 * u * v, u * u - 2 * (v * v))

/-- Homogenized singular genus-0 curve `F_tac(X, Y, Z) = 2 X⁴ + X² Z² - Y² Z²`
(affine equation `Y² = X² (2 X² + 1)`). -/
def tacHom {R : Type} [CommRing R] (X Y Z : R) : R :=
  2 * (X * X * X * X) + (X * X) * (Z * Z) - (Y * Y) * (Z * Z)

/-- Rational parametrization of `F_tac`:
`P = 2 u v (u² - 2 v²)`, `Q = 2 u v (u² + 2 v²)`, `R = (u² - 2 v²)²`. -/
def tacParam {R : Type} [CommRing R] (u v : R) : R × R × R :=
  (2 * u * v * (u * u - 2 * (v * v)),
   2 * u * v * (u * u + 2 * (v * v)),
   (u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))

/-- Integer Pell sequence `(x_n, y_n)` solving `x_n² - 2 y_n² = 1`:
`(x_0, y_0) = (1, 0)`, `(x_{n+1}, y_{n+1}) = (3 x_n + 4 y_n, 2 x_n + 3 y_n)`. -/
def pellSeq : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
      let p := pellSeq n
      (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

/-- Integer solution family `(X_n, Y_n) = (y_n, y_n x_n)` on `Y² = X² (2 X² + 1)`. -/
def tacIntSeq (n : Nat) : Int × Int :=
  let p := pellSeq n
  (p.2, p.2 * p.1)

/-- Complete formalization of MO 295336 (*Genus Zero Diophantine Equations and
Infinite Valuations*):
1. Pell conic `X² - 2 Y² = 1` (smooth at infinity): algebraic parametrization
   identity, exact count of 2 distinct projective points at infinity matching
   the 2 distinct infinite valuations in `C_∞`, and strictly increasing infinite
   integer solution family.
2. Singular genus-0 curve `Y² = X² (2 X² + 1)` (tacnode at infinity): algebraic
   parametrization identity, explicit birational inverse `t = (Y + X) / X² = u / v`,
   **uniqueness** of the projective point at infinity `(0 : 1 : 0)`, yet **2**
   distinct infinite valuations `(±s : 1) ∈ C_∞`, and a strictly increasing
   infinite integer solution family `(X_n, Y_n)`. -/
theorem main :
    -- Part 1: Pell conic X² - 2 Y² = 1 (smooth at infinity: |C_∞| = 2 = #(C ∩ {Z = 0}))
    ((∀ (R : Type) [CommRing R] (u v : R),
        let p := pellParam u v
        pellHom p.1 p.2.1 p.2.2 = 0) ∧
      (∀ (k : Type) [Field k] (s : k), (2 : k) ≠ 0 → s * s = 2 →
        -- Exactly 2 distinct projective points at infinity on F_pell = 0
        (¬ projEq2 (s, (1 : k), (0 : k)) (-s, 1, 0)) ∧
        (∀ X Y : k, (X ≠ 0 ∨ Y ≠ 0) → pellHom X Y 0 = 0 →
          projEq2 (X, Y, 0) (s, 1, 0) ∨ projEq2 (X, Y, 0) (-s, 1, 0)) ∧
        -- Exactly 2 distinct infinite valuations (roots of R(u, v) = u² - 2 v² = 0)
        (¬ projEq1 (s, (1 : k)) (-s, 1)) ∧
        (∀ u v : k, (u ≠ 0 ∨ v ≠ 0) → (pellParam u v).2.2 = 0 →
          projEq1 (u, v) (s, 1) ∨ projEq1 (u, v) (-s, 1))) ∧
      -- Infinitely many integer solutions to X² - 2 Y² = 1
      (∀ n : Nat,
        (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧
        (pellSeq n).1 < (pellSeq (n + 1)).1)) ∧
    -- Part 2: Singular genus-0 curve Y² = X² (2 X² + 1) (|C_∞| = 2 > 1 = #(C ∩ {Z = 0}))
    ((∀ (R : Type) [CommRing R] (u v : R),
        let p := tacParam u v
        tacHom p.1 p.2.1 p.2.2 = 0) ∧
      -- Explicit birational inverse t = (Y + X) / X² = u / v (confirming k(C) = k(t))
      (∀ (k : Type) [Field k] (u v : k),
        (2 : k) ≠ 0 → u ≠ 0 → v ≠ 0 → u * u - 2 * (v * v) ≠ 0 →
        let p := tacParam u v
        let X := p.1 * p.2.2⁻¹
        let Y := p.2.1 * p.2.2⁻¹
        (Y + X) * (X * X)⁻¹ = u * v⁻¹) ∧
      -- ONLY ONE projective point at infinity: (0 : 1 : 0)
      (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
        tacHom (0 : k) 1 0 = 0 ∧
        ∀ X Y : k, (X ≠ 0 ∨ Y ≠ 0) → tacHom X Y 0 = 0 →
          projEq2 (X, Y, 0) (0, 1, 0)) ∧
      -- YET TWO distinct infinite valuations (roots of R(u, v) = (u² - 2 v²)² = 0)
      (∀ (k : Type) [Field k] (s : k), (2 : k) ≠ 0 → s * s = 2 →
        (tacParam s 1).2.2 = 0 ∧ (tacParam (-s) 1).2.2 = 0 ∧
        (¬ projEq1 (s, (1 : k)) (-s, 1)) ∧
        (∀ u v : k, (u ≠ 0 ∨ v ≠ 0) → (tacParam u v).2.2 = 0 →
          projEq1 (u, v) (s, 1) ∨ projEq1 (u, v) (-s, 1))) ∧
      -- Infinitely many distinct integer solutions to Y² = X² (2 X² + 1)
      (∀ n : Nat,
        (tacIntSeq n).2 * (tacIntSeq n).2 =
          (tacIntSeq n).1 * (tacIntSeq n).1 * (2 * ((tacIntSeq n).1 * (tacIntSeq n).1) + 1) ∧
        (tacIntSeq n).1 < (tacIntSeq (n + 1)).1)) := by
  sorry

end OMA.S_mo_295336
