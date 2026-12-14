import Mathlib.Init

/-!
# MathOverflow 376233: Binary quartic forms with vanishing invariants: ring theoretic interpretation

We formalize the exact algebra of integral binary quartic forms
$F(x, y) = a_4 x^4 + a_3 x^3 y + a_2 x^2 y^2 + a_1 x y^3 + a_0 y^4 \in \mathbb{Z}[x, y]$,
their $\mathrm{GL}_2(\mathbb{Z})$ substitution action, relative invariants $I(F)$ and $J(F)$,
Wood–Nakagawa quartic ring $R_F$ with explicit $4$-dimensional $\mathbb{Z}$-basis
multiplication table, and monogenic cubic resolvent ring $S_F = \mathbb{Z}[u]/(C_F(u))$.

The main theorem establishes:
1. Exact $\mathrm{GL}_2$ relative invariance of $I(F)$ (weight $4$) and $J(F)$ (weight $6$),
   and exact $\mathrm{GL}_2(\mathbb{Z})$ invariance when $\det M = \pm 1$.
2. Ring axioms (commutativity, associativity, unitality, distributivity) for Wood's
   quartic ring $R_F$ and its monogenic cubic resolvent ring $S_F$ for all $F$.
3. Discriminant-preserving identity: $27 \cdot \mathrm{disc}(R_F) = 27 \cdot \mathrm{disc}(S_F) =
   4 I(F)^3 - J(F)^2$.
4. Exact depressed-cubic & trace-pairing laws for the trace-zero generator
   $t = 3 u - a_2 \in S_F$: $\mathrm{Tr}_{S_F}(t) = 0$, $\mathrm{Tr}_{S_F}(t^2) = 6 I(F)$,
   $\mathrm{Tr}_{S_F}(t^3) = -3 J(F)$, and $t^3 - 3 I(F) t + J(F) \cdot 1 = 0$ in $S_F$.
5. Ring-theoretic characterizations of vanishing invariants:
   - $I(F) = 0$ ($j = 0$ locus) $\iff \mathrm{Tr}_{S_F}(t^2) = 0 \iff t^3 + J(F) \cdot 1 = 0$
     (pure cubic resolvent), forcing $27 \cdot \mathrm{disc}(R_F) = -J(F)^2 \le 0$;
   - $J(F) = 0$ ($j = 1728$ locus) $\iff \mathrm{Tr}_{S_F}(t^3) = 0 \iff t (t^2 - 3 I(F) \cdot 1) = 0$
     (reducible / odd cubic resolvent), forcing $27 \cdot \mathrm{disc}(R_F) = 4 I(F)^3$;
   - $I(F) = 0 \land J(F) = 0 \iff t^3 = 0$ in $S_F$ (nilpotent trace-zero generator).
6. Concrete arithmetic witnesses for $I = 0$ ($x^4 + x y^3$) and $J = 0$ ($x^4 + y^4$).
-/

namespace OMA.S_mo_376233

/-- An integral binary quartic form `a4 x^4 + a3 x^3 y + a2 x^2 y^2 + a1 x y^3 + a0 y^4`. -/
structure BinaryQuartic where
  a4 : Int
  a3 : Int
  a2 : Int
  a1 : Int
  a0 : Int

/-- An integral `2 × 2` matrix `[[m1, m2], [m3, m4]]`. -/
structure Mat2 where
  m1 : Int
  m2 : Int
  m3 : Int
  m4 : Int

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det (M : Mat2) : Int := M.m1 * M.m4 - M.m2 * M.m3

/-- Substitution action `F_M(x, y) = F(m1 x + m2 y, m3 x + m4 y)` on binary quartics. -/
def actMat2 (M : Mat2) (F : BinaryQuartic) : BinaryQuartic where
  a4 := F.a4 * M.m1 ^ 4 + F.a3 * M.m1 ^ 3 * M.m3 + F.a2 * M.m1 ^ 2 * M.m3 ^ 2 +
        F.a1 * M.m1 * M.m3 ^ 3 + F.a0 * M.m3 ^ 4
  a3 := 4 * F.a4 * M.m1 ^ 3 * M.m2 +
        F.a3 * (3 * M.m1 ^ 2 * M.m2 * M.m3 + M.m1 ^ 3 * M.m4) +
        F.a2 * (2 * M.m1 * M.m2 * M.m3 ^ 2 + 2 * M.m1 ^ 2 * M.m3 * M.m4) +
        F.a1 * (M.m2 * M.m3 ^ 3 + 3 * M.m1 * M.m3 ^ 2 * M.m4) +
        4 * F.a0 * M.m3 ^ 3 * M.m4
  a2 := 6 * F.a4 * M.m1 ^ 2 * M.m2 ^ 2 +
        F.a3 * (3 * M.m1 * M.m2 ^ 2 * M.m3 + 3 * M.m1 ^ 2 * M.m2 * M.m4) +
        F.a2 * (M.m2 ^ 2 * M.m3 ^ 2 + 4 * M.m1 * M.m2 * M.m3 * M.m4 + M.m1 ^ 2 * M.m4 ^ 2) +
        F.a1 * (3 * M.m2 * M.m3 ^ 2 * M.m4 + 3 * M.m1 * M.m3 * M.m4 ^ 2) +
        6 * F.a0 * M.m3 ^ 2 * M.m4 ^ 2
  a1 := 4 * F.a4 * M.m1 * M.m2 ^ 3 +
        F.a3 * (M.m2 ^ 3 * M.m3 + 3 * M.m1 * M.m2 ^ 2 * M.m4) +
        F.a2 * (2 * M.m2 ^ 2 * M.m3 * M.m4 + 2 * M.m1 * M.m2 * M.m4 ^ 2) +
        F.a1 * (3 * M.m2 * M.m3 * M.m4 ^ 2 + M.m1 * M.m4 ^ 3) +
        4 * F.a0 * M.m3 * M.m4 ^ 3
  a0 := F.a4 * M.m2 ^ 4 + F.a3 * M.m2 ^ 3 * M.m4 + F.a2 * M.m2 ^ 2 * M.m4 ^ 2 +
        F.a1 * M.m2 * M.m4 ^ 3 + F.a0 * M.m4 ^ 4

/-- The weight-4 `GL_2`-relative invariant `I(F) = 12 a4 a0 - 3 a3 a1 + a2^2`. -/
def invI (F : BinaryQuartic) : Int :=
  12 * F.a4 * F.a0 - 3 * F.a3 * F.a1 + F.a2 ^ 2

/-- The weight-6 `GL_2`-relative invariant `J(F)`. -/
def invJ (F : BinaryQuartic) : Int :=
  72 * F.a4 * F.a2 * F.a0 + 9 * F.a3 * F.a2 * F.a1 -
  27 * F.a4 * F.a1 ^ 2 - 27 * F.a0 * F.a3 ^ 2 - 2 * F.a2 ^ 3

/-- Element of Wood's quartic ring `R_F` in the integral basis `(1, ζ_1, ζ_2, ζ_3)`. -/
structure QuarticElem where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int

/-- Addition in Wood's quartic ring `R_F`. -/
def QuarticElem.add (x y : QuarticElem) : QuarticElem :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

/-- Multiplicative identity `1` in `R_F`. -/
def QuarticElem.one : QuarticElem := ⟨1, 0, 0, 0⟩

/-- Multiplication in Wood's quartic ring `R_F` associated to `F`. -/
def quarticMul (F : BinaryQuartic) (x y : QuarticElem) : QuarticElem where
  c0 := x.c0 * y.c0 -
        F.a4 * F.a0 * (x.c1 * y.c3 + x.c3 * y.c1 + x.c2 * y.c2) -
        F.a3 * F.a0 * (x.c2 * y.c3 + x.c3 * y.c2) -
        F.a2 * F.a0 * (x.c3 * y.c3)
  c1 := x.c0 * y.c1 + x.c1 * y.c0 -
        F.a3 * (x.c1 * y.c1) -
        F.a2 * (x.c1 * y.c2 + x.c2 * y.c1) -
        F.a1 * (x.c1 * y.c3 + x.c3 * y.c1 + x.c2 * y.c2) -
        F.a0 * (x.c2 * y.c3 + x.c3 * y.c2)
  c2 := x.c0 * y.c2 + x.c2 * y.c0 +
        F.a4 * (x.c1 * y.c1) -
        F.a2 * (x.c2 * y.c2) -
        F.a1 * (x.c2 * y.c3 + x.c3 * y.c2) -
        F.a0 * (x.c3 * y.c3)
  c3 := x.c0 * y.c3 + x.c3 * y.c0 +
        F.a4 * (x.c1 * y.c2 + x.c2 * y.c1) +
        F.a3 * (x.c2 * y.c2) -
        F.a1 * (x.c3 * y.c3)

/-- Trace of an element `x ∈ R_F` as the trace of left multiplication by `x`. -/
def quarticTrace (F : BinaryQuartic) (x : QuarticElem) : Int :=
  4 * x.c0 - F.a3 * x.c1 - 2 * F.a2 * x.c2 - 3 * F.a1 * x.c3

/-- Determinant of a `4 × 4` integer matrix given row-by-row. -/
def det4 (r0 r1 r2 r3 : QuarticElem) : Int :=
  let d3 (a b c d e f g h i : Int) : Int :=
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
  r0.c0 * d3 r1.c1 r1.c2 r1.c3 r2.c1 r2.c2 r2.c3 r3.c1 r3.c2 r3.c3 -
  r0.c1 * d3 r1.c0 r1.c2 r1.c3 r2.c0 r2.c2 r2.c3 r3.c0 r3.c2 r3.c3 +
  r0.c2 * d3 r1.c0 r1.c1 r1.c3 r2.c0 r2.c1 r2.c3 r3.c0 r3.c1 r3.c3 -
  r0.c3 * d3 r1.c0 r1.c1 r1.c2 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2

/-- Discriminant of Wood's quartic ring `R_F`: `det(Tr(ζ_i ζ_j))_{0 ≤ i, j ≤ 3}`. -/
def quarticDisc (F : BinaryQuartic) : Int :=
  let b : Fin 4 → QuarticElem := fun i =>
    match i.val with
    | 0 => ⟨1, 0, 0, 0⟩
    | 1 => ⟨0, 1, 0, 0⟩
    | 2 => ⟨0, 0, 1, 0⟩
    | _ => ⟨0, 0, 0, 1⟩
  let row (i : Fin 4) : QuarticElem :=
    ⟨quarticTrace F (quarticMul F (b i) (b ⟨0, by omega⟩)),
     quarticTrace F (quarticMul F (b i) (b ⟨1, by omega⟩)),
     quarticTrace F (quarticMul F (b i) (b ⟨2, by omega⟩)),
     quarticTrace F (quarticMul F (b i) (b ⟨3, by omega⟩))⟩
  det4 (row ⟨0, by omega⟩) (row ⟨1, by omega⟩) (row ⟨2, by omega⟩) (row ⟨3, by omega⟩)

/-- Element of the monogenic cubic resolvent ring `S_F = ℤ[u]/(C_F(u))` in basis `(1, u, u^2)`. -/
structure CubicElem where
  d0 : Int
  d1 : Int
  d2 : Int

/-- Addition in the monogenic cubic resolvent ring `S_F`. -/
def CubicElem.add (x y : CubicElem) : CubicElem :=
  ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩

/-- Scalar multiplication by an integer in `S_F`. -/
def CubicElem.smul (k : Int) (x : CubicElem) : CubicElem :=
  ⟨k * x.d0, k * x.d1, k * x.d2⟩

/-- Multiplicative identity `1` in `S_F`. -/
def CubicElem.one : CubicElem := ⟨1, 0, 0⟩

/-- The trace-centered generator `t = 3 u - a2` in `S_F`. -/
def centeredGen (F : BinaryQuartic) : CubicElem := ⟨-F.a2, 3, 0⟩

/-- Multiplication in the monogenic cubic resolvent ring `S_F = ℤ[u]/(C_F(u))`,
    where `C_F(u) = u^3 - a2 u^2 + (a3 a1 - 4 a4 a0) u - (a4 a1^2 + a0 a3^2 - 4 a4 a2 a0)`. -/
def cubicMul (F : BinaryQuartic) (x y : CubicElem) : CubicElem :=
  let p2 := -F.a2
  let p1 := F.a3 * F.a1 - 4 * F.a4 * F.a0
  let p0 := -(F.a4 * F.a1 ^ 2 + F.a0 * F.a3 ^ 2 - 4 * F.a4 * F.a2 * F.a0)
  let c0 := x.d0 * y.d0
  let c1 := x.d0 * y.d1 + x.d1 * y.d0
  let c2 := x.d0 * y.d2 + x.d1 * y.d1 + x.d2 * y.d0
  let c3 := x.d1 * y.d2 + x.d2 * y.d1
  let c4 := x.d2 * y.d2
  ⟨c0 - c3 * p0 + c4 * p2 * p0,
   c1 - c3 * p1 + c4 * (p2 * p1 - p0),
   c2 - c3 * p2 + c4 * (p2 * p2 - p1)⟩

/-- Trace of an element `x ∈ S_F` as the trace of left multiplication by `x`. -/
def cubicTrace (F : BinaryQuartic) (x : CubicElem) : Int :=
  let p2 := -F.a2
  let p1 := F.a3 * F.a1 - 4 * F.a4 * F.a0
  3 * x.d0 - p2 * x.d1 + (p2 * p2 - 2 * p1) * x.d2

/-- Discriminant of the monogenic cubic resolvent ring `S_F`. -/
def cubicDisc (F : BinaryQuartic) : Int :=
  let b0 : CubicElem := ⟨1, 0, 0⟩
  let b1 : CubicElem := ⟨0, 1, 0⟩
  let b2 : CubicElem := ⟨0, 0, 1⟩
  let t (x y : CubicElem) := cubicTrace F (cubicMul F x y)
  let m00 := t b0 b0; let m01 := t b0 b1; let m02 := t b0 b2
  let m10 := t b1 b0; let m11 := t b1 b1; let m12 := t b1 b2
  let m20 := t b2 b0; let m21 := t b2 b1; let m22 := t b2 b2
  m00 * (m11 * m22 - m12 * m21) -
  m01 * (m10 * m22 - m12 * m20) +
  m02 * (m10 * m21 - m11 * m20)

/-- `GL_2`-invariance, Wood quartic ring axioms, cubic resolvent trace/discriminant laws,
    ring-theoretic characterizations of `I = 0` (`j = 0`) and `J = 0` (`j = 1728`),
    and concrete witnesses for MO 376233. -/
theorem main :
    (∀ (M : Mat2) (F : BinaryQuartic),
      invI (actMat2 M F) = M.det ^ 4 * invI F ∧
      invJ (actMat2 M F) = M.det ^ 6 * invJ F) ∧
    (∀ (M : Mat2) (F : BinaryQuartic),
      M.det = 1 ∨ M.det = -1 →
      invI (actMat2 M F) = invI F ∧
      invJ (actMat2 M F) = invJ F ∧
      quarticDisc (actMat2 M F) = quarticDisc F) ∧
    (∀ (F : BinaryQuartic) (x y z : QuarticElem),
      quarticMul F x y = quarticMul F y x ∧
      quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) ∧
      quarticMul F QuarticElem.one x = x ∧
      quarticMul F x (y.add z) = (quarticMul F x y).add (quarticMul F x z)) ∧
    (∀ (F : BinaryQuartic) (x y z : CubicElem),
      cubicMul F x y = cubicMul F y x ∧
      cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) ∧
      cubicMul F CubicElem.one x = x ∧
      cubicMul F x (y.add z) = (cubicMul F x y).add (cubicMul F x z)) ∧
    (∀ F : BinaryQuartic,
      27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 ∧
      cubicDisc F = quarticDisc F) ∧
    (∀ F : BinaryQuartic,
      let t := centeredGen F
      let t2 := cubicMul F t t
      let t3 := cubicMul F t2 t
      cubicTrace F t = 0 ∧
      cubicTrace F t2 = 6 * invI F ∧
      cubicTrace F t3 = -3 * invJ F ∧
      t3.add (CubicElem.smul (-3 * invI F) t) = CubicElem.smul (-invJ F) CubicElem.one) ∧
    (∀ F : BinaryQuartic,
      let t := centeredGen F
      let t2 := cubicMul F t t
      let t3 := cubicMul F t2 t
      (invI F = 0 ↔ cubicTrace F t2 = 0) ∧
      (invI F = 0 ↔ t3 = CubicElem.smul (-invJ F) CubicElem.one) ∧
      (invI F = 0 → 27 * quarticDisc F = -(invJ F ^ 2) ∧ 27 * quarticDisc F ≤ 0)) ∧
    (∀ F : BinaryQuartic,
      let t := centeredGen F
      let t2 := cubicMul F t t
      let t3 := cubicMul F t2 t
      (invJ F = 0 ↔ cubicTrace F t3 = 0) ∧
      (invJ F = 0 ↔ cubicMul F t (t2.add (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨0, 0, 0⟩) ∧
      (invJ F = 0 → 27 * quarticDisc F = 4 * invI F ^ 3)) ∧
    (∀ F : BinaryQuartic,
      let t := centeredGen F
      let t3 := cubicMul F (cubicMul F t t) t
      (invI F = 0 ∧ invJ F = 0) ↔ t3 = ⟨0, 0, 0⟩) ∧
    ((let F1 : BinaryQuartic := ⟨1, 0, 0, 1, 0⟩
      invI F1 = 0 ∧ invJ F1 = -27 ∧ quarticDisc F1 = -27 ∧
      cubicMul F1 (cubicMul F1 (centeredGen F1) (centeredGen F1)) (centeredGen F1) =
        CubicElem.smul 27 CubicElem.one) ∧
     (let F2 : BinaryQuartic := ⟨1, 0, 0, 0, 1⟩
      invI F2 = 12 ∧ invJ F2 = 0 ∧ quarticDisc F2 = 256 ∧
      cubicMul F2 (centeredGen F2)
        ((cubicMul F2 (centeredGen F2) (centeredGen F2)).add (CubicElem.smul (-36) CubicElem.one)) =
        ⟨0, 0, 0⟩)) := by
  sorry

end OMA.S_mo_376233
