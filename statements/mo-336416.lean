import Mathlib.Data.Fintype.BigOperators

/-!
# Combinatorial Curves in Axiomatic Projective Planes (MathOverflow #336416)

Formalizes the core theory of combinatorial projective curves in axiomatic
projective planes, progressing from naive `(k; m)`-arcs to Bose–Qvist oval
theory, Buekenhout abstract conics (involutions), and Manin's combinatorial
cubic curves (CH-quasigroups):

1. **Finite axiomatic projective plane structure**: if a finite axiomatic
   projective plane `P` has a line of size `q + 1` (`q ≥ 2`), then every line
   has `q + 1` points, every point lies on `q + 1` lines, and `|Point| = |Line|
   = q^2 + q + 1`.
2. **Naive combinatorial degree-2 curves (`2`-arcs), Bose's bound, and Qvist's
   nucleus theorem**: every `2`-arc `S` has `|S| ≤ q + 2`; if `q` is odd then
   `|S| ≤ q + 1`; if `q` is even and `|S| = q + 1` (an oval), then all `q + 1`
   tangent lines meet at a unique nucleus `N ∉ S` extending `S` to a
   `(q + 2)`-hyperoval.
3. **Beyond naive arcs — Buekenhout involutions & Manin combinatorial cubics**:
   - Every exterior point `p ∉ S` of an oval `S` induces a canonical involution
     `σ` on `S` pairing secant intersections and fixing tangent contacts.
   - For any totally symmetric quasigroup `(C, ∘)` (the collinearity law of a
     combinatorial cubic) and basepoint `e ∈ C`, chord-tangent addition
     `x +_e y = e ∘ (x ∘ y)` is a commutative loop with inverses; it is an
     abelian group iff `(C, ∘)` satisfies Manin's medial law, in which case
     `x ∘ y = (e ∘ e) -_e (x +_e y)` and every basepoint change `e ∘ (e' ∘ ·)`
     is a group isomorphism.
4. **Sharp realization in classical planes**: explicit axiomatic projective
   planes of order `2` (Fano plane `P²(F₂)`) and order `3` (`P²(F₃)`) realizing
   a `4`-hyperoval (`q + 2`) for even `q = 2` and a `4`-oval (`q + 1`) with no
   `5`-point `2`-arc for odd `q = 3`.
-/

namespace OMA.S_mo_336416

/-- An axiomatic projective plane: a non-degenerate point-line incidence geometry
in which any two distinct points lie on a unique line and any two distinct lines
meet in a unique point. -/
structure AxiomaticProjectivePlane where
  Point : Type
  Line : Type
  Inc : Point → Line → Prop
  join_unique : ∀ p q : Point, p ≠ q → ∃! L : Line, Inc p L ∧ Inc q L
  meet_unique : ∀ L M : Line, L ≠ M → ∃! p : Point, Inc p L ∧ Inc p M
  exists_quadrangle : ∃ a b c d : Point,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ∀ L : Line, ¬ (Inc a L ∧ Inc b L ∧ Inc c L) ∧
      ¬ (Inc a L ∧ Inc b L ∧ Inc d L) ∧
      ¬ (Inc a L ∧ Inc c L ∧ Inc d L) ∧
      ¬ (Inc b L ∧ Inc c L ∧ Inc d L)

/-- The finite set of points incident with line `L`. -/
noncomputable def pointsOn (P : AxiomaticProjectivePlane) [Fintype P.Point]
    (L : P.Line) : Finset P.Point := by
  classical
  exact Finset.univ.filter (fun p => P.Inc p L)

/-- The finite set of lines incident with point `p`. -/
noncomputable def linesThrough (P : AxiomaticProjectivePlane) [Fintype P.Line]
    (p : P.Point) : Finset P.Line := by
  classical
  exact Finset.univ.filter (fun L => P.Inc p L)

/-- A finite axiomatic projective plane `P` has order `q ≥ 2` when some line
contains exactly `q + 1` points. -/
def HasOrder (P : AxiomaticProjectivePlane) [Fintype P.Point] (q : ℕ) : Prop :=
  2 ≤ q ∧ ∃ L : P.Line, (pointsOn P L).card = q + 1

/-- Naive combinatorial degree-`m` curve (`(k; m)`-arc): a finite set of points
meeting every line in at most `m` points. -/
def IsMArc (P : AxiomaticProjectivePlane) (m : ℕ) (S : Finset P.Point) : Prop := by
  classical
  exact ∀ L : P.Line, (S.filter (fun p => P.Inc p L)).card ≤ m

/-- Line `L` is tangent to `S` at `p` if `p ∈ S`, `p ∈ L`, and `L ∩ S = {p}`. -/
def IsTangentAt (P : AxiomaticProjectivePlane) (S : Finset P.Point)
    (p : P.Point) (L : P.Line) : Prop := by
  classical
  exact p ∈ S ∧ P.Inc p L ∧ (S.filter (fun x => P.Inc x L)).card = 1

/-- Three points are collinear in `P` if some line is incident with all three. -/
def IsCollinear3 (P : AxiomaticProjectivePlane) (a b c : P.Point) : Prop :=
  ∃ L : P.Line, P.Inc a L ∧ P.Inc b L ∧ P.Inc c L

/-- A totally symmetric quasigroup `(C, ∘)`, modelling the third-intersection
collinearity operation of a Manin combinatorial cubic curve. -/
structure TotallySymmQuasigroup where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  mul_comm : ∀ x y : Carrier, mul x y = mul y x
  mul_left_cancel_invol : ∀ x y : Carrier, mul x (mul x y) = y

/-- Chord-tangent addition `x +_e y := e ∘ (x ∘ y)` with basepoint `e`. -/
def chAdd (Q : TotallySymmQuasigroup) (e x y : Q.Carrier) : Q.Carrier :=
  Q.mul e (Q.mul x y)

/-- Chord-tangent negation `-_e x := (e ∘ e) ∘ x` with basepoint `e`. -/
def chNeg (Q : TotallySymmQuasigroup) (e x : Q.Carrier) : Q.Carrier :=
  Q.mul (Q.mul e e) x

/-- Manin's medial (entropic) identity `(a ∘ b) ∘ (c ∘ d) = (a ∘ c) ∘ (b ∘ d)`. -/
def IsMedial (Q : TotallySymmQuasigroup) : Prop :=
  ∀ a b c d : Q.Carrier,
    Q.mul (Q.mul a b) (Q.mul c d) = Q.mul (Q.mul a c) (Q.mul b d)

theorem main :
    -- Part 1: Finite axiomatic projective plane structure of order q ≥ 2
    (∀ (P : AxiomaticProjectivePlane) [Fintype P.Point] [Fintype P.Line] (q : ℕ),
      HasOrder P q →
      (∀ L : P.Line, (pointsOn P L).card = q + 1) ∧
      (∀ p : P.Point, (linesThrough P p).card = q + 1) ∧
      Fintype.card P.Point = q ^ 2 + q + 1 ∧
      Fintype.card P.Line = q ^ 2 + q + 1) ∧
    -- Part 2: Bose's sharp upper bound on 2-arcs and Qvist's nucleus theorem
    (∀ (P : AxiomaticProjectivePlane) [Fintype P.Point] [Fintype P.Line] (q : ℕ),
      HasOrder P q →
      ∀ S : Finset P.Point, IsMArc P 2 S →
        S.card ≤ q + 2 ∧
        (q % 2 = 1 → S.card ≤ q + 1) ∧
        (q % 2 = 0 → S.card = q + 1 →
          ∃! N : P.Point, N ∉ S ∧
            (∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → P.Inc N L) ∧
            IsMArc P 2 (by classical exact insert N S))) ∧
    -- Part 3A: Buekenhout oval involutions induced by exterior points
    (∀ (P : AxiomaticProjectivePlane) [Fintype P.Point] [Fintype P.Line] (q : ℕ),
      HasOrder P q →
      ∀ S : Finset P.Point, IsMArc P 2 S → S.card = q + 1 →
      ∀ p : P.Point, p ∉ S →
        ∃ σ : P.Point → P.Point,
          (∀ x ∈ S, σ x ∈ S) ∧
          (∀ x ∈ S, σ (σ x) = x) ∧
          (∀ x ∈ S, IsCollinear3 P p x (σ x)) ∧
          (∀ x ∈ S, σ x = x ↔ ∃ L : P.Line, P.Inc p L ∧ IsTangentAt P S x L)) ∧
    -- Part 3B: Manin's theorem on combinatorial cubic curves (CH-quasigroups)
    (∀ (Q : TotallySymmQuasigroup) (e : Q.Carrier),
      (∀ x y : Q.Carrier, chAdd Q e x y = chAdd Q e y x) ∧
      (∀ x : Q.Carrier, chAdd Q e x e = x) ∧
      (∀ x : Q.Carrier, chAdd Q e x (chNeg Q e x) = e) ∧
      ((∀ x y z : Q.Carrier,
          chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) ↔ IsMedial Q) ∧
      (IsMedial Q →
        (∀ x y : Q.Carrier,
          Q.mul x y = chAdd Q e (Q.mul e e) (chNeg Q e (chAdd Q e x y))) ∧
        (∀ e' : Q.Carrier,
          let φ : Q.Carrier → Q.Carrier := fun x => Q.mul e (Q.mul e' x)
          Function.Bijective φ ∧
          ∀ x y : Q.Carrier, φ (chAdd Q e x y) = chAdd Q e' (φ x) (φ y)))) ∧
    -- Part 4: Sharp realization in the Fano plane P²(F₂) and P²(F₃)
    (∃ (P₂ : AxiomaticProjectivePlane) (_ : Fintype P₂.Point) (_ : Fintype P₂.Line),
      HasOrder P₂ 2 ∧
      ∃ S : Finset P₂.Point, IsMArc P₂ 2 S ∧ S.card = 4) ∧
    (∃ (P₃ : AxiomaticProjectivePlane) (_ : Fintype P₃.Point) (_ : Fintype P₃.Line),
      HasOrder P₃ 3 ∧
      (∃ S : Finset P₃.Point, IsMArc P₃ 2 S ∧ S.card = 4) ∧
      (∀ S : Finset P₃.Point, IsMArc P₃ 2 S → S.card ≤ 4)) := by
  sorry

end OMA.S_mo_336416
