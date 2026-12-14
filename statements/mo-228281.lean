import Mathlib.Algebra.Order.Field.Basic

/-!
# Cluster Variables for Non-Convex Polygons (MathOverflow #228281)

Formalizes the geometry and combinatorics of Ptolemy diagonal flips on convex
and non-convex simple polygons over an arbitrary ordered field `K`:

1. **Convex pentagon `A₂` cluster algebra**: the 3-term Plücker–Ptolemy
   determinant identity, positivity, explicit Laurent phenomenon, and
   5-periodicity of the `A₂` exchange recurrence `x_{k+2} = (1 + x_{k+1}) / x_k`.
2. **Exact flip criterion**: in two positively oriented triangles sharing a
   diagonal `(a, c)`, the swapped diagonal `(b, d)` properly crosses `(a, c)`
   if and only if the quadrilateral `(a, b, c, d)` is strictly convex.
3. **Deflation dependence of simple pentagons**: explicit simple CCW pentagons
   realizing every attainable triangulation count `5, 3, 2, 1`, including a
   shallow deflation with 3 triangulations whose flip graph has degrees
   `1, 2, 1` (non-regular, hence not a cluster exchange graph), an asymmetric
   deflation with a permanently frozen diagonal (type `A₁`), and a deep rigid
   deflation with 0 flippable diagonals (type `A₀`).
4. **Sharp combinatorial gap and general `n`-gon rigidity**: no simple CCW
   pentagon ever has exactly 4 valid triangulations, and for every `n ≥ 5`
   there exists a simple non-convex CCW `n`-gon whose only internal diagonals
   form a single rigid fan triangulation with 0 flippable diagonals.
-/

namespace OMA.S_mo_228281

/-- 2×2 determinant `a₁ b₂ - a₂ b₁` of two planar vectors. -/
def det2 {K : Type*} [Ring K] (a b : K × K) : K :=
  a.1 * b.2 - a.2 * b.1

/-- The `A₂` pentagon Ptolemy exchange recurrence `x_{k+2} = (1 + x_{k+1}) / x_k`. -/
def a2Seq {K : Type*} [Field K] (x₁ x₂ : K) : ℕ → K
  | 0 => x₁
  | 1 => x₂
  | n + 2 => (1 + a2Seq x₁ x₂ (n + 1)) / a2Seq x₁ x₂ n

/-- Signed doubled area of the triangle `(a, b, c)`. -/
def orient2D {K : Type*} [Ring K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Point `p` lies on the closed line segment from `a` to `b`. -/
def onSeg {K : Type*} [Ring K] [LinearOrder K] (p a b : K × K) : Prop :=
  orient2D a b p = 0 ∧
  min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
  min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

/-- Open line segments `(a, b)` and `(c, d)` cross strictly in their interiors. -/
def segProperIntersect {K : Type*} [Ring K] [LinearOrder K] (a b c d : K × K) : Prop :=
  ((0 < orient2D a b c ∧ orient2D a b d < 0) ∨
   (orient2D a b c < 0 ∧ 0 < orient2D a b d)) ∧
  ((0 < orient2D c d a ∧ orient2D c d b < 0) ∨
   (orient2D c d a < 0 ∧ 0 < orient2D c d b))

/-- Closed line segments `[a, b]` and `[c, d]` share at least one point. -/
def segIntersect {K : Type*} [Ring K] [LinearOrder K] (a b c d : K × K) : Prop :=
  segProperIntersect a b c d ∨
  onSeg c a b ∨ onSeg d a b ∨ onSeg a c d ∨ onSeg b c d

/-- Cyclic successor on `Fin n`. -/
def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 i))⟩

/-- Cyclic predecessor on `Fin n`. -/
def finPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 i))⟩

/-- Sum of a function `Fin n → K` defined recursively without `Finset`. -/
def sumFin {K : Type*} [AddCommMonoid K] : (n : ℕ) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Twice the signed area of a closed polygon `P : Fin n → K × K`. -/
def polyArea2 {K : Type*} [Ring K] {n : ℕ} (P : Fin n → K × K) : K :=
  sumFin n (fun i => det2 (P i) (P (finNext i)))

/-- `P : Fin n → K × K` is a simple, non-degenerate, counterclockwise `n`-gon:
vertices are distinct, no three consecutive vertices are collinear, non-adjacent
edges do not intersect, and the signed area is strictly positive. -/
def IsSimpleCCWPolygon {K : Type*} [Ring K] [LinearOrder K] {n : ℕ}
    (P : Fin n → K × K) : Prop :=
  3 ≤ n ∧
  Function.Injective P ∧
  (∀ i : Fin n, orient2D (P (finPrev i)) (P i) (P (finNext i)) ≠ 0) ∧
  (∀ i j : Fin n, i ≠ j → j ≠ finNext i → i ≠ finNext j →
    ¬ segIntersect (P i) (P (finNext i)) (P j) (P (finNext j))) ∧
  0 < polyArea2 P

/-- A simple CCW polygon has a reflex vertex if some consecutive turn is negative. -/
def HasReflexVertex {K : Type*} [Ring K] [LinearOrder K] {n : ℕ}
    (P : Fin n → K × K) : Prop :=
  ∃ i : Fin n, orient2D (P (finPrev i)) (P i) (P (finNext i)) < 0

/-- Ray `v → q` enters the strict interior angle of a CCW polygon at vertex `v`
between incoming edge `prev → v` and outgoing edge `v → nxt`. -/
def inCCWCone {K : Type*} [Ring K] [LinearOrder K] (prev v nxt q : K × K) : Prop :=
  (0 < orient2D prev v nxt ∧ 0 < orient2D prev v q ∧ 0 < orient2D v nxt q) ∨
  (orient2D prev v nxt < 0 ∧ (0 < orient2D prev v q ∨ 0 < orient2D v nxt q))

/-- Segment `(P i, P j)` is an internal diagonal of a simple CCW polygon `P`:
non-adjacent, strictly inside the interior cones at both endpoints, passing
through no other vertex, and properly crossing no polygon edge. -/
def IsInternalDiag {K : Type*} [Ring K] [LinearOrder K] {n : ℕ}
    (P : Fin n → K × K) (i j : Fin n) : Prop :=
  i ≠ j ∧ j ≠ finNext i ∧ i ≠ finNext j ∧
  inCCWCone (P (finPrev i)) (P i) (P (finNext i)) (P j) ∧
  inCCWCone (P (finPrev j)) (P j) (P (finNext j)) (P i) ∧
  (∀ k : Fin n, k ≠ i → k ≠ j → ¬ onSeg (P k) (P i) (P j)) ∧
  (∀ k : Fin n, k ≠ i → k ≠ j → finNext k ≠ i → finNext k ≠ j →
    ¬ segProperIntersect (P i) (P j) (P k) (P (finNext k)))

/-- The five combinatorial triangulations of a labelled pentagon. -/
inductive PentTriang : Type
  | t02_03
  | t02_24
  | t03_13
  | t13_14
  | t14_24
  deriving DecidableEq

/-- The pair of diagonals defining each combinatorial pentagon triangulation. -/
def pentTriangDiags : PentTriang → (Fin 5 × Fin 5) × (Fin 5 × Fin 5)
  | .t02_03 => ((⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩))
  | .t02_24 => ((⟨0, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩))
  | .t03_13 => ((⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩))
  | .t13_14 => ((⟨1, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩))
  | .t14_24 => ((⟨1, by decide⟩, ⟨4, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩))

/-- A combinatorial pentagon triangulation is valid for `P` when both of its
diagonals are internal diagonals of `P`. -/
def IsValidPentTriang {K : Type*} [Ring K] [LinearOrder K]
    (P : Fin 5 → K × K) (T : PentTriang) : Prop :=
  IsInternalDiag P (pentTriangDiags T).1.1 (pentTriangDiags T).1.2 ∧
  IsInternalDiag P (pentTriangDiags T).2.1 (pentTriangDiags T).2.2

/-- Two valid pentagon triangulations are flip-adjacent when they are distinct
and share a common diagonal. -/
def pentFlipAdj {K : Type*} [Ring K] [LinearOrder K]
    (P : Fin 5 → K × K) (T₁ T₂ : PentTriang) : Prop :=
  IsValidPentTriang P T₁ ∧ IsValidPentTriang P T₂ ∧ T₁ ≠ T₂ ∧
  let d₁ := pentTriangDiags T₁
  let d₂ := pentTriangDiags T₂
  d₁.1 = d₂.1 ∨ d₁.1 = d₂.2 ∨ d₁.2 = d₂.1 ∨ d₁.2 = d₂.2

/-- Number of internal diagonals (out of the 5 diagonals) of a pentagon `P`. -/
noncomputable def pentInternalDiagCount {K : Type*} [Ring K] [LinearOrder K]
    (P : Fin 5 → K × K) : ℕ := by
  classical
  exact
    (if IsInternalDiag P ⟨0, by decide⟩ ⟨2, by decide⟩ then 1 else 0) +
    (if IsInternalDiag P ⟨0, by decide⟩ ⟨3, by decide⟩ then 1 else 0) +
    (if IsInternalDiag P ⟨1, by decide⟩ ⟨3, by decide⟩ then 1 else 0) +
    (if IsInternalDiag P ⟨1, by decide⟩ ⟨4, by decide⟩ then 1 else 0) +
    (if IsInternalDiag P ⟨2, by decide⟩ ⟨4, by decide⟩ then 1 else 0)

/-- Number of valid triangulations of a pentagon `P`. -/
noncomputable def pentTriangCount {K : Type*} [Ring K] [LinearOrder K]
    (P : Fin 5 → K × K) : ℕ := by
  classical
  exact
    (if IsValidPentTriang P .t02_03 then 1 else 0) +
    (if IsValidPentTriang P .t02_24 then 1 else 0) +
    (if IsValidPentTriang P .t03_13 then 1 else 0) +
    (if IsValidPentTriang P .t13_14 then 1 else 0) +
    (if IsValidPentTriang P .t14_24 then 1 else 0)

/-- Flip-graph degree of a triangulation `T` in a pentagon `P`. -/
noncomputable def pentFlipDegree {K : Type*} [Ring K] [LinearOrder K]
    (P : Fin 5 → K × K) (T : PentTriang) : ℕ := by
  classical
  exact
    (if pentFlipAdj P T .t02_03 then 1 else 0) +
    (if pentFlipAdj P T .t02_24 then 1 else 0) +
    (if pentFlipAdj P T .t03_13 then 1 else 0) +
    (if pentFlipAdj P T .t13_14 then 1 else 0) +
    (if pentFlipAdj P T .t14_24 then 1 else 0)

theorem main :
    ∀ (K : Type*) [Field K] [LinearOrder K] [IsOrderedRing K],
    -- Part 1: Universal Plücker–Ptolemy identity & A₂ pentagon cluster algebra
    (∀ a b c d : K × K,
      det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c) ∧
    (∀ x₁ x₂ : K, 0 < x₁ → 0 < x₂ →
      (∀ k : ℕ, 0 < a2Seq x₁ x₂ k) ∧
      a2Seq x₁ x₂ 2 = (1 + x₂) / x₁ ∧
      a2Seq x₁ x₂ 3 = (1 + x₁ + x₂) / (x₁ * x₂) ∧
      a2Seq x₁ x₂ 4 = (1 + x₁) / x₂ ∧
      (∀ k : ℕ, a2Seq x₁ x₂ (k + 5) = a2Seq x₁ x₂ k)) ∧
    -- Part 2: Exact geometric flip criterion for two triangles sharing (a, c)
    (∀ a b c d : K × K, 0 < orient2D a b c → 0 < orient2D a c d →
      (segProperIntersect a c b d ↔
        (0 < orient2D b c d ∧ 0 < orient2D d a b))) ∧
    -- Part 3: Deflation dependence of simple pentagons (5, 3, 2, 1 triangulations)
    (∃ P₅ P₃ P₂ P₁ : Fin 5 → K × K,
      -- P₅: convex pentagon, 5 internal diagonals, 5 triangulations, 2-regular C₅ flip graph
      (IsSimpleCCWPolygon P₅ ∧ ¬ HasReflexVertex P₅ ∧
        pentInternalDiagCount P₅ = 5 ∧ pentTriangCount P₅ = 5 ∧
        (∀ T : PentTriang, IsValidPentTriang P₅ T ∧ pentFlipDegree P₅ T = 2)) ∧
      -- P₃: shallow deflation, 4 internal diagonals, 3 triangulations, non-regular degrees 1, 2, 1
      (IsSimpleCCWPolygon P₃ ∧ HasReflexVertex P₃ ∧
        pentInternalDiagCount P₃ = 4 ∧ pentTriangCount P₃ = 3 ∧
        IsValidPentTriang P₃ .t02_03 ∧ pentFlipDegree P₃ .t02_03 = 1 ∧
        IsValidPentTriang P₃ .t02_24 ∧ pentFlipDegree P₃ .t02_24 = 2 ∧
        IsValidPentTriang P₃ .t14_24 ∧ pentFlipDegree P₃ .t14_24 = 1) ∧
      -- P₂: asymmetric deflation, 3 internal diagonals, 2 triangulations, (0,2) permanently frozen
      (IsSimpleCCWPolygon P₂ ∧ HasReflexVertex P₂ ∧
        pentInternalDiagCount P₂ = 3 ∧ pentTriangCount P₂ = 2 ∧
        IsValidPentTriang P₂ .t02_03 ∧ IsValidPentTriang P₂ .t02_24 ∧
        pentFlipAdj P₂ .t02_03 .t02_24 ∧
        (∀ T : PentTriang, IsValidPentTriang P₂ T →
          (pentTriangDiags T).1 = (⟨0, by decide⟩, ⟨2, by decide⟩) ∨
          (pentTriangDiags T).2 = (⟨0, by decide⟩, ⟨2, by decide⟩))) ∧
      -- P₁: deep deflation, 2 internal diagonals, 1 unique triangulation, 0 flippable diagonals
      (IsSimpleCCWPolygon P₁ ∧ HasReflexVertex P₁ ∧
        pentInternalDiagCount P₁ = 2 ∧ pentTriangCount P₁ = 1 ∧
        IsValidPentTriang P₁ .t02_24 ∧ pentFlipDegree P₁ .t02_24 = 0)) ∧
    -- Part 4: Sharp combinatorial gap (no 4-triangulation pentagon) & general n-gon rigidity
    (∀ P : Fin 5 → K × K,
      pentTriangCount P ≠ 4 ∧
      (pentInternalDiagCount P ≤ 4 → pentTriangCount P ≤ 3)) ∧
    (∀ n : ℕ, 5 ≤ n →
      ∃ P : Fin n → K × K,
        IsSimpleCCWPolygon P ∧ HasReflexVertex P ∧
        (∀ i j : Fin n, i.1 < j.1 →
          (IsInternalDiag P i j ↔ (i.1 = 0 ∧ 2 ≤ j.1 ∧ j.1 ≤ n - 2))) ∧
        (∀ k : Fin n, 2 ≤ k.1 → k.1 ≤ n - 2 →
          orient2D (P (finPrev k)) (P k) (P (finNext k)) < 0)) := by
  sorry

end OMA.S_mo_228281
