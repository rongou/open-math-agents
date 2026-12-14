import Mathlib.Algebra.Ring.Defs

/-!
# Combinatorial Tree Models for Free Moment and Free Cumulant Partition Polynomials

Formalizes the algebraic and combinatorial correspondence between formal free moments
`M(x) = x + m_1 x^2 + m_2 x^3 + ...` and formal free cumulants
`C(x) = 1 + c_1 x + c_2 x^2 + ...` in free probability theory (MathOverflow 412573,
A134264 / A133437 / Speicher–Voiculescu–Lagrange inversion):

1. **Voiculescu–Lagrange functional equivalence and bijection** over any commutative ring `R`:
   the functional equation `M(x) = x · C(M(x))` is equivalent to compositional inversion
   `O(M(x)) = x` with `O(x) · C(x) = x` (so `C(x) = x / M^{(-1)}(x)`), and determines a unique
   bijection between formal moment series (`m 0 = 1`) and formal cumulant series (`c 0 = 1`).
2. **Forward combinatorial model (Rooted Plane Trees / A134264)**:
   for every `n : Nat`, `m n` equals the sum over all rooted plane trees `T` with `n` edges
   (`planeTreesOfSize n`) of `∏_{v ∈ V(T)} c (deg v)`.
3. **Inverse combinatorial model (Full Plane Trees / Associahedron Trees A133437 & Forests)**:
   - The shifted compositional inverse `A(x) = M^{(-1)}(x) / x` has coefficients `a n` equal for
     every `n : Nat` to the signed sum over all full plane trees `T` of rank `n`
     (`fullTreesOfRank n`, every internal vertex having degree `d ≥ 2` weighted by `-m (d - 1)`).
   - The free cumulant `c n` (`n ≥ 1`) in terms of the free moments equals the exact forest sum
     `∑_{k=1}^n m_k ∑_{(T_1,...,T_k) ∈ fullForests(k, n-k)} ∏_{j=1}^k w(m, T_j)`.
4. **Explicit degree 1–4 partition polynomials & Free-Poisson / Catalan specialization**:
   - Exact degree 1–4 expansions for `m_1..m_4` in terms of `c_1..c_4`, `a_1..a_4` in terms of
     `m_1..m_4`, and `c_1..c_4` in terms of `m_1..m_4`.
   - When `c_n = 1` for all `n`, `m_n = (planeTreesOfSize n).length` (the `n`-th Catalan number)
     for all `n`, while `a_1 = -1` and `a_n = 0` for all `n ≥ 2` (`M^{(-1)}(x) = x - x^2`).
-/

namespace OMA.S_mo_412573

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in a commutative ring `R`. -/
def finRangeSum {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finRangeSum n f + f n

/-- Sum of a list of elements in a commutative ring `R`. -/
def listSum {R : Type} [CommRing R] : List R → R
  | [] => 0
  | x :: xs => x + listSum xs

/-- Multiplicative identity formal power series `1`. -/
def fpsOne {R : Type} [CommRing R] : Nat → R
  | 0 => 1
  | _ + 1 => 0

/-- The indeterminate formal power series `x`. -/
def fpsX {R : Type} [CommRing R] : Nat → R
  | 1 => 1
  | _ => 0

/-- Shift of a formal power series: `(fpsShift f)(x) = x · f(x)`. -/
def fpsShift {R : Type} [CommRing R] (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => f n

/-- Cauchy product of formal power series `f, g : Nat → R`. -/
def fpsMul {R : Type} [CommRing R] (f g : Nat → R) (n : Nat) : R :=
  finRangeSum (n + 1) (fun i => f i * g (n - i))

/-- Nonnegative integer power `f^k` of a formal power series. -/
def fpsPow {R : Type} [CommRing R] (f : Nat → R) : Nat → Nat → R
  | 0 => fpsOne
  | k + 1 => fpsMul (fpsPow f k) f

/-- Formal power series composition `(f ∘ g)(x) = ∑_{k ≥ 0} f_k g(x)^k` (exact when `g 0 = 0`). -/
def fpsComp {R : Type} [CommRing R] (f g : Nat → R) (n : Nat) : R :=
  finRangeSum (n + 1) (fun k => f k * fpsPow g k n)

/-- Ordered rooted plane trees (`node cs` has ordered list of child subtrees `cs`). -/
inductive PlaneTree : Type
  | node : List PlaneTree → PlaneTree

/-- Multiplicative weight `∏_{v ∈ V(T)} c (deg v)` of a rooted plane tree `T`. -/
def planeTreeWeight {R : Type} [CommRing R] (c : Nat → R) : PlaneTree → R
  | .node cs => c cs.length * planeForestWeight c cs
where
  planeForestWeight {R : Type} [CommRing R] (c : Nat → R) : List PlaneTree → R
    | [] => 1
    | t :: ts => planeTreeWeight c t * planeForestWeight c ts

/-- Full (Schröder / associahedron) rooted plane trees: leaves or internal nodes with child list. -/
inductive FullTree : Type
  | leaf : FullTree
  | branch : List FullTree → FullTree

/-- Signed weight of a full plane tree: each internal node of degree `d` carries `-m (d - 1)`. -/
def fullTreeWeight {R : Type} [CommRing R] (m : Nat → R) : FullTree → R
  | .leaf => 1
  | .branch cs => (-m (cs.length - 1)) * fullForestWeight m cs
where
  fullForestWeight {R : Type} [CommRing R] (m : Nat → R) : List FullTree → R
    | [] => 1
    | t :: ts => fullTreeWeight m t * fullForestWeight m ts

/-- Enumerates all ordered `k`-tuples of objects from `ofSize` whose sizes sum to `s`. -/
def forestEnum {α : Type} (ofSize : Nat → List α) : Nat → Nat → List (List α)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, s =>
    (List.range (s + 1)).flatMap fun i =>
      (ofSize i).flatMap fun t =>
        (forestEnum ofSize k (s - i)).map fun ts => t :: ts

/-- All rooted plane trees with `n` edges (counted by the `n`-th Catalan number). -/
def planeTreesOfSize : Nat → List PlaneTree
  | 0 => [.node []]
  | n + 1 =>
    (List.range (n + 1)).flatMap fun j =>
      (forestEnum (fun i => if i ≤ n then planeTreesOfSize i else []) (j + 1) (n - j)).map
        PlaneTree.node

/-- All full plane trees of rank `n = #leaves - 1` (internal vertices have degree `≥ 2`;
counted by the `n`-th little Schröder number). -/
def fullTreesOfRank : Nat → List FullTree
  | 0 => [.leaf]
  | n + 1 =>
    (List.range (n + 1)).flatMap fun j =>
      (forestEnum (fun i => if i ≤ n then fullTreesOfRank i else []) (j + 2) (n - j)).map
        FullTree.branch

/-- The `n`-th free cumulant partition polynomial in terms of free moments `m`,
given combinatorially by summing over forests of full plane trees. -/
def freeCumulantPoly {R : Type} [CommRing R] (m : Nat → R) : Nat → R
  | 0 => 1
  | n + 1 =>
    finRangeSum (n + 1) fun j =>
      m (j + 1) * listSum ((forestEnum fullTreesOfRank (j + 1) (n - j)).map
        (fullTreeWeight.fullForestWeight m))

/-- The `n`-th free moment partition polynomial in terms of free cumulants `c`,
given combinatorially by summing over rooted plane trees with `n` edges. -/
def freeMomentPoly {R : Type} [CommRing R] (c : Nat → R) (n : Nat) : R :=
  listSum ((planeTreesOfSize n).map (planeTreeWeight c))

/-- The `n`-th shifted compositional-inverse partition polynomial (`[x^n] M^{(-1)}(x)/x`),
given combinatorially by summing signed weights over full plane trees of rank `n`. -/
def compInvShiftPoly {R : Type} [CommRing R] (m : Nat → R) (n : Nat) : R :=
  listSum ((fullTreesOfRank n).map (fullTreeWeight m))

/-- **Main Theorem (MathOverflow 412573)**:
Voiculescu–Lagrange functional equivalence and exact combinatorial tree models for both
the free cumulant partition polynomials (rooted plane trees) and the free moment / compositional
inverse partition polynomials (full associahedron trees and their forests), together with
explicit degree 1–4 formulas and the Free-Poisson / Catalan specialization. -/
theorem main :
    -- (1) Voiculescu functional equation ↔ compositional inversion, and unique bijection
    (∀ (R : Type) [CommRing R] (m c : Nat → R),
      m 0 = 1 → c 0 = 1 →
      (fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) ↔
        ∃ o : Nat → R, o 0 = 0 ∧ o 1 = 1 ∧
          fpsComp o (fpsShift m) = fpsX ∧ fpsMul o c = fpsX)) ∧
    -- (2) Forward combinatorial model (rooted plane trees): unique solution of M(x) = x C(M(x))
    (∀ (R : Type) [CommRing R] (c : Nat → R), c 0 = 1 →
      freeMomentPoly c 0 = 1 ∧
      fpsShift (freeMomentPoly c) = fpsMul fpsX (fpsComp c (fpsShift (freeMomentPoly c))) ∧
      ∀ m : Nat → R, m 0 = 1 →
        fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) → m = freeMomentPoly c) ∧
    -- (3) Inverse combinatorial models (full plane trees & forests): exact O = M^{(-1)} and C = x/O
    (∀ (R : Type) [CommRing R] (m : Nat → R), m 0 = 1 →
      compInvShiftPoly m 0 = 1 ∧
      freeCumulantPoly m 0 = 1 ∧
      fpsComp (fpsShift (compInvShiftPoly m)) (fpsShift m) = fpsX ∧
      fpsMul (fpsShift (compInvShiftPoly m)) (freeCumulantPoly m) = fpsX ∧
      fpsShift m = fpsMul fpsX (fpsComp (freeCumulantPoly m) (fpsShift m)) ∧
      ∀ c : Nat → R, c 0 = 1 →
        fpsShift m = fpsMul fpsX (fpsComp c (fpsShift m)) → c = freeCumulantPoly m) ∧
    -- (4a) Explicit degree 1–4 partition polynomials (matching MathOverflow 412573 term-for-term)
    (∀ (R : Type) [CommRing R] (c m : Nat → R), c 0 = 1 → m 0 = 1 →
      (freeMomentPoly c 1 = c 1 ∧
       freeMomentPoly c 2 = c 2 + c 1 * c 1 ∧
       freeMomentPoly c 3 = c 3 + 3 * c 2 * c 1 + c 1 * c 1 * c 1 ∧
       freeMomentPoly c 4 =
         c 4 + 2 * c 2 * c 2 + 4 * c 3 * c 1 + 6 * c 2 * c 1 * c 1 + c 1 * c 1 * c 1 * c 1) ∧
      (compInvShiftPoly m 1 = -m 1 ∧
       compInvShiftPoly m 2 = 2 * m 1 * m 1 - m 2 ∧
       compInvShiftPoly m 3 = -5 * m 1 * m 1 * m 1 + 5 * m 1 * m 2 - m 3 ∧
       compInvShiftPoly m 4 =
         14 * m 1 * m 1 * m 1 * m 1 - 21 * m 1 * m 1 * m 2 +
           6 * m 1 * m 3 + 3 * m 2 * m 2 - m 4) ∧
      (freeCumulantPoly m 1 = m 1 ∧
       freeCumulantPoly m 2 = m 2 - m 1 * m 1 ∧
       freeCumulantPoly m 3 = m 3 - 3 * m 1 * m 2 + 2 * m 1 * m 1 * m 1 ∧
       freeCumulantPoly m 4 =
         m 4 - 4 * m 1 * m 3 - 2 * m 2 * m 2 + 10 * m 1 * m 1 * m 2 -
           5 * m 1 * m 1 * m 1 * m 1)) ∧
    -- (4b) Free-Poisson / Catalan specialization (`c_n = 1` for all `n`)
    (∀ (R : Type) [CommRing R],
      (∀ n : Nat, freeMomentPoly (fun _ => (1 : R)) n = ((planeTreesOfSize n).length : R)) ∧
      compInvShiftPoly (freeMomentPoly (fun _ => (1 : R))) 1 = -1 ∧
      ∀ n : Nat, 2 ≤ n → compInvShiftPoly (freeMomentPoly (fun _ => (1 : R))) n = 0) := by
  sorry

end OMA.S_mo_412573
