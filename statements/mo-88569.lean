import Mathlib.Data.Int.Basic

/-!
# MathOverflow 88569: Deformation of the product of symmetric functions

In MO 88569 (Knutson–Lederer), a deformed Pieri rule for multiplying by a
single box is studied:
  `S_box * S_lam = sum_{lam < nu <= lam_+} S_nu`
where, for an English partition `lam` with Durfee square size `p` (where the
diagonal `i = j` meets the boundary of `lam` at `(p, p)`), `lam_+` is obtained
by pushing all edges NE of `(p, p)` one step right, pushing all edges SW of
`(p, p)` one step down, and pushing `(p, p)` out to `(p + 1, p + 1)`.

We formalize all core combinatorial and algebraic properties of `lam_+` and
its comparison with both the classical Pieri rule and the `K`-theory
inner-corner rule `lam_inner`:
1. Well-definedness of `lam_+` as a partition, uniqueness of the Durfee size
   `p`, exact geometric cell-pushing characterization, Durfee growth
   `durfee(lam_+) = durfee(lam) + 1`, and box-count identity
   `|lam_+| = |lam| + 2 p + 1`.
2. Diagonal (conjugation) symmetry: transpose duality `InDiag lam' j i <-> InDiag lam i j`,
   `durfee(lam') = durfee(lam)`, and `(lam')_+ = (lam_+)'`.
3. Relation to classical Pieri and `K`-theory: `lam < lam_+`, always
   `lam_inner <= lam_+`, and every single-box extension `nu` of `lam`
   (`|nu| = |lam| + 1`, `lam < nu`) satisfies `nu <= lam_inner` and `nu <= lam_+`
   (recovering the classical Schur Pieri rule in the lowest degree).
4. Exact verification of all three examples from the prompt:
   `(k)_+ = (k + 1, 2)` (vs. `(k)_inner = (k + 1, 1)`, strictly smaller for `k >= 2`),
   `(3, 1, 1)_+ = (4, 2, 1, 1)`, and `(3, 3, 1)_+ = (4, 4, 3, 1)` (vs.
   `(3, 3, 1)_inner = (4, 3, 2, 1)`).
-/

namespace OMA.S_mo_88569

/-- `f : Nat -> Nat` is an English partition supported on indices `< N`. -/
def IsPartition (f : Nat → Nat) (N : Nat) : Prop :=
  (∀ i : Nat, f (i + 1) ≤ f i) ∧ (∀ i : Nat, N ≤ i → f i = 0)

/-- Cell `(i, j)` (0-indexed) belongs to the Young diagram of `f`. -/
def InDiag (f : Nat → Nat) (i j : Nat) : Prop :=
  j < f i

/-- Diagram containment `f <= g` (`f_i <= g_i` for all rows `i`). -/
def SubDiag (f g : Nat → Nat) : Prop :=
  ∀ i : Nat, f i ≤ g i

/-- Strict diagram containment `f < g`. -/
def StrictSubDiag (f g : Nat → Nat) : Prop :=
  SubDiag f g ∧ ∃ i : Nat, f i < g i

/-- Total number of boxes in rows `0, ..., n - 1`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

/-- Durfee square size of `f` computed over rows `< n`: largest `k <= n`
with `k <= f (k - 1)` (0 if none). -/
def durfeeUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if k + 1 ≤ f k then k + 1 else durfeeUpTo f k

/-- Conjugate (transpose) partition parts: number of rows `i < N` with `j < f i`. -/
def conjParts (f : Nat → Nat) (N j : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => conjParts f n j + if j < f n then 1 else 0

/-- Knutson–Lederer expanded partition `lam_+` with Durfee size `p`:
rows `< p` shift right by 1, row `p` has length `p + 1`, and rows `> p`
shift down by 1. -/
def lamPlusParts (f : Nat → Nat) (p i : Nat) : Nat :=
  if i < p then f i + 1
  else if i = p then p + 1
  else f (i - 1)

/-- `K`-theory inner-corner expansion `lam_inner`: adds one box to row `0`
and to every row `i > 0` with `f i < f (i - 1)`. -/
def lamInnerParts (f : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then f 0 + 1
  else if f i < f (i - 1) then f i + 1
  else f i

/-- Single-row partition `(k)`. -/
def singleRow (k : Nat) : Nat → Nat
  | 0 => k
  | _ + 1 => 0

/-- Two-row partition `(a, b)`. -/
def twoRow (a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _ + 2 => 0

/-- Four-row partition `(a, b, c, d)`. -/
def fourRow (a b c d : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ + 4 => 0

/-- Example partition `(3, 1, 1)`. -/
def ex311 : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | _ + 3 => 0

/-- Example partition `(3, 3, 1)`. -/
def ex331 : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 1
  | _ + 3 => 0

/--
Main theorem for MO 88569 (*Deformation of the product of symmetric functions*):

1. **Durfee characterization, validity & box count of `lam_+`**:
   For every partition `f` supported on `< N` with `p = durfeeUpTo f N`:
   - `p` is the unique natural number with `(forall i < p, p <= f i) /\ f p <= p`.
   - `lamPlusParts f p` is a valid partition supported on `< N + 1`.
   - Exact geometric cell-pushing law:
     `InDiag (lamPlusParts f p) i j <-> (i < p /\ (j = 0 \/ InDiag f i (j - 1))) \/ (i = p /\ j <= p) \/ (p < i /\ InDiag f (i - 1) j)`.
   - `durfeeUpTo (lamPlusParts f p) (N + 1) = p + 1` and
     `sumUpTo (lamPlusParts f p) (N + 1) = sumUpTo f N + 2 * p + 1`.
2. **Diagonal (conjugation) symmetry**:
   - `conjParts f N` is a valid partition supported on `< f 0`,
   - `InDiag (conjParts f N) j i <-> InDiag f i j`,
   - `durfeeUpTo (conjParts f N) (f 0) = durfeeUpTo f N`, and
   - `lamPlusParts (conjParts f N) p = conjParts (lamPlusParts f p) (N + 1)`
     pointwise (so `(lam')_+ = (lam_+)'`).
3. **Comparison with classical Pieri & `K`-theory inner-corner rule**:
   - `lamInnerParts f` is a valid partition supported on `< N + 1`,
   - `StrictSubDiag f (lamPlusParts f p)` and `SubDiag (lamInnerParts f) (lamPlusParts f p)`,
   - For every partition `g` supported on `< N + 1` with `StrictSubDiag f g`
     and `sumUpTo g (N + 1) = sumUpTo f N + 1`, both `SubDiag g (lamInnerParts f)`
     and `SubDiag g (lamPlusParts f p)` hold (lowest-degree recovery of the
     classical Schur Pieri rule).
4. **Explicit verification of the three prompt examples & `K`-theory separation**:
   - For every `k >= 1`, `durfeeUpTo (singleRow k) 1 = 1`,
     `lamPlusParts (singleRow k) 1 = twoRow (k + 1) 2`,
     `lamInnerParts (singleRow k) = twoRow (k + 1) 1`, and
     `StrictSubDiag (lamInnerParts (singleRow k)) (lamPlusParts (singleRow k) 1)`.
   - `durfeeUpTo ex311 3 = 1` and `lamPlusParts ex311 1 = fourRow 4 2 1 1`.
   - `durfeeUpTo ex331 3 = 2`, `lamPlusParts ex331 2 = fourRow 4 4 3 1`,
     `lamInnerParts ex331 = fourRow 4 3 2 1`, and
     `StrictSubDiag (lamInnerParts ex331) (lamPlusParts ex331 2)`.
-/
theorem main :
    -- Part 1: Durfee characterization, validity, cell-pushing law & box count
    (∀ (f : Nat → Nat) (N : Nat), IsPartition f N →
      let p := durfeeUpTo f N
      ((∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p) ∧
      (∀ q : Nat, (∀ i : Nat, i < q → q ≤ f i) ∧ f q ≤ q → q = p) ∧
      IsPartition (lamPlusParts f p) (N + 1) ∧
      (∀ i j : Nat, InDiag (lamPlusParts f p) i j ↔
        (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
        (i = p ∧ j ≤ p) ∨
        (p < i ∧ InDiag f (i - 1) j)) ∧
      durfeeUpTo (lamPlusParts f p) (N + 1) = p + 1 ∧
      sumUpTo (lamPlusParts f p) (N + 1) = sumUpTo f N + 2 * p + 1) ∧
    -- Part 2: Diagonal (conjugation) symmetry `(lam')_+ = (lam_+)'`
    (∀ (f : Nat → Nat) (N : Nat), IsPartition f N →
      let p := durfeeUpTo f N
      IsPartition (conjParts f N) (f 0) ∧
      (∀ i j : Nat, InDiag (conjParts f N) j i ↔ InDiag f i j) ∧
      durfeeUpTo (conjParts f N) (f 0) = p ∧
      (∀ j : Nat, lamPlusParts (conjParts f N) p j = conjParts (lamPlusParts f p) (N + 1) j)) ∧
    -- Part 3: Relation to classical Pieri and `K`-theory inner-corner rule
    (∀ (f : Nat → Nat) (N : Nat), IsPartition f N →
      let p := durfeeUpTo f N
      IsPartition (lamInnerParts f) (N + 1) ∧
      StrictSubDiag f (lamPlusParts f p) ∧
      SubDiag (lamInnerParts f) (lamPlusParts f p) ∧
      (∀ g : Nat → Nat, IsPartition g (N + 1) →
        StrictSubDiag f g →
        sumUpTo g (N + 1) = sumUpTo f N + 1 →
        SubDiag g (lamInnerParts f) ∧ SubDiag g (lamPlusParts f p))) ∧
    -- Part 4: Explicit verification of prompt examples & separation from `K`-theory
    ((∀ k : Nat, 1 ≤ k →
        durfeeUpTo (singleRow k) 1 = 1 ∧
        (∀ i : Nat, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i) ∧
        (∀ i : Nat, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i) ∧
        StrictSubDiag (lamInnerParts (singleRow k)) (lamPlusParts (singleRow k) 1)) ∧
     (durfeeUpTo ex311 3 = 1 ∧
        ∀ i : Nat, lamPlusParts ex311 1 i = fourRow 4 2 1 1 i) ∧
     (durfeeUpTo ex331 3 = 2 ∧
        (∀ i : Nat, lamPlusParts ex331 2 i = fourRow 4 4 3 1 i) ∧
        (∀ i : Nat, lamInnerParts ex331 i = fourRow 4 3 2 1 i) ∧
        StrictSubDiag (lamInnerParts ex331) (lamPlusParts ex331 2))) := by
  sorry

end OMA.S_mo_88569
