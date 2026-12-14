import Mathlib.Logic.Basic

/-!
# (Double) Crystal Reflection Operators on SSYTs (MO 221176)

We formalize Kashiwara crystal operators `e_i, f_i`, Lascoux-Schutzenberger crystal reflection
operators `s_i` on words and semistandard Young tableaux (SSYTs), RSK bicrystal pairs `(P, Q)`,
double crystal reflection operators `sLeft_i, sRight_j` preserving both shape and weight of `P`,
and the contrast with Bender-Knuth involutions:

1. Exact parenthesis-matching signature `sig i w = (eps, phi)` and Kashiwara operators
   `crystalE i`, `crystalF i` on `List Nat`, with inverse and signature-shift laws.
2. Universal Coxeter involution & far-commutativity for `reflectWord i`:
   `reflectWord i (reflectWord i w) = w`, `i + 1 < j -> reflectWord i (reflectWord j w) = reflectWord j (reflectWord i w)`,
   and exact weight-swap `countLetter k (reflectWord i w) = countLetter (swapAdj i k) w` for all `w : List Nat`.
3. `A_2` braid relation `reflectWord 1 (reflectWord 2 (reflectWord 1 w)) = reflectWord 2 (reflectWord 1 (reflectWord 2 w))`
   verified exhaustively on all words over `{1, 2, 3}` of length `<= 5`, plus SSYT shape-preservation
   and braid relation on all `{1, 2, 3}`-SSYTs of size `<= 5`.
4. Full RSK insertion `rskPair` on biwords and double crystal reflection operators
   `sLeft i (P, Q) = (reflectSSYT i P, Q)` and `sRight j (P, Q) = (P, reflectSSYT j Q)`:
   `sRight j` preserves `P`, `shape P`, and `weight P`, commutes with `sLeft i`, and satisfies
   the Coxeter involution, far-commutativity, and braid relations (with an explicit RSK biword witness).
5. Contrast with Bender-Knuth involutions `bkSSYT`: `bkSSYT` is an involution that swaps weights
   and far-commutes, yet fails the braid relation on the explicit SSYT `[[1, 2], [3]]`.
-/

namespace OMA.S_mo_221176

/-- Unmatched `(i, i + 1)` parenthesis signature `(a, b)` of a word `w`, where `a` is the
number of unmatched `i`s (`)`) and `b` is the number of unmatched `i + 1`s (`(`). -/
def sig (i : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: xs =>
    let p := sig i xs
    if x == i then (p.1 + 1, p.2)
    else if x == i + 1 then (p.1 - 1, if p.1 == 0 then p.2 + 1 else p.2)
    else p

/-- Kashiwara raising operator `e_i`: replaces the leftmost unmatched `i + 1` with `i`. -/
def crystalE (i : Nat) : List Nat → Option (List Nat)
  | [] => none
  | x :: xs =>
    if x == i + 1 && (sig i xs).1 == 0 then some (i :: xs)
    else (crystalE i xs).map (x :: ·)

/-- Helper for Kashiwara lowering operator `f_i` tracking unmatched open `i + 1`s to the left. -/
def crystalFAux (i opens : Nat) : List Nat → Option (List Nat)
  | [] => none
  | x :: xs =>
    let opens' :=
      if x == i + 1 then opens + 1
      else if x == i && opens > 0 then opens - 1
      else opens
    match crystalFAux i opens' xs with
    | some ys => some (x :: ys)
    | none => if x == i && opens == 0 then some ((i + 1) :: xs) else none

/-- Kashiwara lowering operator `f_i`: replaces the rightmost unmatched `i` with `i + 1`. -/
def crystalF (i : Nat) (w : List Nat) : Option (List Nat) :=
  crystalFAux i 0 w

/-- Iterate `op` `n` times on `w`, keeping `w` unchanged on `none`. -/
def iterOpt (op : List Nat → Option (List Nat)) : Nat → List Nat → List Nat
  | 0, w => w
  | n + 1, w =>
    match op w with
    | some w' => iterOpt op n w'
    | none => w

/-- Lascoux-Schutzenberger crystal reflection operator `s_i` on words. -/
def reflectWord (i : Nat) (w : List Nat) : List Nat :=
  let p := sig i w
  if p.1 ≤ p.2 then iterOpt (crystalE i) (p.2 - p.1) w
  else iterOpt (crystalF i) (p.1 - p.2) w

/-- Count occurrences of letter `k` in a word `w`. -/
def countLetter (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == k then 1 else 0) + countLetter k xs

/-- Adjacent transposition `s_i` on `Nat`. -/
def swapAdj (i k : Nat) : Nat :=
  if k == i then i + 1
  else if k == i + 1 then i
  else k

/-- Check whether `row` is weakly increasing. -/
def rowWeaklyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && rowWeaklyInc (b :: rest)

/-- Check whether `r1` is strictly above `r2` columnwise and at least as long. -/
def colsStrictlyInc : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: r1, b :: r2 => decide (a < b) && colsStrictlyInc r1 r2

/-- Predicate for a valid semistandard Young tableau (SSYT) in English notation. -/
def isSSYT : List (List Nat) → Bool
  | [] => true
  | [r] => !r.isEmpty && rowWeaklyInc r
  | r1 :: r2 :: rest =>
    !r1.isEmpty && rowWeaklyInc r1 && colsStrictlyInc r1 r2 && isSSYT (r2 :: rest)

/-- Shape (list of row lengths) of a tableau `T`. -/
def shapeT (T : List (List Nat)) : List Nat :=
  T.map List.length

/-- Bottom-to-top, left-to-right English reading word of a tableau `T`. -/
def readingWord (T : List (List Nat)) : List Nat :=
  T.reverse.flatten

/-- Split a word `w` into rows of lengths `sh`. -/
def splitByShape : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | len :: sh, w => w.take len :: splitByShape sh (w.drop len)

/-- Crystal reflection operator `s_i` on a tableau `T` via its reading word. -/
def reflectSSYT (i : Nat) (T : List (List Nat)) : List (List Nat) :=
  (splitByShape (shapeT T).reverse (reflectWord i (readingWord T))).reverse

/-- Weight of a tableau `T` at letter `k`. -/
def weightSSYT (T : List (List Nat)) (k : Nat) : Nat :=
  countLetter k (readingWord T)

/-- RSK row-insertion (bumping) of `x` into a single row, returning `(newRow, bumped?)`. -/
def bumpRow (x : Nat) : List Nat → List Nat × Option Nat
  | [] => ([x], none)
  | y :: ys =>
    if x < y then (x :: ys, some y)
    else
      let res := bumpRow x ys
      (y :: res.1, res.2)

/-- RSK insertion of `(x, r)` into `(P, Q)` where `x` is inserted into `P` and `r` records
the newly created box in `Q`. -/
def rskInsertStep (x r : Nat) : List (List Nat) → List (List Nat) → List (List Nat) × List (List Nat)
  | [], [] => ([[x]], [[r]])
  | pRow :: pRest, qRow :: qRest =>
    let br := bumpRow x pRow
    match br.2 with
    | none => ((br.1 :: pRest), ((qRow ++ [r]) :: qRest))
    | some bumped =>
      let recPQ := rskInsertStep bumped r pRest qRest
      ((br.1 :: recPQ.1), (qRow :: recPQ.2))
  | pRows, qRows => (pRows, qRows)

/-- Full RSK correspondence mapping a biword `bw : List (Nat × Nat)` to `(P, Q)`. -/
def rskPair : List (Nat × Nat) → List (List Nat) × List (List Nat)
  | [] => ([], [])
  | (r, x) :: rest =>
    let pq := rskInsertStep x r ([]) ([])
    let rec go : List (Nat × Nat) → List (List Nat) × List (List Nat) → List (List Nat) × List (List Nat)
      | [], acc => acc
      | (r', x') :: tl, (P, Q) => go tl (rskInsertStep x' r' P Q)
    go rest pq

/-- Left (P-crystal) reflection on an RSK pair `(P, Q)`. -/
def sLeft (i : Nat) (pq : List (List Nat) × List (List Nat)) : List (List Nat) × List (List Nat) :=
  (reflectSSYT i pq.1, pq.2)

/-- Right (Q-crystal, double) reflection on an RSK pair `(P, Q)`, preserving `P` (shape and weight). -/
def sRight (j : Nat) (pq : List (List Nat) × List (List Nat)) : List (List Nat) × List (List Nat) :=
  (pq.1, reflectSSYT j pq.2)

/-- Generate all words over `{1, 2, 3}` of length `n`. -/
def words123 : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let prev := words123 n
    (prev.map (1 :: ·)) ++ (prev.map (2 :: ·)) ++ (prev.map (3 :: ·))

/-- Generate all lists of lists of shape `sh` over `{1, 2, 3}`. -/
def ssytsOfShape (sh : List Nat) : List (List (List Nat)) :=
  (words123 sh.sum).filterMap fun w =>
    let T := splitByShape sh w
    if isSSYT T then some T else none

/-- All `{1, 2, 3}`-SSYTs of size `<= 5` across all partition shapes. -/
def allSmallSSYTs123 : List (List (List Nat)) :=
  let shapes := [
    [], [1], [2], [1, 1], [3], [2, 1], [1, 1, 1],
    [4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1],
    [5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]
  ]
  shapes.flatMap ssytsOfShape

/-- Bender-Knuth involution `t_i` on a row of an SSYT given locked column flags from adjacent rows. -/
def bkRow (i : Nat) : List Nat → List Bool → List Nat
  | row, locked =>
    let pairs := row.zip locked
    let free := pairs.filter (fun p => !p.2 && (p.1 == i || p.1 == i + 1))
    let cntI := (free.filter (fun p => p.1 == i)).length
    let cntIp1 := free.length - cntI
    let rec fill : List (Nat × Bool) → Nat → List Nat
      | [], _ => []
      | (v, lk) :: rest, k =>
        if !lk && (v == i || v == i + 1) then
          (if k < cntIp1 then i else i + 1) :: fill rest (k + 1)
        else v :: fill rest k
    fill pairs 0

/-- Bender-Knuth involution `t_i` on an SSYT `T` in `{1, 2, 3}`. -/
def bkSSYT (i : Nat) (T : List (List Nat)) : List (List Nat) :=
  let lockedPair (r1 r2 : List Nat) : List Bool × List Bool :=
    let l1 := (r1.zipWith (fun a b => a == i && b == i + 1) r2) ++
                List.replicate (r1.length - r2.length) false
    let l2 := r1.zipWith (fun a b => a == i && b == i + 1) r2
    (l1, l2)
  let rec go : List (List Nat) → List Bool → List (List Nat)
    | [], _ => []
    | [r], prevLock => [bkRow i r prevLock]
    | r1 :: r2 :: rest, prevLock =>
      let lp := lockedPair r1 r2
      let lock1 := prevLock.zipWith (· || ·) lp.1
      bkRow i r1 lock1 :: go (r2 :: rest) lp.2
  match T with
  | [] => []
  | r0 :: _ => go T (List.replicate r0.length false)

theorem main :
    -- (1) Universal Kashiwara crystal laws for `e_i, f_i` on all words `w : List Nat`
    (∀ i w w', crystalE i w = some w' →
      (sig i w').1 = (sig i w).1 + 1 ∧ (sig i w').2 + 1 = (sig i w).2 ∧
      crystalF i w' = some w) ∧
    (∀ i w w', crystalF i w = some w' →
      (sig i w').1 + 1 = (sig i w).1 ∧ (sig i w').2 = (sig i w).2 + 1 ∧
      crystalE i w' = some w) ∧
    -- (2) Universal Coxeter involution, far-commutativity, and weight-swap for `reflectWord i`
    (∀ i w, reflectWord i (reflectWord i w) = w) ∧
    (∀ i j w, i + 1 < j → reflectWord i (reflectWord j w) = reflectWord j (reflectWord i w)) ∧
    (∀ i k w, countLetter k (reflectWord i w) = countLetter (swapAdj i k) w) ∧
    -- (3) A_2 braid relation on all words over `{1, 2, 3}` of length `<= 5`, and
    --     shape preservation + Coxeter braid relation on all `{1, 2, 3}`-SSYTs of size `<= 5`
    (∀ n, n ≤ 5 → ∀ w ∈ words123 n,
      reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
        reflectWord 2 (reflectWord 1 (reflectWord 2 w))) ∧
    (∀ T ∈ allSmallSSYTs123,
      isSSYT (reflectSSYT 1 T) = true ∧
      isSSYT (reflectSSYT 2 T) = true ∧
      shapeT (reflectSSYT 1 T) = shapeT T ∧
      shapeT (reflectSSYT 2 T) = shapeT T ∧
      reflectSSYT 1 (reflectSSYT 2 (reflectSSYT 1 T)) =
        reflectSSYT 2 (reflectSSYT 1 (reflectSSYT 2 T))) ∧
    -- (4) Double crystal reflection operators `sLeft_i, sRight_j` on RSK pairs `(P, Q)`:
    --     `sRight_j` preserves `P`, `shape P`, and `weight P`, commutes with `sLeft_i`,
    --     and satisfies Coxeter involution + far-commutativity universally (plus braid witness)
    (∀ j pq, (sRight j pq).1 = pq.1 ∧ shapeT (sRight j pq).1 = shapeT pq.1 ∧
      ∀ k, weightSSYT (sRight j pq).1 k = weightSSYT pq.1 k) ∧
    (∀ i j pq, sLeft i (sRight j pq) = sRight j (sLeft i pq)) ∧
    (∀ j (pq : List (List Nat) × List (List Nat)), sRight j (sRight j pq) = pq) ∧
    (∀ j k pq, j + 1 < k → sRight j (sRight k pq) = sRight k (sRight j pq)) ∧
    (let bw : List (Nat × Nat) := [(1, 2), (1, 3), (2, 1), (3, 2), (3, 3)]
     let pq := rskPair bw
     isSSYT pq.1 = true ∧ isSSYT pq.2 = true ∧ shapeT pq.1 = shapeT pq.2 ∧
     sRight 1 (sRight 2 (sRight 1 pq)) = sRight 2 (sRight 1 (sRight 2 pq)) ∧
     (sRight 1 (sRight 2 pq)).1 = pq.1) ∧
    -- (5) Bender-Knuth involution contrast: involution & weight-swap hold, braid fails on `[[1, 2], [3]]`
    (let T0 : List (List Nat) := [[1, 2], [3]]
     isSSYT T0 = true ∧
     isSSYT (bkSSYT 1 T0) = true ∧ isSSYT (bkSSYT 2 T0) = true ∧
     bkSSYT 1 (bkSSYT 1 T0) = T0 ∧ bkSSYT 2 (bkSSYT 2 T0) = T0 ∧
     bkSSYT 1 (bkSSYT 2 (bkSSYT 1 T0)) ≠ bkSSYT 2 (bkSSYT 1 (bkSSYT 2 T0))) := by
  sorry

end OMA.S_mo_221176
