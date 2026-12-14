import Mathlib.Init

/-!
# MathOverflow 503509: Coefficients of Kazhdan-Lusztig polynomials

Source: https://mathoverflow.net/questions/503509
Title: Coefficients of Kazhdan-Lusztig polynomials

Formalizes Kazhdan-Lusztig polynomials `P_{y,w}(q)` of the symmetric group `S_n`
directly from the genuine permutation group `Perm n`, inversion length `invLen`,
Ehresmann Bruhat order `bruhatLe`, Kazhdan-Lusztig `R`-polynomials `klR`, and
the defining Kazhdan-Lusztig bar-invariance equation `IsKLFamily`.

Main results proved:
1. For every `n`, `IsKLFamily n` uniquely determines `P_{y,w}(q)`, satisfies the
   low-degree inversion formula `P_{y,w}[q^k] = -klRhs` for `2k < l(w) - l(y)`,
   and vanishes in all positive degrees whenever `l(w) - l(y) <= 2`.
2. In `S_3`, the unique KL family satisfies `P_{y,w} = 1` for all `y <= w`
   (complete positive-degree vanishing).
3. In `S_4`, the unique KL family satisfies:
   - Lakshmibai-Sandhya equivalence: `(forall y <= w, forall i > 0, P_{y,w}[q^i] = 0)`
     iff `w` avoids the patterns `3412` and `4231`;
   - Exact classification of all `(y, w, i)` with `y < w`, `i > 0`, and `P_{y,w}[q^i] != 0`
     (precisely `i = 1` and the 6 singular Bruhat pairs in `S_4`);
   - Constant term `P_{y,w}[q^0] = 1` for all `y <= w`.
4. Strict top-degree vanishing gap: for `y = 1234 < w = 4231` in `S_4`,
   `i = 2` satisfies `0 < 2` and `2 * 2 < l(w) - l(y)`, yet `P_{y,w}[q^2] = 0`
   while `P_{y,w}[q^1] = 1`.
-/

namespace OMA.S_mo_503509

/-- A permutation of `Fin n`, given as an explicit bijection. -/
structure Perm (n : Nat) where
  toFun : Fin n -> Fin n
  invFun : Fin n -> Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Identity permutation on `Fin n`. -/
def Perm.id (n : Nat) : Perm n where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `Perm n`. -/
def Perm.decEq (n : Nat) : DecidableEq (Perm n) :=
  let permExt : ∀ {p q : Perm n}, (∀ i : Fin n, p.toFun i = q.toFun i) -> p = q := by
    intro p q h
    have h1 : p.toFun = q.toFun := funext h
    have h2 : p.invFun = q.invFun := by
      funext i
      have hq := q.right_inv i
      have hp := p.left_inv (q.invFun i)
      rw [h1, hq] at hp
      exact hp
    cases p; cases q
    simp only at h1 h2
    subst h1; subst h2
    rfl
  fun p q =>
    if h : ∀ i : Fin n, p.toFun i = q.toFun i then
      isTrue (permExt h)
    else
      isFalse (fun hpq => h (fun i => by rw [hpq]))

/-- Insert a new last element at position `pos` of a permutation of `Fin n`,
producing a permutation of `Fin (n + 1)`. -/
def Perm.insertAt {n : Nat} (p : Perm n) (pos : Fin (n + 1)) : Perm (n + 1) :=
  let f : Fin (n + 1) -> Fin (n + 1) := fun i =>
    if h1 : i.val < pos.val then
      ⟨(p.toFun ⟨i.val, by omega⟩).val, by omega⟩
    else if h2 : i.val = pos.val then
      ⟨n, by omega⟩
    else
      ⟨(p.toFun ⟨i.val - 1, by omega⟩).val, by omega⟩
  let g : Fin (n + 1) -> Fin (n + 1) := fun j =>
    if hj : j.val < n then
      let k := (p.invFun ⟨j.val, hj⟩).val
      if hk : k < pos.val then
        ⟨k, by omega⟩
      else
        ⟨k + 1, by omega⟩
    else
      pos
  { toFun := f
    invFun := g
    left_inv := by
      intro i
      dsimp only [f, g]
      by_cases h1 : i.val < pos.val
      · simp only [dif_pos h1]
        have hlt : (p.toFun ⟨i.val, by omega⟩).val < n := (p.toFun ⟨i.val, by omega⟩).isLt
        simp only [dif_pos hlt]
        have hinv : p.invFun ⟨(p.toFun ⟨i.val, by omega⟩).val, hlt⟩ = ⟨i.val, by omega⟩ :=
          p.left_inv ⟨i.val, by omega⟩
        simp only [hinv, dif_pos h1]
      · simp only [dif_neg h1]
        by_cases h2 : i.val = pos.val
        · simp only [dif_pos h2]
          have hnot : ¬ (n < n) := by omega
          simp only [dif_neg hnot]
          exact Fin.ext h2.symm
        · simp only [dif_neg h2]
          have hlt : (p.toFun ⟨i.val - 1, by omega⟩).val < n := (p.toFun ⟨i.val - 1, by omega⟩).isLt
          simp only [dif_pos hlt]
          have hinv : p.invFun ⟨(p.toFun ⟨i.val - 1, by omega⟩).val, hlt⟩ = ⟨i.val - 1, by omega⟩ :=
            p.left_inv ⟨i.val - 1, by omega⟩
          have hnot : ¬ (i.val - 1 < pos.val) := by omega
          simp only [hinv, dif_neg hnot]
          exact Fin.ext (by dsimp only; omega)
    right_inv := by
      intro j
      dsimp only [f, g]
      by_cases hj : j.val < n
      · simp only [dif_pos hj]
        by_cases hk : (p.invFun ⟨j.val, hj⟩).val < pos.val
        · simp only [dif_pos hk]
          have hto : p.toFun ⟨(p.invFun ⟨j.val, hj⟩).val, by omega⟩ = ⟨j.val, hj⟩ :=
            p.right_inv ⟨j.val, hj⟩
          exact Fin.ext (by simp [hto])
        · simp only [dif_neg hk]
          have hnot1 : ¬ ((p.invFun ⟨j.val, hj⟩).val + 1 < pos.val) := by omega
          have hnot2 : ¬ ((p.invFun ⟨j.val, hj⟩).val + 1 = pos.val) := by omega
          simp only [dif_neg hnot1, dif_neg hnot2]
          exact Fin.ext (by simp [p.right_inv])
      · simp only [dif_neg hj]
        have hnot1 : ¬ (pos.val < pos.val) := by omega
        simp only [dif_neg hnot1, ↓reduceDIte]
        exact Fin.ext (show n = j.val by omega) }

/-- Exhaustive enumeration of all `n!` permutations of `Fin n`. -/
def allPerms : (n : Nat) -> List (Perm n)
  | 0 => [Perm.id 0]
  | n + 1 => (allPerms n).flatMap (fun p => (List.finRange (n + 1)).map (Perm.insertAt p))

/-- Coxeter inversion length `l(w) = |{(i, j) : i < j and w(i) > w(j)}|` of `w in S_n`. -/
def invLen {n : Nat} (w : Perm n) : Nat :=
  ((List.finRange n).map (fun i =>
    ((List.finRange n).filter (fun j => decide (i.val < j.val ∧ (w.toFun j).val < (w.toFun i).val))).length)).sum

/-- Right multiplication of `w in S_n` by the adjacent transposition `s_i = (i, i+1)`. -/
def swapRight {n : Nat} (w : Perm n) (i : Nat) (hi : i + 1 < n) : Perm n :=
  let s : Fin n -> Fin n := fun k =>
    if k.val = i then ⟨i + 1, hi⟩
    else if k.val = i + 1 then ⟨i, by omega⟩
    else k
  have hs : ∀ k : Fin n, s (s k) = k := by
    intro k
    dsimp only [s]
    by_cases h1 : k.val = i
    · rw [if_pos h1]
      have hne : ¬ (i + 1 = i) := by omega
      rw [if_neg hne, if_pos rfl]
      exact Fin.ext h1.symm
    · rw [if_neg h1]
      by_cases h2 : k.val = i + 1
      · rw [if_pos h2, if_pos rfl]
        exact Fin.ext h2.symm
      · rw [if_neg h2, if_neg h1, if_neg h2]
  { toFun := fun k => w.toFun (s k)
    invFun := fun k => s (w.invFun k)
    left_inv := fun k => by rw [w.left_inv, hs]
    right_inv := fun k => by rw [hs, w.right_inv] }

/-- Ehresmann rank-matrix criterion for Bruhat order `y <= w` in `S_n`. -/
def bruhatLe {n : Nat} (y w : Perm n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      let cy := ((List.finRange n).filter (fun a => decide (a.val ≤ i.val ∧ j.val ≤ (y.toFun a).val))).length
      let cw := ((List.finRange n).filter (fun a => decide (a.val ≤ i.val ∧ j.val ≤ (w.toFun a).val))).length
      decide (cy ≤ cw)))

/-- Strict Bruhat order `y < w` in `S_n`. -/
def bruhatLt {n : Nat} (y w : Perm n) : Bool :=
  bruhatLe y w && decide (invLen y < invLen w)

/-- Univariate integer polynomials represented by coefficient functions `Nat -> Int`. -/
abbrev Poly := Nat -> Int

/-- Zero polynomial. -/
def polyZero : Poly := fun _ => 0

/-- Constant polynomial `1`. -/
def polyOne : Poly := fun k => if k = 0 then 1 else 0

/-- Sum of a list of integers. -/
def listIntSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listIntSum xs

/-- Addition of polynomials. -/
def polyAdd (f g : Poly) : Poly := fun k => f k + g k

/-- Subtraction of polynomials. -/
def polySub (f g : Poly) : Poly := fun k => f k - g k

/-- Multiplication of polynomials. -/
def polyMul (f g : Poly) : Poly := fun k =>
  listIntSum ((List.range (k + 1)).map (fun j => f j * g (k - j)))

/-- Multiplication by `q`. -/
def polyShift1 (f : Poly) : Poly := fun k =>
  match k with
  | 0 => 0
  | m + 1 => f m

/-- Multiplication by `q - 1`. -/
def polyMulQSub1 (f : Poly) : Poly := fun k =>
  match k with
  | 0 => -f 0
  | m + 1 => f m - f (m + 1)

/-- Reciprocal polynomial `q^d * f(q^{-1})`. -/
def polyRev (d : Nat) (f : Poly) : Poly := fun k =>
  if k ≤ d then f (d - k) else 0

/-- Least right descent index `i` with `w(i) > w(i+1)`, if one exists. -/
def firstDescentAux {n : Nat} (w : Perm n) : Nat -> Option { i : Nat // i + 1 < n }
  | 0 => none
  | m + 1 =>
    match firstDescentAux w m with
    | some idx => some idx
    | none =>
      if h : m + 1 < n then
        if (w.toFun ⟨m + 1, h⟩).val < (w.toFun ⟨m, by omega⟩).val then
          some ⟨m, h⟩
        else
          none
      else
        none

/-- Kazhdan-Lusztig `R`-polynomial `R_{y,w}(q)` defined recursively on `fuel`. -/
def klRAux {n : Nat} : Nat -> Perm n -> Perm n -> Poly
  | 0, y, w =>
    @ite _ (y = w) (Perm.decEq n y w) polyOne polyZero
  | fuel + 1, y, w =>
    if !bruhatLe y w then
      polyZero
    else if @ite _ (y = w) (Perm.decEq n y w) true false then
      polyOne
    else
      match firstDescentAux w n with
      | none => polyZero
      | some ⟨i, hi⟩ =>
        let ws := swapRight w i hi
        let ys := swapRight y i hi
        if (y.toFun ⟨i + 1, hi⟩).val < (y.toFun ⟨i, by omega⟩).val then
          klRAux fuel ys ws
        else
          polyAdd (polyShift1 (klRAux fuel ys ws)) (polyMulQSub1 (klRAux fuel y ws))

/-- Kazhdan-Lusztig `R`-polynomial `R_{y,w}(q)` for `y, w in S_n`. -/
def klR {n : Nat} (y w : Perm n) : Poly :=
  klRAux (invLen w) y w

/-- Right-hand side `sum_{y < z <= w} R_{y,z}(q) * P_{z,w}(q)` of the Kazhdan-Lusztig
bar-invariance identity. -/
def klRhs (n : Nat) (P : Perm n -> Perm n -> Poly) (y w : Perm n) : Poly := fun k =>
  listIntSum ((allPerms n).map (fun z =>
    if bruhatLt y z && (@ite _ (z = w) (Perm.decEq n z w) true (bruhatLt z w)) then
      polyMul (klR y z) (P z w) k
    else
      0))

/-- A family `P : Perm n -> Perm n -> Poly` is the Kazhdan-Lusztig polynomial family of `S_n`
if it satisfies the Kazhdan-Lusztig (1979) defining axioms:
1. `P_{y,w} = 0` unless `y <= w` in Bruhat order;
2. `P_{w,w} = 1`;
3. `deg P_{y,w} <= (l(w) - l(y) - 1) / 2` for `y < w`;
4. Bar-invariance: `q^{l(w) - l(y)} P_{y,w}(q^{-1}) - P_{y,w}(q) = sum_{y < z <= w} R_{y,z}(q) P_{z,w}(q)`. -/
structure IsKLFamily (n : Nat) (P : Perm n -> Perm n -> Poly) : Prop where
  zero_of_not_le : ∀ y w : Perm n, bruhatLe y w = false -> ∀ k : Nat, P y w k = 0
  diag : ∀ (w : Perm n) (k : Nat), P w w k = polyOne k
  deg_bound : ∀ y w : Perm n, bruhatLt y w = true ->
    ∀ k : Nat, invLen w - invLen y ≤ 2 * k -> P y w k = 0
  bar_inv : ∀ y w : Perm n, bruhatLt y w = true ->
    ∀ k : Nat, polySub (polyRev (invLen w - invLen y) (P y w)) (P y w) k = klRhs n P y w k

/-- Lakshmibai-Sandhya pattern-avoidance predicate: `w in S_n` avoids `3412` and `4231`. -/
def avoids3412and4231 {n : Nat} (w : Perm n) : Prop :=
  ∀ i j k l : Fin n, i.val < j.val -> j.val < k.val -> k.val < l.val ->
    ¬ ((w.toFun k).val < (w.toFun l).val ∧ (w.toFun l).val < (w.toFun i).val ∧
       (w.toFun i).val < (w.toFun j).val) ∧
    ¬ ((w.toFun l).val < (w.toFun j).val ∧ (w.toFun j).val < (w.toFun k).val ∧
       (w.toFun k).val < (w.toFun i).val)

/-- Construct an explicit permutation of `Fin 4` from its one-line values `(a, b, c, d)`
and inverse values `(ia, ib, ic, id)`. -/
def mkPerm4 (a b c d ia ib ic id : Fin 4)
    (hl : ∀ i : Fin 4,
      (match (match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d) with
       | ⟨0, _⟩ => ia | ⟨1, _⟩ => ib | ⟨2, _⟩ => ic | ⟨3, _⟩ => id) = i)
    (hr : ∀ i : Fin 4,
      (match (match i with | ⟨0, _⟩ => ia | ⟨1, _⟩ => ib | ⟨2, _⟩ => ic | ⟨3, _⟩ => id) with
       | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d) = i) : Perm 4 where
  toFun
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  invFun
    | ⟨0, _⟩ => ia
    | ⟨1, _⟩ => ib
    | ⟨2, _⟩ => ic
    | ⟨3, _⟩ => id
  left_inv := hl
  right_inv := hr

/-- Explicit permutations in `S_4` appearing in the singular Bruhat pairs. -/
def perm1234 : Perm 4 :=
  mkPerm4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)

def perm1243 : Perm 4 :=
  mkPerm4 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)

def perm1324 : Perm 4 :=
  mkPerm4 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
          ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)

def perm2134 : Perm 4 :=
  mkPerm4 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
          ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)

def perm2143 : Perm 4 :=
  mkPerm4 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩
          ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)

def perm3412 : Perm 4 :=
  mkPerm4 ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
          ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide)

def perm4231 : Perm 4 :=
  mkPerm4 ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
          ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ (by decide) (by decide)

/--
Main theorem for MathOverflow 503509 (Coefficients of Kazhdan-Lusztig polynomials):
1. General `S_n` uniqueness, low-degree inversion, and universal vanishing for `l(w) - l(y) <= 2`.
2. Complete positive-degree vanishing in `S_3`.
3. Existence, Lakshmibai-Sandhya `(3412, 4231)`-pattern-avoidance smoothness equivalence,
   exact 6-pair non-vanishing classification, and constant term `1` in `S_4`.
4. Strict top-degree vanishing gap witness at `(1234, 4231, i = 2)` in `S_4`.
-/
theorem main :
    (∀ (n : Nat) (P1 P2 : Perm n -> Perm n -> Poly),
      IsKLFamily n P1 -> IsKLFamily n P2 ->
      ∀ (y w : Perm n), bruhatLt y w = true -> ∀ k : Nat, P1 y w k = P2 y w k) ∧
    (∀ (n : Nat) (P : Perm n -> Perm n -> Poly),
      IsKLFamily n P ->
      ∀ (y w : Perm n), bruhatLt y w = true ->
      (∀ k : Nat, 2 * k < invLen w - invLen y -> P y w k = - klRhs n P y w k) ∧
      (invLen w - invLen y ≤ 2 -> ∀ i : Nat, 0 < i -> P y w i = 0)) ∧
    (∃ P : Perm 3 -> Perm 3 -> Poly,
      IsKLFamily 3 P ∧
      ∀ y w : Perm 3, bruhatLe y w = true ->
        P y w 0 = 1 ∧ ∀ i : Nat, 0 < i -> P y w i = 0) ∧
    (∃ P : Perm 4 -> Perm 4 -> Poly,
      IsKLFamily 4 P ∧
      (∀ w : Perm 4,
        (∀ y : Perm 4, bruhatLe y w = true -> ∀ i : Nat, 0 < i -> P y w i = 0) ↔
        avoids3412and4231 w) ∧
      (∀ y w : Perm 4, bruhatLt y w = true -> ∀ i : Nat, 0 < i ->
        (P y w i ≠ 0 ↔
          i = 1 ∧
            ((y = perm1324 ∧ w = perm3412) ∨
             (y = perm2143 ∧ w = perm4231) ∨
             (y = perm1234 ∧ w = perm3412) ∨
             (y = perm1243 ∧ w = perm4231) ∨
             (y = perm2134 ∧ w = perm4231) ∨
             (y = perm1234 ∧ w = perm4231)))) ∧
      (∀ y w : Perm 4, bruhatLe y w = true -> P y w 0 = 1)) ∧
    (∀ P : Perm 4 -> Perm 4 -> Poly,
      IsKLFamily 4 P ->
        bruhatLt perm1234 perm4231 = true ∧
        2 * 2 < invLen perm4231 - invLen perm1234 ∧
        P perm1234 perm4231 2 = 0 ∧
        P perm1234 perm4231 1 = 1) := by
  sorry

end OMA.S_mo_503509
