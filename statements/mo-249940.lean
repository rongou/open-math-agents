import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_249940

/-!
# Kazhdan-Lusztig Basis of the Symmetric Group Algebra K[S_n]

Reference: MathOverflow 249940 (Kazhdan-Lusztig basis of the symmetric group algebra K[S_n]).

For any field K and any n, we construct:
1. The symmetric group S_n as bijections of Fin n with composition, inversion, identity,
   simple reflections s_i, Coxeter length invLen, and Ehresmann Bruhat order bruhatLe.
2. The group algebra K[S_n] = (Perm n -> K) with convolution multiplication algMul,
   addition algAdd, scalar multiplication algSmul, linear combinations algLinComb,
   standard basis algBasis, and sign involution signAut.
3. Exact Kazhdan-Lusztig R-polynomials and the Kazhdan-Lusztig (1979) defining axioms
   IsKLFamily n P for the Kazhdan-Lusztig polynomials P_{y,w}(q) in Z[q].
4. Both standard Kazhdan-Lusztig bases of K[S_n] specialized at q = 1:
     C'_w = sum_{y <= w} P_{y,w}(1) * y
     C_w  = sum_{y <= w} (-1)^(l(w) - l(y)) * P_{y,w}(1) * y

Main theorem proves, for every field K and every n:
(1) Unitriangularity in Bruhat order for both C'_w and C_w.
(2) Basis theorem: both {C'_w} and {C_w} are K-bases of K[S_n] (unique linear expansion).
(3) Sign-involution duality: signAut (C'_w) = (-1)^l(w) * C_w.
(4) Explicit simple-reflection formulas and Hecke quadratic relations at q = 1:
    C'_{s_i} = e + s_i, C_{s_i} = s_i - e,
    C'_{s_i} * C'_{s_i} = 2 * C'_{s_i}, C_{s_i} * C_{s_i} = -2 * C_{s_i}.
(5) Explicit classification in S_3 (every C'_w is the unweighted Bruhat interval sum)
    and S_4 (existence of IsKLFamily 4, and for every IsKLFamily 4 the first non-{0,1}
    coefficient 2 appears at C'_{3412} on {1234, 1324} and at C'_{4231} on
    {1234, 1243, 2134, 2143}).
-/

/-- Permutations of Fin n, represented as bijections. -/
structure Perm (n : Nat) where
  toFun : Fin n -> Fin n
  invFun : Fin n -> Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

def permEqAux : (m : Nat) -> {n : Nat} -> (m ≤ n) -> Perm n -> Perm n -> Bool
  | 0, _, _, _, _ => true
  | m + 1, _, h, p, q =>
    decide (p.toFun ⟨m, h⟩ = q.toFun ⟨m, h⟩) && permEqAux m (Nat.le_of_succ_le h) p q

instance instDecEqPerm (n : Nat) : DecidableEq (Perm n) := fun p q =>
  if h : permEqAux n (Nat.le_refl n) p q = true then
    isTrue (by
      have hfun : p.toFun = q.toFun := by
        funext i
        have haux : ∀ m (hm : m ≤ n), permEqAux m hm p q = true ->
            ∀ k : Fin n, k.val < m -> p.toFun k = q.toFun k := by
          intro m
          induction m with
          | zero => intro _ _ k hk; omega
          | succ m ih =>
            intro hm htrue k hk
            dsimp only [permEqAux] at htrue
            have hboth := Bool.and_eq_true_iff.mp htrue
            by_cases heq : k.val = m
            · have hk' : k = ⟨m, hm⟩ := Fin.ext heq
              rw [hk']
              exact decide_eq_true_eq.mp hboth.1
            · exact ih (Nat.le_of_succ_le hm) hboth.2 k (by omega)
        exact haux n (Nat.le_refl n) h i i.isLt
      cases p with
      | mk pf pi pl pr =>
        cases q with
        | mk qf qi ql qr =>
          dsimp only at hfun
          subst hfun
          have hinv : pi = qi := by
            funext x
            have h1 := pr x
            have h2 := qr x
            have h3 := congrArg pi (h1.trans h2.symm)
            rw [pl, pl] at h3
            exact h3
          subst hinv
          rfl)
  else
    isFalse (by
      intro heq
      subst heq
      have hrefl : ∀ m (hm : m ≤ n), permEqAux m hm p p = true := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          dsimp only [permEqAux]
          rw [decide_eq_true rfl, ih (Nat.le_of_succ_le hm)]
          rfl
      exact h (hrefl n (Nat.le_refl n)))

/-- Identity permutation in S_n. -/
def Perm.one (n : Nat) : Perm n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of permutations in S_n. -/
def Perm.mul {n : Nat} (p q : Perm n) : Perm n where
  toFun i := p.toFun (q.toFun i)
  invFun i := q.invFun (p.invFun i)
  left_inv i := by rw [p.left_inv, q.left_inv]
  right_inv i := by rw [q.right_inv, p.right_inv]

/-- Inverse permutation in S_n. -/
def Perm.inv {n : Nat} (p : Perm n) : Perm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

/-- Simple reflection s_i = (i, i+1) in S_n. -/
def Perm.simpleRefl (n i : Nat) (hi : i + 1 < n) : Perm n :=
  let f : Fin n -> Fin n := fun x =>
    if x.val = i then ⟨i + 1, hi⟩
    else if x.val = i + 1 then ⟨i, by omega⟩
    else x
  have hinv : ∀ x, f (f x) = x := by
    intro x
    dsimp only [f]
    by_cases h1 : x.val = i
    · rw [if_pos h1]; dsimp only
      rw [if_neg (by omega), if_pos rfl]
      exact Fin.ext h1.symm
    · rw [if_neg h1]
      by_cases h2 : x.val = i + 1
      · rw [if_pos h2]; dsimp only
        rw [if_pos rfl]
        exact Fin.ext h2.symm
      · rw [if_neg h2, if_neg h1, if_neg h2]
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }

/-- Insert the element n at position pos into a permutation of Fin n. -/
def Perm.insertAt {n : Nat} (pos : Fin (n + 1)) (p : Perm n) : Perm (n + 1) :=
  let f : Fin (n + 1) -> Fin (n + 1) := fun i =>
    if h1 : i.val < pos.val then
      ⟨(p.toFun ⟨i.val, by omega⟩).val, by omega⟩
    else if h2 : i.val = pos.val then
      ⟨n, by omega⟩
    else
      ⟨(p.toFun ⟨i.val - 1, by omega⟩).val, by omega⟩
  let g : Fin (n + 1) -> Fin (n + 1) := fun j =>
    if h : j.val < n then
      let q := p.invFun ⟨j.val, h⟩
      if q.val < pos.val then ⟨q.val, by omega⟩
      else ⟨q.val + 1, by omega⟩
    else
      pos
  { toFun := f
    invFun := g
    left_inv := by
      intro i
      dsimp only [f, g]
      by_cases h1 : i.val < pos.val
      · rw [dif_pos h1]
        have hlt : (p.toFun ⟨i.val, by omega⟩).val < n := (p.toFun ⟨i.val, by omega⟩).isLt
        rw [dif_pos hlt]
        have hli : p.invFun ⟨(p.toFun ⟨i.val, by omega⟩).val, hlt⟩ = ⟨i.val, by omega⟩ :=
          p.left_inv ⟨i.val, by omega⟩
        have hval : (p.invFun ⟨(p.toFun ⟨i.val, by omega⟩).val, hlt⟩).val = i.val :=
          congrArg Fin.val hli
        dsimp only
        rw [if_pos (by omega)]
        exact Fin.ext hval
      · rw [dif_neg h1]
        by_cases h2 : i.val = pos.val
        · rw [dif_pos h2]
          have hnot : ¬ (n < n) := Nat.lt_irrefl n
          rw [dif_neg hnot]
          exact Fin.ext h2.symm
        · rw [dif_neg h2]
          have hlt : (p.toFun ⟨i.val - 1, by omega⟩).val < n :=
            (p.toFun ⟨i.val - 1, by omega⟩).isLt
          rw [dif_pos hlt]
          have hli : p.invFun ⟨(p.toFun ⟨i.val - 1, by omega⟩).val, hlt⟩ =
              ⟨i.val - 1, by omega⟩ := p.left_inv ⟨i.val - 1, by omega⟩
          have hval : (p.invFun ⟨(p.toFun ⟨i.val - 1, by omega⟩).val, hlt⟩).val = i.val - 1 :=
            congrArg Fin.val hli
          dsimp only
          rw [if_neg (by omega)]
          exact Fin.ext (by dsimp; rw [hval]; omega)
    right_inv := by
      intro j
      dsimp only [f, g]
      by_cases h : j.val < n
      · rw [dif_pos h]
        by_cases hq : (p.invFun ⟨j.val, h⟩).val < pos.val
        · rw [if_pos hq]
          dsimp only
          rw [dif_pos hq]
          have hri : p.toFun (p.invFun ⟨j.val, h⟩) = ⟨j.val, h⟩ := p.right_inv ⟨j.val, h⟩
          exact Fin.ext (by dsimp; exact congrArg Fin.val hri)
        · rw [if_neg hq]
          dsimp only
          have h1 : ¬ ((p.invFun ⟨j.val, h⟩).val + 1 < pos.val) := by omega
          have h2 : ¬ ((p.invFun ⟨j.val, h⟩).val + 1 = pos.val) := by omega
          rw [dif_neg h1, dif_neg h2]
          have hri : p.toFun ⟨(p.invFun ⟨j.val, h⟩).val + 1 - 1, by omega⟩ = ⟨j.val, h⟩ := by
            have hqeq : (⟨(p.invFun ⟨j.val, h⟩).val + 1 - 1, by omega⟩ : Fin n) =
                p.invFun ⟨j.val, h⟩ := Fin.ext (by dsimp)
            rw [hqeq]
            exact p.right_inv ⟨j.val, h⟩
          exact Fin.ext (by dsimp; exact congrArg Fin.val hri)
      · rw [dif_neg h]
        have h1 : ¬ (pos.val < pos.val) := Nat.lt_irrefl _
        rw [dif_neg h1, dif_pos rfl]
        exact Fin.ext (by dsimp; omega) }

/-- List of all n! permutations of Fin n. -/
def allPerms : (n : Nat) -> List (Perm n)
  | 0 => [Perm.one 0]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap (fun pos =>
      (allPerms n).map (Perm.insertAt pos))

/-- Coxeter length l(w): number of inversions {(i,j) : i < j and w(i) > w(j)}. -/
def invLen {n : Nat} (w : Perm n) : Nat :=
  (List.finRange n).foldl (fun acc i =>
    acc + ((List.finRange n).filter (fun j =>
      decide (i.val < j.val) && decide ((w.toFun j).val < (w.toFun i).val))).length) 0

/-- Right multiplication w * s_i by the simple reflection s_i. -/
def swapRight {n : Nat} (w : Perm n) (i : Nat) (hi : i + 1 < n) : Perm n :=
  Perm.mul w (Perm.simpleRefl n i hi)

/-- Rank matrix entry r_w(i, j) = #{a <= i : w(a) <= j}. -/
def rankEntry {n : Nat} (w : Perm n) (i j : Fin n) : Nat :=
  ((List.finRange n).filter (fun a =>
    decide (a.val ≤ i.val) && decide ((w.toFun a).val ≤ j.val))).length

/-- Bruhat order y <= w via Ehresmann rank-matrix criterion. -/
def bruhatLe {n : Nat} (y w : Perm n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      decide (rankEntry w i j ≤ rankEntry y i j)))

/-- Strict Bruhat order y < w. -/
def bruhatLt {n : Nat} (y w : Perm n) : Bool :=
  bruhatLe y w && decide (invLen y < invLen w)

/-- Formal integer polynomials represented by coefficient sequences Nat -> Int. -/
abbrev Poly := Nat -> Int

def polyZero : Poly := fun _ => 0
def polyOne : Poly := fun k => if k = 0 then 1 else 0
def polyAdd (p q : Poly) : Poly := fun k => p k + q k
def polySub (p q : Poly) : Poly := fun k => p k - q k
def polyShift1 (p : Poly) : Poly := fun k => match k with | 0 => 0 | m + 1 => p m
def polyMulQSub1 (p : Poly) : Poly :=
  fun k => match k with | 0 => -p 0 | m + 1 => p m - p (m + 1)

def listIntSum (l : List Int) : Int :=
  l.foldr (· + ·) 0

def polyMul (p q : Poly) : Poly :=
  fun k => listIntSum ((List.range (k + 1)).map (fun j => p j * q (k - j)))

def polyRev (d : Nat) (p : Poly) : Poly :=
  fun k => if k ≤ d then p (d - k) else 0

/-- Evaluation of a polynomial of degree <= d at q = 1. -/
def polyEvalOne (d : Nat) (p : Poly) : Int :=
  listIntSum ((List.range (d + 1)).map p)

/-- First right descent index i with w(i) > w(i + 1). -/
def firstDescentAux {n : Nat} (w : Perm n) : (m : Nat) -> m ≤ n -> Option { i : Nat // i + 1 < n }
  | 0, _ => none
  | 1, _ => none
  | m + 2, h =>
    match firstDescentAux w (m + 1) (by omega) with
    | some idx => some idx
    | none =>
      if (w.toFun ⟨m + 1, by omega⟩).val < (w.toFun ⟨m, by omega⟩).val then
        some ⟨m, by omega⟩
      else
        none

/-- Kazhdan-Lusztig R-polynomial R_{y,w}(q) via recursive descent reduction. -/
def klRAux {n : Nat} : Nat -> Perm n -> Perm n -> Poly
  | 0, y, w => if y = w then polyOne else polyZero
  | fuel + 1, y, w =>
    if !bruhatLe y w then polyZero
    else if y = w then polyOne
    else
      match firstDescentAux w n (Nat.le_refl n) with
      | none => polyZero
      | some ⟨i, hi⟩ =>
        let ws := swapRight w i hi
        let ys := swapRight y i hi
        if (y.toFun ⟨i + 1, hi⟩).val < (y.toFun ⟨i, by omega⟩).val then
          klRAux fuel ys ws
        else
          polyAdd (polyShift1 (klRAux fuel ys ws)) (polyMulQSub1 (klRAux fuel y ws))

def klR {n : Nat} (y w : Perm n) : Poly :=
  klRAux (invLen w) y w

/-- Right-hand side sum_{y < z <= w} R_{y,z}(q) * P_{z,w}(q) of the KL bar-invariance equation. -/
def klRhs (n : Nat) (P : Perm n -> Perm n -> Poly) (y w : Perm n) : Poly :=
  fun k =>
    listIntSum ((allPerms n).map (fun z =>
      if bruhatLt y z && (decide (z = w) || bruhatLt z w) then
        polyMul (klR y z) (P z w) k
      else
        0))

/-- Exact Kazhdan-Lusztig (1979) defining axioms for the KL polynomial family {P_{y,w}}. -/
structure IsKLFamily (n : Nat) (P : Perm n -> Perm n -> Poly) : Prop where
  zero_of_not_le : ∀ y w, bruhatLe y w = false -> ∀ k, P y w k = 0
  diag : ∀ w k, P w w k = polyOne k
  deg_bound : ∀ y w, bruhatLt y w = true -> ∀ k, invLen w - invLen y ≤ 2 * k -> P y w k = 0
  bar_inv : ∀ y w, bruhatLt y w = true ->
    ∀ k, polySub (polyRev (invLen w - invLen y) (P y w)) (P y w) k = klRhs n P y w k

/-- The symmetric group algebra K[S_n] = { f : S_n -> K }. -/
abbrev GroupAlg (n : Nat) (K : Type) := Perm n -> K

def algSum {K : Type} [Field K] (l : List K) : K :=
  l.foldr (· + ·) 0

def algAdd {n : Nat} {K : Type} [Field K] (f g : GroupAlg n K) : GroupAlg n K :=
  fun w => f w + g w

def algSub {n : Nat} {K : Type} [Field K] (f g : GroupAlg n K) : GroupAlg n K :=
  fun w => f w - g w

def algSmul {n : Nat} {K : Type} [Field K] (a : K) (f : GroupAlg n K) : GroupAlg n K :=
  fun w => a * f w

/-- Standard permutation basis element e_w in K[S_n]. -/
def algBasis {n : Nat} {K : Type} [Field K] (w : Perm n) : GroupAlg n K :=
  fun u => if u = w then 1 else 0

/-- K-linear combination sum_{w in S_n} c(w) * b(w) in K[S_n]. -/
def algLinComb {n : Nat} {K : Type} [Field K]
    (c : Perm n -> K) (b : Perm n -> GroupAlg n K) : GroupAlg n K :=
  fun u => algSum ((allPerms n).map (fun w => c w * b w u))

/-- Group algebra convolution multiplication (f * g)(w) = sum_{u in S_n} f(u) * g(u^{-1} * w). -/
def algMul {n : Nat} {K : Type} [Field K] (f g : GroupAlg n K) : GroupAlg n K :=
  fun w => algSum ((allPerms n).map (fun u => f u * g (Perm.mul (Perm.inv u) w)))

def signPow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Sign involution iota(sum a_w * w) = sum (-1)^l(w) * a_w * w on K[S_n]. -/
def signAut {n : Nat} {K : Type} [Field K] (f : GroupAlg n K) : GroupAlg n K :=
  fun w => (signPow (invLen w) : K) * f w

/-- First (unsigned) Kazhdan-Lusztig basis element C'_w = sum_{y <= w} P_{y,w}(1) * y in K[S_n]. -/
def klBasisC' (n : Nat) {K : Type} [Field K] (P : Perm n -> Perm n -> Poly) (w : Perm n) :
    GroupAlg n K :=
  fun y => if bruhatLe y w then (polyEvalOne (invLen w) (P y w) : K) else 0

/-- Second (signed) Kazhdan-Lusztig basis element C_w = sum_{y <= w} (-1)^(l(w)-l(y)) P_{y,w}(1) * y. -/
def klBasisC (n : Nat) {K : Type} [Field K] (P : Perm n -> Perm n -> Poly) (w : Perm n) :
    GroupAlg n K :=
  fun y =>
    if bruhatLe y w then
      (signPow (invLen w + invLen y) * polyEvalOne (invLen w) (P y w) : K)
    else 0

/-- Helper to build explicit permutations in S_4 from one-line notation. -/
def mkPerm4 (a0 a1 a2 a3 : Fin 4) (b0 b1 b2 b3 : Fin 4)
    (hl : ∀ i : Fin 4,
      (match (match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3).val with
        | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) = i)
    (hr : ∀ i : Fin 4,
      (match (match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3).val with
        | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) = i) : Perm 4 where
  toFun i := match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  invFun i := match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  left_inv := hl
  right_inv := hr

def perm1234 : Perm 4 := mkPerm4 0 1 2 3 0 1 2 3 (by decide) (by decide)
def perm1243 : Perm 4 := mkPerm4 0 1 3 2 0 1 3 2 (by decide) (by decide)
def perm1324 : Perm 4 := mkPerm4 0 2 1 3 0 2 1 3 (by decide) (by decide)
def perm2134 : Perm 4 := mkPerm4 1 0 2 3 1 0 2 3 (by decide) (by decide)
def perm2143 : Perm 4 := mkPerm4 1 0 3 2 1 0 3 2 (by decide) (by decide)
def perm3412 : Perm 4 := mkPerm4 2 3 0 1 2 3 0 1 (by decide) (by decide)
def perm4231 : Perm 4 := mkPerm4 3 1 2 0 3 1 2 0 (by decide) (by decide)

theorem main :
    -- (1) Unitriangularity in Bruhat order for every n, every field K, and every KL family
    (∀ (n : Nat) (K : Type) [Field K] (P : Perm n -> Perm n -> Poly), IsKLFamily n P ->
      ∀ w : Perm n,
        klBasisC' n (K := K) P w w = 1 ∧
        klBasisC n (K := K) P w w = 1 ∧
        ∀ y : Perm n, bruhatLe y w = false ->
          klBasisC' n (K := K) P w y = 0 ∧ klBasisC n (K := K) P w y = 0) ∧
    -- (2) Basis theorem: both {C'_w} and {C_w} are K-bases of K[S_n]
    (∀ (n : Nat) (K : Type) [Field K] (P : Perm n -> Perm n -> Poly), IsKLFamily n P ->
      ∀ f : GroupAlg n K,
        (∃ c : Perm n -> K,
          algLinComb c (klBasisC' n (K := K) P) = f ∧
          ∀ c' : Perm n -> K, algLinComb c' (klBasisC' n (K := K) P) = f -> c' = c) ∧
        (∃ c : Perm n -> K,
          algLinComb c (klBasisC n (K := K) P) = f ∧
          ∀ c' : Perm n -> K, algLinComb c' (klBasisC n (K := K) P) = f -> c' = c)) ∧
    -- (3) Sign-involution duality: iota(C'_w) = (-1)^l(w) * C_w
    (∀ (n : Nat) (K : Type) [Field K] (P : Perm n -> Perm n -> Poly), IsKLFamily n P ->
      ∀ w : Perm n,
        signAut (klBasisC' n (K := K) P w) =
          algSmul (signPow (invLen w) : K) (klBasisC n (K := K) P w)) ∧
    -- (4) Simple reflections: C'_{s_i} = e + s_i, C_{s_i} = s_i - e, and quadratic relations
    (∀ (n : Nat) (K : Type) [Field K] (P : Perm n -> Perm n -> Poly), IsKLFamily n P ->
      ∀ (i : Nat) (hi : i + 1 < n),
        let e : Perm n := Perm.one n
        let s : Perm n := Perm.simpleRefl n i hi
        klBasisC' n (K := K) P s = algAdd (algBasis e) (algBasis s) ∧
        klBasisC n (K := K) P s = algSub (algBasis s) (algBasis e) ∧
        algMul (klBasisC' n (K := K) P s) (klBasisC' n (K := K) P s) =
          algSmul (2 : K) (klBasisC' n (K := K) P s) ∧
        algMul (klBasisC n (K := K) P s) (klBasisC n (K := K) P s) =
          algSmul (-2 : K) (klBasisC n (K := K) P s)) ∧
    -- (5) Explicit S_3 and S_4 realizations, including the first non-{0,1} coefficient 2 in S_4
    ((∃ P3 : Perm 3 -> Perm 3 -> Poly, IsKLFamily 3 P3) ∧
     (∀ (K : Type) [Field K] (P3 : Perm 3 -> Perm 3 -> Poly), IsKLFamily 3 P3 ->
       ∀ y w : Perm 3, bruhatLe y w = true -> klBasisC' 3 (K := K) P3 w y = 1) ∧
     (∃ P4 : Perm 4 -> Perm 4 -> Poly, IsKLFamily 4 P4) ∧
     (∀ (K : Type) [Field K] (P4 : Perm 4 -> Perm 4 -> Poly), IsKLFamily 4 P4 ->
       klBasisC' 4 (K := K) P4 perm3412 perm1234 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm3412 perm1324 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm1234 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm1243 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm2134 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm2143 = (2 : K))) := by
  sorry

end OMA.S_mo_249940
