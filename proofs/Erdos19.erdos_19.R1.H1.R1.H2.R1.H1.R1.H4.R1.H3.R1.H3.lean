import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1

-- Step Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3: hypothesis H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.lean of this repository (by @parker-spec, merged in batch PR #171481),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: H3 is the special case of that theorem with n = 12, where every line has at most as many points as the line b.

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4`:
complete linear spaces on `n = 11` (`|b| = 5`) and `n = 12` (`|b| = 6`) with `u = 6` points outside `b`.

Architecture:
1. Analytic closures for trace max-block-size `6` (`|LU| = 1`), `5` (`|LU| = 6`), and the unique
   4-triple `K_4`-skeleton space `4triK4` (direct explicit matching + König edge-coloring).
2. Complete classification of all remaining `u = 6` linear spaces on `Fin 6` into 7 canonical
   isomorphism types (`tri+quad`, `3tri`, `1quad`, `2intTri`, `2disjTri`, `1tri`, `K_6`).
3. Compact 1,135-state kernel-checked `BTree` certificate modulo `Aut(F_U)` over all size-≥2
   `b`-point cliques (≤ 6 cliques), with pigeonhole matching witnesses (`Wit.direct`, `Wit.hitDisj`,
   `Wit.split`) discharging BOTH `(n = 12, |b| = 6)` and `(n = 11, |b| = 5)` via
   `E19NearBlock.color_of_small_outside`, `E19SmallOutside.color_of_small_outside_eq`, and
   `E19SmallOutside.color_of_small_outside_plus1`.
-/

open Finset

namespace E19U6Cert

inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .leaf, _ => none
  | .node v l r, i =>
    if i == 0 then some v
    else if i % 2 == 1 then l.get? (i / 2)
    else r.get? ((i - 1) / 2)

def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .leaf => true
  | .node v l r => p v && l.all p && r.all p

theorem BTree.all_node {α : Type} {p : α → Bool} {v : α} {l r : BTree α}
    (hv : p v = true) (hl : l.all p = true) (hr : r.all p = true) :
    (BTree.node v l r).all p = true := by
  simp [BTree.all, hv, hl, hr]

theorem BTree.all_get? {α : Type} {p : α → Bool} {t : BTree α}
    (hall : t.all p = true) {i : Nat} {v : α} (hget : t.get? i = some v) : p v = true := by
  induction t generalizing i with
  | leaf => simp [BTree.get?] at hget
  | node x l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at hall
    simp only [BTree.get?] at hget
    split_ifs at hget with h0 h1
    · cases hget; exact hall.1.1
    · exact ihl hall.1.2 hget
    · exact ihr hall.2 hget

def spaceBlocks : Nat → List Nat
  | 0 => [15,49,18,34,20,36,24,40]
  | 1 => [7,25,42,33,18,12,20,36,48]
  | 2 => [15,17,33,18,34,20,36,24,40,48]
  | 3 => [7,25,33,10,18,34,12,20,36,40,48]
  | 4 => [7,56,9,17,33,10,18,34,12,20,36]
  | 5 => [7,9,17,33,10,18,34,12,20,36,24,40,48]
  | _ => [3,5,9,17,33,6,10,18,34,12,20,36,24,40,48]

def decode6 (mask : Nat) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

def encode6 (s : Finset (Fin 6)) : Nat :=
  s.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def pop6 (mask : Nat) : Nat :=
  (if mask.testBit 0 then 1 else 0) +
  (if mask.testBit 1 then 1 else 0) +
  (if mask.testBit 2 then 1 else 0) +
  (if mask.testBit 3 then 1 else 0) +
  (if mask.testBit 4 then 1 else 0) +
  (if mask.testBit 5 then 1 else 0)

def pop15Go (mask : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (if mask.testBit i then 1 else 0) + pop15Go mask i

def pop15 (mask : Nat) : Nat := pop15Go mask 15

def p6 (p i : Nat) : Nat :=
  match i with
  | 0 => p % 6
  | 1 => (p / 6) % 6
  | 2 => (p / 36) % 6
  | 3 => (p / 216) % 6
  | 4 => (p / 1296) % 6
  | _ => (p / 7776) % 6

def isPerm6 (p : Nat) : Bool :=
  (List.range 6).all (fun j => (List.range 6).any (fun i => p6 p i == j))

def mapMask6 (p mask : Nat) : Nat :=
  (if mask.testBit 0 then 2 ^ p6 p 0 else 0) |||
  (if mask.testBit 1 then 2 ^ p6 p 1 else 0) |||
  (if mask.testBit 2 then 2 ^ p6 p 2 else 0) |||
  (if mask.testBit 3 then 2 ^ p6 p 3 else 0) |||
  (if mask.testBit 4 then 2 ^ p6 p 4 else 0) |||
  (if mask.testBit 5 then 2 ^ p6 p 5 else 0)

def preservesB (B : List Nat) (p : Nat) : Bool :=
  B.all (fun blk => B.contains (mapMask6 p blk))

def mapLineIdx (B : List Nat) (p i : Nat) : Nat :=
  B.idxOf (mapMask6 p (B.getD i 0))

def mapCliqueGo (B : List Nat) (p c : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let rest := mapCliqueGo B p c i
    if c.testBit i then rest ||| (2 ^ mapLineIdx B p i) else rest

def mapClique (B : List Nat) (p c : Nat) : Nat :=
  mapCliqueGo B p c B.length

inductive Wit where
  | direct (k : Nat) (col : List Nat)
  | hitDisj (alts : List (Nat × Nat × List Nat))
  | split (sEq : Nat) (wEq : Wit) (wGt : Wit)

structure Row where
  sp : Nat
  cliques : List Nat
  exts : List (Nat × Nat × Nat)
  wit12 : Wit
  wit11 : Wit

def allLtGo (n : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => f i && allLtGo n f i

def allLt (n : Nat) (f : Nat → Bool) : Bool := allLtGo n f n

def anyLtGo (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i + 1 => f i || anyLtGo f i

def ucovMaskGo (B col : List Nat) (skipMask c : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let rest := ucovMaskGo B col skipMask c i
    if !skipMask.testBit i && col.getD i 0 == c then rest ||| B.getD i 0 else rest

def ucovMask (B col : List Nat) (skipMask c : Nat) : Nat :=
  ucovMaskGo B col skipMask c B.length

def countLeGo (f : Nat → Nat) (bound : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (if f i ≤ bound then 1 else 0) + countLeGo f bound i

def checkColor (B cliques : List Nat) (bCard b0Max skipMask k : Nat) (col : List Nat) : Bool :=
  let m := B.length
  col.length == m &&
  decide (k ≤ bCard + 1) &&
  allLt m (fun i => skipMask.testBit i || decide (col.getD i 0 < k)) &&
  allLt m (fun i =>
    if skipMask.testBit i then true
    else allLt i (fun j =>
      if skipMask.testBit j || col.getD i 0 != col.getD j 0 then true
      else ((B.getD i 0 &&& B.getD j 0) == 0) &&
           cliques.all (fun c => !(c.testBit i && c.testBit j)))) &&
  (if decide (k + 1 ≤ bCard) then true
   else
     let cnt5 := countLeGo (fun c => pop6 (ucovMask B col skipMask c)) 5 k
     if k == bCard then decide (b0Max ≤ cnt5)
     else
       let cnt4 := countLeGo (fun c => pop6 (ucovMask B col skipMask c)) 4 k
       decide (2 * b0Max ≤ cnt5) && decide (b0Max ≤ cnt4))

def isValidMatching (B : List Nat) (used skipMask : Nat) : Bool :=
  let m := B.length
  (skipMask &&& used) == 0 &&
  decide (skipMask < 2 ^ m) &&
  allLt m (fun i =>
    if !skipMask.testBit i then true
    else allLt i (fun j =>
      if !skipMask.testBit j then true
      else (B.getD i 0 &&& B.getD j 0) == 0))

def pairwiseDisjMasks : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => (x &&& y) == 0) && pairwiseDisjMasks xs

def checkWit (B cliques : List Nat) (used bCard rLen maxS b0Max : Nat) : Wit → Bool
  | .direct k col => checkColor B cliques bCard b0Max 0 k col
  | .hitDisj alts =>
    decide (maxS + 1 ≤ alts.length) &&
    pairwiseDisjMasks (alts.map Prod.fst) &&
    alts.all (fun a => isValidMatching B used a.1 && checkColor B cliques bCard b0Max a.1 a.2.1 a.2.2)
  | .split sEq wEq wGt =>
    checkWit B cliques used bCard rLen (Nat.min maxS sEq) b0Max wEq &&
    checkWit B cliques used bCard rLen maxS (bCard - rLen - (sEq + 1)) wGt

def checkExtsCovered (B : List Nat) (used : Nat) (has2 : Bool) (exts : List (Nat × Nat × Nat)) : Bool :=
  let m := B.length
  allLt m (fun j =>
    if used.testBit j then true
    else allLt j (fun i =>
      if used.testBit i || (B.getD i 0 &&& B.getD j 0) != 0 then true
      else
        let m2 := 2 ^ i ||| 2 ^ j
        exts.any (fun e => e.1 == m2) &&
        (if has2 then true
         else allLt i (fun h =>
           if used.testBit h || (B.getD h 0 &&& B.getD i 0) != 0 || (B.getD h 0 &&& B.getD j 0) != 0 then true
           else exts.any (fun e => e.1 == (2 ^ h ||| m2))))))

def checkRow (tree : BTree Row) (r : Row) : Bool :=
  let B := spaceBlocks r.sp
  let rLen := r.cliques.length
  let used := r.cliques.foldl (· ||| ·) 0
  decide (r.sp < 7) &&
  decide (rLen ≤ 6) &&
  (if decide (rLen < 6) then
    let has2 := r.cliques.any (fun c => pop15 c == 2)
    r.exts.all (fun e =>
      isPerm6 e.2.2 && preservesB B e.2.2 &&
      match tree.get? e.2.1 with
      | none => false
      | some dst =>
        dst.sp == r.sp &&
        dst.cliques.length == rLen + 1 &&
        (e.1 :: r.cliques).all (fun c => dst.cliques.contains (mapClique B e.2.2 c)) &&
        dst.cliques.all (fun d => (e.1 :: r.cliques).any (fun c => mapClique B e.2.2 c == d))) &&
    checkExtsCovered B used has2 r.exts
   else true) &&
  checkWit B r.cliques used 6 rLen (6 - rLen) (6 - rLen) r.wit12 &&
  (if decide (rLen ≤ 5) then checkWit B r.cliques used 5 rLen (5 - rLen) (5 - rLen) r.wit11 else true)

local instance : Std.Commutative (· ||| · : Nat → Nat → Nat) := ⟨Nat.or_comm⟩
local instance : Std.Associative (· ||| · : Nat → Nat → Nat) := ⟨Nat.or_assoc⟩

private theorem spaceBlocks_props : ∀ sp < 7,
    (spaceBlocks sp).Nodup ∧
    (spaceBlocks sp).all (fun m => decide (m < 64)) = true ∧
    (spaceBlocks sp).length ≤ 15 := by
  intro sp hsp
  have h1 : (List.range 7).all (fun s => (spaceBlocks s).all (fun m => decide (m < 64)) && decide ((spaceBlocks s).length ≤ 15)) = true := by decide
  have hm := List.all_eq_true.mp h1 sp (List.mem_range.mpr hsp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hnod : (spaceBlocks sp).Nodup := by
    interval_cases sp <;> decide
  exact ⟨hnod, hm.1, hm.2⟩

theorem allLt_spec {n : Nat} {f : Nat → Bool} (h : allLt n f = true) {i : Nat} (hi : i < n) : f i = true := by
  have go : ∀ k, allLtGo n f k = true → ∀ j < k, f j = true := by
    intro k hk
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      simp only [allLtGo, Bool.and_eq_true] at hk
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hk.1
      · exact ih hk.2 j (by omega)
  exact go n h i hi

theorem pop6_eq (mask : Nat) : pop6 mask = (decode6 mask).card := by
  unfold decode6 pop6
  rw [Finset.card_filter, Fin.sum_univ_six]
  rfl

theorem pop15Go_eq (mask : Nat) : ∀ k, pop15Go mask k = ((Finset.range k).filter (fun i => mask.testBit i)).card
  | 0 => by simp [pop15Go]
  | k + 1 => by
    rw [pop15Go, pop15Go_eq mask k, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Nat.add_comm]
    · simp

theorem pop15_eq (mask : Nat) : pop15 mask = ((Finset.range 15).filter (fun i => mask.testBit i)).card :=
  pop15Go_eq mask 15

theorem countLeGo_eq (f : Nat → Nat) (bound : Nat) :
    ∀ k, countLeGo f bound k = ((Finset.univ : Finset (Fin k)).filter (fun c => f c.val ≤ bound)).card
  | 0 => by simp [countLeGo]
  | k + 1 => by
    rw [countLeGo, countLeGo_eq f bound k]
    have hsplit : (Finset.univ : Finset (Fin (k + 1))).filter (fun c => f c.val ≤ bound) =
        ((Finset.univ : Finset (Fin k)).filter (fun c => f c.val ≤ bound)).map
          ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ∪
        (if f k ≤ bound then {Fin.last k} else ∅) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      split_ifs with hk
      · simp only [Finset.mem_singleton]
        constructor
        · intro hfc
          by_cases hlt : c.val < k
          · exact Or.inl ⟨⟨c.val, hlt⟩, hfc, Fin.ext rfl⟩
          · exact Or.inr (Fin.ext (by simp [Fin.last]; have := c.isLt; omega))
        · rintro (⟨c', hc', rfl⟩ | rfl)
          · exact hc'
          · exact hk
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · intro hfc
          have hne : c.val ≠ k := fun heq => hk (heq ▸ hfc)
          exact ⟨⟨c.val, by have := c.isLt; omega⟩, hfc, Fin.ext rfl⟩
        · rintro ⟨c', hc', rfl⟩; exact hc'
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_map]
      split_ifs with hk <;> simp [Nat.add_comm]
    · refine Finset.disjoint_left.mpr fun c hc1 hc2 => ?_
      obtain ⟨c', _, rfl⟩ := Finset.mem_map.mp hc1
      split_ifs at hc2 with hk
      · have hval := congrArg Fin.val (Finset.mem_singleton.mp hc2)
        have := c'.isLt; simp at hval; omega
      · exact Finset.notMem_empty _ hc2

theorem p6_lt (p i : Nat) : p6 p i < 6 := by
  unfold p6
  split <;> omega

noncomputable def toEquiv6 (p : Nat) (hp : isPerm6 p = true) : Equiv.Perm (Fin 6) :=
  let f : Fin 6 → Fin 6 := fun i => ⟨p6 p i.val, p6_lt p i.val⟩
  have hsurj : Function.Surjective f := fun j => by
    have h1 := List.all_eq_true.mp hp j.val (List.mem_range.mpr j.isLt)
    obtain ⟨i, hiR, hiEq⟩ := List.any_eq_true.mp h1
    exact ⟨⟨i, List.mem_range.mp hiR⟩, Fin.ext (beq_iff_eq.mp hiEq)⟩
  Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

theorem toEquiv6_apply (p : Nat) (hp : isPerm6 p = true) (i : Fin 6) :
    (toEquiv6 p hp i).val = p6 p i.val := rfl

theorem decode6_mapMask6 (p : Nat) (hp : isPerm6 p = true) (mask : Nat) :
    decode6 (mapMask6 p mask) = (decode6 mask).image (toEquiv6 p hp) := by
  ext j
  simp only [decode6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have htb : (mapMask6 p mask).testBit j.val = true ↔
      ∃ i : Fin 6, mask.testBit i.val = true ∧ p6 p i.val = j.val := by
    unfold mapMask6
    have hbit : ∀ (k : Nat), (if mask.testBit k then 2 ^ p6 p k else 0).testBit j.val = true ↔
        mask.testBit k = true ∧ p6 p k = j.val := by
      intro k
      split_ifs with h
      · simp [h, Nat.testBit_two_pow, eq_comm]
      · simp [h]
    simp only [Nat.testBit_or, Bool.or_eq_true, hbit]
    constructor
    · rintro (((((h0 | h1) | h2) | h3) | h4) | h5)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
      · exact ⟨5, h5⟩
    · rintro ⟨i, hi1, hi2⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hi1, hi2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hi1, hi2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hi1, hi2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hi1, hi2⟩))
      · exact Or.inl (Or.inr ⟨hi1, hi2⟩)
      · exact Or.inr ⟨hi1, hi2⟩
  rw [htb]
  constructor
  · rintro ⟨i, hi1, hi2⟩; exact ⟨i, hi1, Fin.ext hi2⟩
  · rintro ⟨i, hi1, hi2⟩; exact ⟨i, hi1, congrArg Fin.val hi2⟩

theorem decode6_and_zero {a b : Nat} (h : (a &&& b) = 0) : Disjoint (decode6 a) (decode6 b) := by
  refine Finset.disjoint_left.mpr fun i ha hb => ?_
  have h1 := (Finset.mem_filter.mp ha).2
  have h2 := (Finset.mem_filter.mp hb).2
  have h3 : (a &&& b).testBit i.val = true := by rw [Nat.testBit_and, h1, h2]; rfl
  rw [h, Nat.zero_testBit] at h3; cases h3

theorem decode6_inj {a b : Nat} (ha : a < 64) (hb : b < 64) (h : decode6 a = decode6 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have hmem : (⟨i, hi⟩ : Fin 6) ∈ decode6 a ↔ (⟨i, hi⟩ : Fin 6) ∈ decode6 b := by rw [h]
    simp only [decode6, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · have h1 : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 6) ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have h2 : b.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 6) hb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [h1, h2]

theorem mapLineIdx_spec {sp p : Nat} (hsp : sp < 7) (hp : isPerm6 p = true)
    (hpres : preservesB (spaceBlocks sp) p = true) :
    let B := spaceBlocks sp
    (∀ i < B.length, mapLineIdx B p i < B.length ∧
      B.getD (mapLineIdx B p i) 0 = mapMask6 p (B.getD i 0)) ∧
    (∀ i < B.length, ∀ j < B.length, mapLineIdx B p i = mapLineIdx B p j → i = j) := by
  intro B
  obtain ⟨hnod, hlt64, _⟩ := spaceBlocks_props sp hsp
  have hgetD_mem : ∀ i < B.length, B.getD i 0 ∈ B := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hmem_img : ∀ i < B.length, mapMask6 p (B.getD i 0) ∈ B := fun i hi =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hpres _ (hgetD_mem i hi))
  have h1 : ∀ i < B.length, mapLineIdx B p i < B.length ∧
      B.getD (mapLineIdx B p i) 0 = mapMask6 p (B.getD i 0) := by
    intro i hi
    have hmem := hmem_img i hi
    have hlt : mapLineIdx B p i < B.length := List.idxOf_lt_length_iff.mpr hmem
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  refine ⟨h1, ?_⟩
  intro i hi j hj heq
  have hmask_eq : mapMask6 p (B.getD i 0) = mapMask6 p (B.getD j 0) := by
    rw [← (h1 i hi).2, ← (h1 j hj).2, heq]
  have hdec_eq : (decode6 (B.getD i 0)).image (toEquiv6 p hp) = (decode6 (B.getD j 0)).image (toEquiv6 p hp) := by
    rw [← decode6_mapMask6 p hp, ← decode6_mapMask6 p hp, hmask_eq]
  have hdec : decode6 (B.getD i 0) = decode6 (B.getD j 0) := by
    ext x
    have hx : toEquiv6 p hp x ∈ (decode6 (B.getD i 0)).image (toEquiv6 p hp) ↔
        toEquiv6 p hp x ∈ (decode6 (B.getD j 0)).image (toEquiv6 p hp) := by rw [hdec_eq]
    simpa only [Finset.mem_image, (toEquiv6 p hp).injective.eq_iff, exists_eq_right] using hx
  have hi64 : B.getD i 0 < 64 := decide_eq_true_eq.mp (List.all_eq_true.mp hlt64 _ (hgetD_mem i hi))
  have hj64 : B.getD j 0 < 64 := decide_eq_true_eq.mp (List.all_eq_true.mp hlt64 _ (hgetD_mem j hj))
  have hval_eq : B.getD i 0 = B.getD j 0 := decode6_inj hi64 hj64 hdec
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hval_eq
  exact (List.Nodup.getElem_inj_iff hnod).mp hval_eq

theorem mapClique_testBit (sp p : Nat) (c : Nat) :
    let B := spaceBlocks sp
    ∀ j, (mapClique B p c).testBit j = true ↔
      ∃ i < B.length, c.testBit i = true ∧ mapLineIdx B p i = j := by
  intro B
  have go : ∀ k j, (mapCliqueGo B p c k).testBit j = true ↔
      ∃ i < k, c.testBit i = true ∧ mapLineIdx B p i = j := by
    intro k
    induction k with
    | zero => intro j; simp [mapCliqueGo]
    | succ k ih =>
      intro j
      simp only [mapCliqueGo]
      split_ifs with hck
      · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
        constructor
        · rintro (⟨i, hik, hci, hm⟩ | hm)
          · exact ⟨i, by omega, hci, hm⟩
          · exact ⟨k, by omega, hck, hm⟩
        · rintro ⟨i, hik, hci, hm⟩
          by_cases heq : i = k
          · subst heq; exact Or.inr hm
          · exact Or.inl ⟨i, by omega, hci, hm⟩
      · rw [ih]
        constructor
        · rintro ⟨i, hik, hci, hm⟩; exact ⟨i, by omega, hci, hm⟩
        · rintro ⟨i, hik, hci, hm⟩
          have hne : i ≠ k := fun h => hck (h ▸ hci)
          exact ⟨i, by omega, hci, hm⟩
  exact go B.length

theorem ucovMask_testBit (B col : List Nat) (skipMask c j : Nat) :
    (ucovMask B col skipMask c).testBit j = true ↔
      ∃ i < B.length, skipMask.testBit i = false ∧ col.getD i 0 = c ∧ (B.getD i 0).testBit j = true := by
  have go : ∀ k, (ucovMaskGo B col skipMask c k).testBit j = true ↔
      ∃ i < k, skipMask.testBit i = false ∧ col.getD i 0 = c ∧ (B.getD i 0).testBit j = true := by
    intro k
    induction k with
    | zero => simp [ucovMaskGo]
    | succ k ih =>
      simp only [ucovMaskGo]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        simp only [Nat.testBit_or, Bool.or_eq_true, ih]
        constructor
        · rintro (⟨i, hik, h1, h2, h3⟩ | h3)
          · exact ⟨i, by omega, h1, h2, h3⟩
          · exact ⟨k, by omega, hcond.1, hcond.2, h3⟩
        · rintro ⟨i, hik, h1, h2, h3⟩
          by_cases heq : i = k
          · subst heq; exact Or.inr h3
          · exact Or.inl ⟨i, by omega, h1, h2, h3⟩
      · rw [ih]
        constructor
        · rintro ⟨i, hik, h1, h2, h3⟩; exact ⟨i, by omega, h1, h2, h3⟩
        · rintro ⟨i, hik, h1, h2, h3⟩
          have hne : i ≠ k := fun h => by
            subst h; apply hcond
            simp only [h1, h2, Bool.not_false, Bool.true_and, beq_self_eq_true]
          exact ⟨i, by omega, h1, h2, h3⟩
  exact go B.length

theorem foldl_or_testBit (L : List Nat) (i : Nat) :
    (L.foldl (· ||| ·) 0).testBit i = true ↔ ∃ c ∈ L, c.testBit i = true := by
  have go : ∀ (acc : Nat) (xs : List Nat),
      (xs.foldl (· ||| ·) acc).testBit i = true ↔ acc.testBit i = true ∨ ∃ c ∈ xs, c.testBit i = true := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨c, hc, hci⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inl rfl, h⟩
        · exact Or.inr ⟨c, Or.inr hc, hci⟩
      · rintro (h | ⟨c, rfl | hc, hci⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hci)
        · exact Or.inr ⟨c, hc, hci⟩
  simpa using go 0 L

theorem pairwiseDisjMasks_spec {xs : List Nat} (h : pairwiseDisjMasks xs = true)
    {a b : Nat} (ha : a < xs.length) (hb : b < xs.length) (hne : a ≠ b) :
    (xs[a] &&& xs[b]) = 0 := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [pairwiseDisjMasks, Bool.and_eq_true] at h
    rcases a with _ | a <;> rcases b with _ | b
    · exact absurd rfl hne
    · exact beq_iff_eq.mp (List.all_eq_true.mp h.1 (xs[b]'(by simpa using hb)) (List.getElem_mem (by simpa using hb)))
    · rw [Nat.and_comm]
      exact beq_iff_eq.mp (List.all_eq_true.mp h.1 (xs[a]'(by simpa using ha)) (List.getElem_mem (by simpa using ha)))
    · exact ih h.2 (by simpa using ha) (by simpa using hb) (fun heq => hne (by omega))

section Soundness

open scoped Classical

private def LU {n : Nat} (L : Finset (Finset (Fin n))) (b : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)

private def bZero {n : Nat} (L : Finset (Finset (Fin n))) (b : Finset (Fin n)) : Finset (Fin n) :=
  b.filter (fun x => ∀ a ∈ LU L b, x ∉ a)

/-- Predicate stating that `lineOf : Fin m → Finset (Fin n)` bijects onto `LU L b` with
`Fin 6` traces matching `B = spaceBlocks sp` under `eU : Fin 6 ≃ {y // y ∈ Finset.univ \ b}`. -/
private def MatchesSpace {n : Nat} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (sp : Nat) (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (lineOf : Fin (spaceBlocks sp).length → Finset (Fin n)) : Prop :=
  (∀ i, lineOf i ∈ LU L b) ∧
  (∀ a ∈ LU L b, ∃ i, lineOf i = a) ∧
  Function.Injective lineOf ∧
  (∀ i (j : Fin 6), (eU j).1 ∈ lineOf i ↔ ((spaceBlocks sp).getD i.val 0).testBit j.val = true)

private theorem color_of_checkColor {n sp b0Max skipMask k : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (_hsp : sp < 7)
    (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (lineOf : Fin (spaceBlocks sp).length → Finset (Fin n))
    (hm : MatchesSpace L b sp eU lineOf)
    (cliques : List Nat) (col : List Nat)
    (hcliq : ∀ i j : Fin (spaceBlocks sp).length, i ≠ j →
      ((lineOf i ∩ lineOf j) ∩ b).Nonempty →
      ∃ c ∈ cliques, c.testBit i.val = true ∧ c.testBit j.val = true)
    (hskip_disj_b : ∀ i : Fin (spaceBlocks sp).length, skipMask.testBit i.val = true → Disjoint (lineOf i) b)
    (hskip_pw : ∀ i j : Fin (spaceBlocks sp).length, i ≠ j →
      skipMask.testBit i.val = true → skipMask.testBit j.val = true →
      (((spaceBlocks sp).getD i.val 0) &&& ((spaceBlocks sp).getD j.val 0)) = 0)
    (hb0 : (bZero L b).card ≤ b0Max)
    (hchk : checkColor (spaceBlocks sp) cliques b.card b0Max skipMask k col = true) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let B := spaceBlocks sp
  let m := B.length
  let U := Finset.univ \ b
  have hU6 : U.card = 6 := hu6
  obtain ⟨hmemLU, hsurjLU, hinjLU, htrace⟩ := hm
  simp only [checkColor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hcol_len, hk_le⟩, hcol_lt⟩, hcol_prop⟩, hcol_cov⟩ := hchk
  have hlt_col : ∀ i : Fin m, skipMask.testBit i.val = false → col.getD i.val 0 < k := by
    intro i hi
    have h1 := allLt_spec hcol_lt i.isLt
    simp only [hi, Bool.false_or, decide_eq_true_eq] at h1
    exact h1
  have hpair_ok : ∀ i j : Fin m, i ≠ j → skipMask.testBit i.val = false → skipMask.testBit j.val = false →
      col.getD i.val 0 = col.getD j.val 0 →
      (B.getD i.val 0 &&& B.getD j.val 0) = 0 ∧
      ∀ c ∈ cliques, ¬ (c.testBit i.val = true ∧ c.testBit j.val = true) := by
    have hord : ∀ i j : Fin m, j.val < i.val → skipMask.testBit i.val = false → skipMask.testBit j.val = false →
        col.getD i.val 0 = col.getD j.val 0 →
        (B.getD i.val 0 &&& B.getD j.val 0) = 0 ∧
        ∀ c ∈ cliques, ¬ (c.testBit i.val = true ∧ c.testBit j.val = true) := by
      intro i j hji hi hj heq
      have h1 := allLt_spec hcol_prop i.isLt
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1
      have h2 := allLt_spec h1 hji
      simp only [hj, heq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq] at h2
      refine ⟨h2.1, fun c hc ⟨hci, hcj⟩ => ?_⟩
      have h3 := List.all_eq_true.mp h2.2 c hc
      simp [hci, hcj] at h3
    intro i j hne hi hj heq
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · obtain ⟨h1, h2⟩ := hord j i hlt hj hi heq.symm
      rw [Nat.and_comm] at h1
      exact ⟨h1, fun c hc ⟨hci, hcj⟩ => h2 c hc ⟨hcj, hci⟩⟩
    · exact hord i j hgt hi hj heq
  let I₀ : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i : Fin m => skipMask.testBit i.val = true)).image lineOf
  have hI₀_sub : I₀ ⊆ LU L b := fun a ha => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hmemLU i
  have hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hskip_disj_b i (Finset.mem_filter.mp hi).2
  have hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂ := by
    intro a₁ h₁ a₂ h₂ hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hsi := (Finset.mem_filter.mp hi).2
    have hsj := (Finset.mem_filter.mp hj).2
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    by_cases hzb : z ∈ b
    · exact Finset.disjoint_left.mp (hskip_disj_b i hsi) hz1 hzb
    · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzb⟩
      let u := eU.symm ⟨z, hzU⟩
      have hu_eq : (eU u).1 = z := congrArg Subtype.val (eU.apply_symm_apply ⟨z, hzU⟩)
      have hb1 : (B.getD i.val 0).testBit u.val = true := (htrace i u).mp (hu_eq ▸ hz1)
      have hb2 : (B.getD j.val 0).testBit u.val = true := (htrace j u).mp (hu_eq ▸ hz2)
      exact Finset.disjoint_left.mp (decode6_and_zero (hskip_pw i j hij hsi hsj))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩)
  have hmem_sdiff_iff : ∀ i : Fin m, lineOf i ∈ LU L b \ I₀ ↔ skipMask.testBit i.val = false := by
    intro i
    simp only [Finset.mem_sdiff, hmemLU i, true_and, I₀, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro h
      cases htb : skipMask.testBit i.val
      · rfl
      · exfalso; exact h i htb rfl
    · intro h j hj heq
      rw [hinjLU heq] at hj; rw [h] at hj; cases hj
  let idxOf : ↑(LU L b \ I₀) → Fin m := fun A => (hsurjLU A.1 (Finset.mem_sdiff.mp A.2).1).choose
  have hidxOf_spec : ∀ A : ↑(LU L b \ I₀), lineOf (idxOf A) = A.1 :=
    fun A => (hsurjLU A.1 (Finset.mem_sdiff.mp A.2).1).choose_spec
  have hidxOf_notSkip : ∀ A : ↑(LU L b \ I₀), skipMask.testBit (idxOf A).val = false := fun A =>
    (hmem_sdiff_iff (idxOf A)).mp ((hidxOf_spec A).symm ▸ A.2)
  let cU : ↑(LU L b \ I₀) → Fin k := fun A => ⟨col.getD (idxOf A).val 0, hlt_col (idxOf A) (hidxOf_notSkip A)⟩
  have hcU_prop : ∀ A₁ A₂ : ↑(LU L b \ I₀), A₁ ≠ A₂ → (A₁.1 ∩ A₂.1).Nonempty → cU A₁ ≠ cU A₂ := by
    intro A₁ A₂ hne ⟨z, hz⟩ heq
    have hij : idxOf A₁ ≠ idxOf A₂ := fun h => hne (Subtype.ext (by rw [← hidxOf_spec A₁, ← hidxOf_spec A₂, h]))
    have hcolEq : col.getD (idxOf A₁).val 0 = col.getD (idxOf A₂).val 0 := congrArg Fin.val heq
    obtain ⟨hand0, hnocliq⟩ := hpair_ok (idxOf A₁) (idxOf A₂) hij (hidxOf_notSkip A₁) (hidxOf_notSkip A₂) hcolEq
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    rw [← hidxOf_spec A₁] at hz1; rw [← hidxOf_spec A₂] at hz2
    by_cases hzb : z ∈ b
    · obtain ⟨c, hc, hci, hcj⟩ := hcliq (idxOf A₁) (idxOf A₂) hij ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz1, hz2⟩, hzb⟩⟩
      exact hnocliq c hc ⟨hci, hcj⟩
    · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzb⟩
      let u := eU.symm ⟨z, hzU⟩
      have hu_eq : (eU u).1 = z := congrArg Subtype.val (eU.apply_symm_apply ⟨z, hzU⟩)
      exact Finset.disjoint_left.mp (decode6_and_zero hand0)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htrace _ u).mp (hu_eq ▸ hz1)⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htrace _ u).mp (hu_eq ▸ hz2)⟩)
  by_cases hlt_b : k + 1 ≤ b.card
  · exact E19NearBlock.color_of_small_outside L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw ⟨cU, hcU_prop⟩ hlt_b
  · simp only [hlt_b, ↓reduceIte] at hcol_cov
    have hUcov_card : ∀ c : Fin k,
        ((((LU L b \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card =
        pop6 (ucovMask B col skipMask c.val) := by
      intro c
      rw [pop6_eq]
      refine Finset.card_bij (fun z hz => eU.symm ⟨z, by
        obtain ⟨_, _, hz2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp hz2).2⟩) ?_ ?_ ?_
      · intro z hz
        obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨hza1, hzU⟩ := Finset.mem_inter.mp hza
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
        have hcA : col.getD (idxOf A).val 0 = c.val := congrArg Fin.val (Finset.mem_filter.mp hA).2
        let u := eU.symm ⟨z, hzU⟩
        have hu_eq : (eU u).1 = z := congrArg Subtype.val (eU.apply_symm_apply ⟨z, hzU⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ucovMask_testBit B col skipMask c.val u.val).mpr ?_⟩
        exact ⟨(idxOf A).val, (idxOf A).isLt, hidxOf_notSkip A, hcA, (htrace (idxOf A) u).mp (hu_eq ▸ (hidxOf_spec A).symm ▸ hza1)⟩
      · intro z₁ h₁ z₂ h₂ heq
        have hsub := eU.symm.injective heq
        exact congrArg Subtype.val hsub
      · intro u hu
        have htb := (Finset.mem_filter.mp hu).2
        obtain ⟨i, hi, hns, hci, hbi⟩ := (ucovMask_testBit B col skipMask c.val u.val).mp htb
        let fi : Fin m := ⟨i, hi⟩
        have hfi_mem : lineOf fi ∈ LU L b \ I₀ := (hmem_sdiff_iff fi).mpr hns
        let A : ↑(LU L b \ I₀) := ⟨lineOf fi, hfi_mem⟩
        have hidx_eq : idxOf A = fi := hinjLU (hidxOf_spec A)
        have hcA : cU A = c := Fin.ext (by dsimp only [cU]; rw [hidx_eq]; exact hci)
        refine ⟨(eU u).1, ?_, by simp⟩
        refine Finset.mem_biUnion.mpr ⟨lineOf fi, ?_, Finset.mem_inter.mpr ⟨(htrace fi u).mpr hbi, (eU u).2⟩⟩
        exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcA⟩, rfl⟩
    by_cases hk_eq : k = b.card
    · rw [if_pos hk_eq, decide_eq_true_eq] at hcol_cov
      rw [countLeGo_eq] at hcol_cov
      refine E19SmallOutside.color_of_small_outside_eq L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw
        cU hcU_prop hk_eq (by omega) ?_
      change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin k =>
        ((((LU L b \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card
      refine le_trans hb0 (le_trans hcol_cov (le_of_eq ?_))
      refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h) (fun c hc => ⟨c, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [hUcov_card c, hU6]; dsimp only [B]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [hUcov_card c, hU6] at hc; dsimp only [B] at hc; omega
    · have hkb1 : k = b.card + 1 := by omega
      simp only [hk_eq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcol_cov
      rw [countLeGo_eq, countLeGo_eq] at hcol_cov
      refine E19SmallOutside.color_of_small_outside_plus1 L b hb hsize hlin hcov I₀ hI₀_sub hI₀_disj_b hI₀_pw
        cU hcU_prop hkb1 (by omega) ?_ ?_
      · change 2 * (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin k =>
          ((((LU L b \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ U.card - 1)).card
        refine le_trans (Nat.mul_le_mul_left 2 hb0) (le_trans hcol_cov.1 (le_of_eq ?_))
        refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h) (fun c hc => ⟨c, ?_, rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [hUcov_card c, hU6]; dsimp only [B]; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [hUcov_card c, hU6] at hc; dsimp only [B] at hc; omega
      · change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin k =>
          ((((LU L b \ I₀).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ U.card - 2)).card
        refine le_trans hb0 (le_trans hcol_cov.2 (le_of_eq ?_))
        refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h) (fun c hc => ⟨c, ?_, rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [hUcov_card c, hU6]; dsimp only [B]; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [hUcov_card c, hU6] at hc; dsimp only [B] at hc; omega

private theorem color_of_checkWit {n sp rLen : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hsp : sp < 7)
    (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (lineOf : Fin (spaceBlocks sp).length → Finset (Fin n))
    (hm : MatchesSpace L b sp eU lineOf)
    (cliques : List Nat) (used : Nat)
    (hcliq : ∀ i j : Fin (spaceBlocks sp).length, i ≠ j →
      ((lineOf i ∩ lineOf j) ∩ b).Nonempty →
      ∃ c ∈ cliques, c.testBit i.val = true ∧ c.testBit j.val = true)
    (H : Finset (Fin (spaceBlocks sp).length))
    (hH_spec : ∀ i : Fin (spaceBlocks sp).length, used.testBit i.val = false → (i ∈ H ↔ ¬ Disjoint (lineOf i) b))
    (hpart : (bZero L b).card + rLen + H.card = b.card)
    (w : Wit) :
    ∀ maxS b0Max, H.card ≤ maxS → (bZero L b).card ≤ b0Max →
      checkWit (spaceBlocks sp) cliques used b.card rLen maxS b0Max w = true →
      ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let B := spaceBlocks sp
  let m := B.length
  induction w with
  | direct k col =>
    intro maxS b0Max _ hb0 hchk
    exact color_of_checkColor L b hb hsize hlin hcov hu6 hsp eU lineOf hm cliques col hcliq
      (fun i hi => by simp at hi) (fun i j _ hi _ => by simp at hi) hb0 hchk
  | hitDisj alts =>
    intro maxS b0Max hH_le hb0 hchk
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hlen, hdisj⟩, hall⟩ := hchk
    have hex_good : ∃ a ∈ alts, ∀ i ∈ H, a.1.testBit i.val = false := by
      by_contra hnone
      push Not at hnone
      have hbad : ∀ t : Fin alts.length, ∃ i ∈ H, (alts[t.val].1).testBit i.val = true := fun t => by
        obtain ⟨i, hiH, hne⟩ := hnone alts[t.val] (List.getElem_mem t.isLt)
        exact ⟨i, hiH, Bool.eq_true_of_not_eq_false hne⟩
      let f : Fin alts.length → { i : Fin m // i ∈ H } := fun t => ⟨(hbad t).choose, (hbad t).choose_spec.1⟩
      have hf_inj : Function.Injective f := by
        intro t₁ t₂ heq
        by_contra hne
        have hi_eq : (hbad t₁).choose = (hbad t₂).choose := congrArg Subtype.val heq
        have h1 : (alts[t₁.val].1).testBit (hbad t₁).choose.val = true := (hbad t₁).choose_spec.2
        have h2 : (alts[t₂.val].1).testBit (hbad t₁).choose.val = true := hi_eq ▸ (hbad t₂).choose_spec.2
        have hand0 := pairwiseDisjMasks_spec hdisj (a := t₁.val) (b := t₂.val)
          (by simp) (by simp) (Fin.val_ne_of_ne hne)
        simp only [List.getElem_map] at hand0
        have h3 : (alts[t₁.val].1 &&& alts[t₂.val].1).testBit (hbad t₁).choose.val = true := by
          rw [Nat.testBit_and, h1, h2]; rfl
        rw [hand0, Nat.zero_testBit] at h3; cases h3
      have hle_card : alts.length ≤ H.card := by
        have := Fintype.card_le_of_injective f hf_inj
        simpa [Fintype.card_coe] using this
      omega
    obtain ⟨⟨mI0, k, col⟩, haMem, haAvoid⟩ := hex_good
    have haOk := List.all_eq_true.mp hall (mI0, k, col) haMem
    simp only [Bool.and_eq_true] at haOk
    obtain ⟨hmatch, hcc⟩ := haOk
    simp only [isValidMatching, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
    obtain ⟨⟨handU, _⟩, hpwM⟩ := hmatch
    have hnotUsed : ∀ i : Fin m, mI0.testBit i.val = true → used.testBit i.val = false := by
      intro i hi
      cases hu : used.testBit i.val
      · rfl
      · exfalso
        have h3 : (mI0 &&& used).testBit i.val = true := by rw [Nat.testBit_and, hi, hu]; rfl
        rw [handU, Nat.zero_testBit] at h3; cases h3
    refine color_of_checkColor L b hb hsize hlin hcov hu6 hsp eU lineOf hm cliques col hcliq ?_ ?_ hb0 hcc
    · intro i hi
      by_contra hnd
      have hiH : i ∈ H := (hH_spec i (hnotUsed i hi)).mpr hnd
      have hfalse := haAvoid i hiH
      rw [hi] at hfalse; cases hfalse
    · intro i j hne hi hj
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := allLt_spec hpwM j.isLt
        simp only [hj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := allLt_spec h1 hlt
        simp only [hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
        rw [Nat.and_comm]; exact h2
      · have h1 := allLt_spec hpwM i.isLt
        simp only [hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := allLt_spec h1 hgt
        simp only [hj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
        exact h2
  | split sEq wEq wGt ihEq ihGt =>
    intro maxS b0Max hH_le hb0 hchk
    simp only [checkWit, Bool.and_eq_true] at hchk
    by_cases hs : H.card ≤ sEq
    · exact ihEq (Nat.min maxS sEq) b0Max (Nat.le_min.mpr ⟨hH_le, hs⟩) hb0 hchk.1
    · exact ihGt maxS (b.card - rLen - (sEq + 1)) hH_le (by omega) hchk.2

end Soundness

section Walk

open scoped Classical

private def maskOf {n m : Nat} (lineOf : Fin m → Finset (Fin n)) (x : Fin n) : Nat :=
  (Finset.univ.filter (fun i : Fin m => x ∈ lineOf i)).fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private theorem maskOf_testBit {n m : Nat} (lineOf : Fin m → Finset (Fin n)) (x : Fin n) (k : Nat) :
    (maskOf lineOf x).testBit k = true ↔ ∃ i : Fin m, x ∈ lineOf i ∧ i.val = k := by
  unfold maskOf
  have hfold : ∀ (S : Finset (Fin m)),
      (S.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin m => 2 ^ i.val)).testBit k = true ↔ ∃ i ∈ S, i.val = k := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
      simp only [Finset.mem_insert]
      constructor
      · rintro (h | ⟨i, his, hi⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨i, Or.inr his, hi⟩
      · rintro ⟨i, rfl | his, hi⟩
        · exact Or.inl hi
        · exact Or.inr ⟨i, his, hi⟩
  rw [hfold]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem maskOf_pair {n m : Nat} (lineOf : Fin m → Finset (Fin n)) (x : Fin n)
    {i j : Fin m} (h : Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) = {i, j}) :
    maskOf lineOf x = 2 ^ i.val ||| 2 ^ j.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, maskOf_testBit, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ ({i, j} : Finset (Fin m)) := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · have hi : i ∈ Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) := h.symm ▸ by simp
      exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    · have hj : j ∈ Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) := h.symm ▸ by simp
      exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩

private theorem maskOf_triple {n m : Nat} (lineOf : Fin m → Finset (Fin n)) (x : Fin n)
    {a b c : Fin m} (h : Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) = {a, b, c}) :
    maskOf lineOf x = 2 ^ a.val ||| (2 ^ b.val ||| 2 ^ c.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, maskOf_testBit, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ ({a, b, c} : Finset (Fin m)) := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · have ha : a ∈ Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) := h.symm ▸ by simp
      exact ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩
    · have hb : b ∈ Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) := h.symm ▸ by simp
      exact ⟨b, (Finset.mem_filter.mp hb).2, rfl⟩
    · have hc : c ∈ Finset.univ.filter (fun t : Fin m => x ∈ lineOf t) := h.symm ▸ by simp
      exact ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩

private theorem pop15_maskOf {n m : Nat} (hm15 : m ≤ 15) (lineOf : Fin m → Finset (Fin n)) (x : Fin n) :
    pop15 (maskOf lineOf x) = (Finset.univ.filter (fun i : Fin m => x ∈ lineOf i)).card := by
  rw [pop15_eq]
  refine Finset.card_bij (fun k hk => ⟨k, by
    obtain ⟨i, _, hi⟩ := (maskOf_testBit lineOf x k).mp (Finset.mem_filter.mp hk).2
    omega⟩) ?_ ?_ ?_
  · intro k hk
    obtain ⟨i, hi, heq⟩ := (maskOf_testBit lineOf x k).mp (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : (⟨k, by omega⟩ : Fin m) = i := Fin.ext heq.symm
    rw [this]; exact hi
  · intro k₁ _ k₂ _ heq; exact congrArg Fin.val heq
  · intro i hi
    refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le i.isLt hm15),
      (maskOf_testBit lineOf x i.val).mpr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩⟩, Fin.ext rfl⟩

private theorem perm_step {n sp p : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hsp : sp < 7) (hp : isPerm6 p = true) (hpres : preservesB (spaceBlocks sp) p = true)
    (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (lineOf : Fin (spaceBlocks sp).length → Finset (Fin n))
    (hm : MatchesSpace L b sp eU lineOf) :
    ∃ (eU' : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
      (lineOf' : Fin (spaceBlocks sp).length → Finset (Fin n)),
      MatchesSpace L b sp eU' lineOf' ∧
      (∀ x : Fin n, maskOf lineOf' x = mapClique (spaceBlocks sp) p (maskOf lineOf x)) ∧
      (∀ x : Fin n, (Finset.univ.filter (fun i => x ∈ lineOf' i)).card =
        (Finset.univ.filter (fun i => x ∈ lineOf i)).card) := by
  let B := spaceBlocks sp
  let m := B.length
  obtain ⟨himg, hinj⟩ := mapLineIdx_spec hsp hp hpres
  let fIdx : Fin m → Fin m := fun i => ⟨mapLineIdx B p i.val, (himg i.val i.isLt).1⟩
  have hfIdx_inj : Function.Injective fIdx := fun i j heq =>
    Fin.ext (hinj i.val i.isLt j.val j.isLt (congrArg Fin.val heq))
  let eIdx : Equiv.Perm (Fin m) := Equiv.ofBijective fIdx ⟨hfIdx_inj, Finite.injective_iff_surjective.mp hfIdx_inj⟩
  let σ : Equiv.Perm (Fin 6) := toEquiv6 p hp
  let eU' : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b } := σ.symm.trans eU
  let lineOf' : Fin m → Finset (Fin n) := fun j => lineOf (eIdx.symm j)
  obtain ⟨hmemLU, hsurjLU, hinjLU, htrace⟩ := hm
  have hm' : MatchesSpace L b sp eU' lineOf' := by
    refine ⟨fun j => hmemLU _, fun a ha => ?_, fun j₁ j₂ h => eIdx.symm.injective (hinjLU h), ?_⟩
    · obtain ⟨i, rfl⟩ := hsurjLU a ha
      exact ⟨eIdx i, by simp [lineOf']⟩
    · intro j u
      let i := eIdx.symm j
      have hjeq : eIdx i = j := eIdx.apply_symm_apply j
      have hmask : B.getD j.val 0 = mapMask6 p (B.getD i.val 0) := by
        have h1 := (himg i.val i.isLt).2
        have hjv : j.val = mapLineIdx B p i.val := (congrArg Fin.val hjeq).symm
        rw [hjv]; exact h1
      have hdec : u ∈ decode6 (B.getD j.val 0) ↔ σ.symm u ∈ decode6 (B.getD i.val 0) := by
        rw [hmask, decode6_mapMask6 p hp]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, hwEq⟩
          have : σ.symm u = w := by rw [← hwEq]; exact σ.symm_apply_apply w
          rw [this]; exact hw
        · intro hsu; exact ⟨σ.symm u, hsu, σ.apply_symm_apply u⟩
      have h1 : (eU' u).1 ∈ lineOf' j ↔ (eU (σ.symm u)).1 ∈ lineOf i := Iff.rfl
      rw [h1, htrace i (σ.symm u)]
      simpa only [decode6, Finset.mem_filter, Finset.mem_univ, true_and] using hdec.symm
  refine ⟨eU', lineOf', hm', ?_, ?_⟩
  · intro x
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Bool.eq_iff_iff, maskOf_testBit, mapClique_testBit sp p]
    constructor
    · rintro ⟨j, hjx, rfl⟩
      let i := eIdx.symm j
      refine ⟨i.val, i.isLt, (maskOf_testBit lineOf x i.val).mpr ⟨i, hjx, rfl⟩, ?_⟩
      exact congrArg Fin.val (eIdx.apply_symm_apply j)
    · rintro ⟨i, hiLen, him, rfl⟩
      obtain ⟨i', hi'x, hi'eq⟩ := (maskOf_testBit lineOf x i).mp him
      have hfi : i' = ⟨i, hiLen⟩ := Fin.ext hi'eq
      refine ⟨eIdx ⟨i, hiLen⟩, ?_, rfl⟩
      simpa [lineOf', ← hfi] using hi'x
  · intro x
    refine Finset.card_bij (fun j _ => eIdx.symm j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact eIdx.symm.injective h
    · intro i hi
      refine ⟨eIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIdx.symm_apply_apply i⟩
      simpa [lineOf'] using (Finset.mem_filter.mp hi).2

set_option maxHeartbeats 800000 in
private theorem reaches_and_colors {n sp : Nat}
    (tree : BTree Row) (hall : tree.all (checkRow tree) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb56 : b.card = 5 ∨ b.card = 6)
    (hsp : sp < 7)
    (bMulti : Finset (Fin n))
    (hbMulti_sub : bMulti ⊆ b)
    (hbMulti_spec : ∀ x ∈ b, x ∈ bMulti ↔ 2 ≤ ((LU L b).filter (fun a => x ∈ a)).card)
    (rem : List (Fin n)) :
    ∀ (done : List (Fin n)) (idx : Nat) (row : Row)
      (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
      (lineOf : Fin (spaceBlocks sp).length → Finset (Fin n)),
      MatchesSpace L b sp eU lineOf →
      tree.get? idx = some row →
      row.sp = sp →
      (done ++ rem).Nodup →
      (∀ x, x ∈ done ++ rem ↔ x ∈ bMulti) →
      (∀ x ∈ done, ∀ y ∈ rem,
        ((LU L b).filter (fun a => y ∈ a)).card ≤ ((LU L b).filter (fun a => x ∈ a)).card) →
      rem.Pairwise (fun x y =>
        ((LU L b).filter (fun a => y ∈ a)).card ≤ ((LU L b).filter (fun a => x ∈ a)).card) →
      row.cliques.length = done.length →
      (∀ c, c ∈ row.cliques ↔ ∃ x ∈ done, maskOf lineOf x = c) →
      ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let B := spaceBlocks sp
  let m := B.length
  obtain ⟨_, _, hm15⟩ := spaceBlocks_props sp hsp
  have hcard_eq_LU : ∀ (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
      (lineOf : Fin m → Finset (Fin n)), MatchesSpace L b sp eU lineOf →
      ∀ x : Fin n, (Finset.univ.filter (fun i : Fin m => x ∈ lineOf i)).card =
        ((LU L b).filter (fun a => x ∈ a)).card := by
    intro eU lineOf ⟨hmemLU, hsurjLU, hinjLU, _⟩ x
    refine Finset.card_bij (fun i _ => lineOf i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨hmemLU i, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact hinjLU h
    · intro a ha
      obtain ⟨haLU, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, rfl⟩ := hsurjLU a haLU
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩, rfl⟩
  have hdeg_le3 : ∀ x ∈ b, ((LU L b).filter (fun a => x ∈ a)).card ≤ 3 := by
    intro x hxb
    let Sx := (LU L b).filter (fun a => x ∈ a)
    have hdisj : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ (Finset.univ \ b)) := by
      intro a₁ h₁ a₂ h₂ hne
      refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
      obtain ⟨ha1LU, hxa1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      obtain ⟨ha2LU, hxa2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha1LU).1).2
      have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha2LU).1).2
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy1).2).2 (h ▸ hxb)
      have hsub : ({x, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxa1, hxa2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩
      have h2 := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
      have := hlin a₁ ha1L a₂ ha2L hne; omega
    have hsubU : Sx.biUnion (fun a => a ∩ (Finset.univ \ b)) ⊆ Finset.univ \ b :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
    have hcard_le : (Sx.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 6 :=
      (Finset.card_le_card hsubU).trans (le_of_eq hu6)
    rw [Finset.card_biUnion hdisj] at hcard_le
    have h2s : 2 * Sx.card ≤ ∑ a ∈ Sx, (a ∩ (Finset.univ \ b)).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    dsimp only [Sx] at hcard_le h2s; omega
  induction rem with
  | nil =>
    intro done idx row eU lineOf hm hget hrowSp hnod hcovM _ _ hlen hcliqEq
    have hchk := BTree.all_get? hall hget
    simp only [checkRow, hrowSp, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hw12⟩, hw11⟩ := hchk
    have hdone_card : done.length = bMulti.card := by
      have h1 : done.toFinset = bMulti := by ext x; simpa using hcovM x
      rw [← h1, List.toFinset_card_of_nodup (by simpa using hnod)]
    let used := row.cliques.foldl (· ||| ·) 0
    have hcliq : ∀ i j : Fin m, i ≠ j → ((lineOf i ∩ lineOf j) ∩ b).Nonempty →
        ∃ c ∈ row.cliques, c.testBit i.val = true ∧ c.testBit j.val = true := by
      intro i j hij ⟨x, hx⟩
      obtain ⟨hx12, hxb⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx12
      have hge2 : 2 ≤ ((LU L b).filter (fun a => x ∈ a)).card := by
        have hsub : ({lineOf i, lineOf j} : Finset (Finset (Fin n))) ⊆ (LU L b).filter (fun a => x ∈ a) := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hm.1 i, hxi⟩
          · exact Finset.mem_filter.mpr ⟨hm.1 j, hxj⟩
        have hneL : lineOf i ≠ lineOf j := fun h => hij (hm.2.2.1 h)
        exact (Finset.card_pair hneL).symm ▸ Finset.card_le_card hsub
      have hxM : x ∈ bMulti := (hbMulti_spec x hxb).mpr hge2
      have hxD : x ∈ done := by simpa using (hcovM x).mpr hxM
      refine ⟨maskOf lineOf x, (hcliqEq _).mpr ⟨x, hxD, rfl⟩,
        (maskOf_testBit lineOf x i.val).mpr ⟨i, hxi, rfl⟩,
        (maskOf_testBit lineOf x j.val).mpr ⟨j, hxj, rfl⟩⟩
    let bOne : Finset (Fin n) := b.filter (fun x => ((LU L b).filter (fun a => x ∈ a)).card = 1)
    let H : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => used.testBit i.val = false ∧ ¬ Disjoint (lineOf i) b)
    have hused_iff : ∀ i : Fin m, used.testBit i.val = true ↔ ∃ x ∈ bMulti, x ∈ lineOf i := by
      intro i
      rw [foldl_or_testBit]
      constructor
      · rintro ⟨c, hc, hci⟩
        obtain ⟨x, hxD, rfl⟩ := (hcliqEq c).mp hc
        obtain ⟨i', hi'x, hi'eq⟩ := (maskOf_testBit lineOf x i.val).mp hci
        have : i' = i := Fin.ext hi'eq
        exact ⟨x, (hcovM x).mp (by simpa using hxD), this ▸ hi'x⟩
      · rintro ⟨x, hxM, hxi⟩
        have hxD : x ∈ done := by simpa using (hcovM x).mpr hxM
        exact ⟨maskOf lineOf x, (hcliqEq _).mpr ⟨x, hxD, rfl⟩, (maskOf_testBit lineOf x i.val).mpr ⟨i, hxi, rfl⟩⟩
    have hH_card : H.card = bOne.card := by
      have hex_uniq : ∀ i ∈ H, ∃ x ∈ bOne, x ∈ lineOf i := by
        intro i hi
        obtain ⟨hnu, hnd⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨x, hx⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hnd
        obtain ⟨hxi, hxb⟩ := Finset.mem_inter.mp hx
        have hxNotM : x ∉ bMulti := fun hxM => by
          have ht := (hused_iff i).mpr ⟨x, hxM, hxi⟩; rw [hnu] at ht; cases ht
        have hlt2 : ¬ 2 ≤ ((LU L b).filter (fun a => x ∈ a)).card := fun h => hxNotM ((hbMulti_spec x hxb).mpr h)
        have hpos : 1 ≤ ((LU L b).filter (fun a => x ∈ a)).card :=
          Finset.card_pos.mpr ⟨lineOf i, Finset.mem_filter.mpr ⟨hm.1 i, hxi⟩⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨hxb, by omega⟩, hxi⟩
      refine Finset.card_bij (fun i hi => (hex_uniq i hi).choose) ?_ ?_ ?_
      · intro i hi; exact (hex_uniq i hi).choose_spec.1
      · intro i₁ h₁ i₂ h₂ heq
        let x := (hex_uniq i₁ h₁).choose
        have hx1 : x ∈ bOne := (hex_uniq i₁ h₁).choose_spec.1
        have hxi1 : x ∈ lineOf i₁ := (hex_uniq i₁ h₁).choose_spec.2
        have hxi2 : x ∈ lineOf i₂ := by change (hex_uniq i₁ h₁).choose ∈ lineOf i₂; rw [heq]; exact (hex_uniq i₂ h₂).choose_spec.2
        have hcard1 : ((LU L b).filter (fun a => x ∈ a)).card = 1 := (Finset.mem_filter.mp hx1).2
        have heqL := Finset.card_le_one.mp (le_of_eq hcard1) (lineOf i₁)
          (Finset.mem_filter.mpr ⟨hm.1 i₁, hxi1⟩) (lineOf i₂) (Finset.mem_filter.mpr ⟨hm.1 i₂, hxi2⟩)
        exact hm.2.2.1 heqL
      · intro x hx
        obtain ⟨hxb, hcard1⟩ := Finset.mem_filter.mp hx
        obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hcard1
        have haMem : a ∈ (LU L b).filter (fun a => x ∈ a) := haEq ▸ Finset.mem_singleton_self a
        obtain ⟨haLU, hxa⟩ := Finset.mem_filter.mp haMem
        obtain ⟨i, rfl⟩ := hm.2.1 a haLU
        have hiH : i ∈ H := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            Finset.not_disjoint_iff_nonempty_inter.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
          cases hu : used.testBit i.val
          · rfl
          · exfalso
            obtain ⟨y, hyM, hyi⟩ := (hused_iff i).mp hu
            have hyb : y ∈ b := hbMulti_sub hyM
            have hiL : lineOf i ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).2
            have hib : lineOf i ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).1
            have hxy : x = y := Finset.card_le_one.mp (hlin _ hiL b hb hib) x
              (Finset.mem_inter.mpr ⟨hxa, hxb⟩) y (Finset.mem_inter.mpr ⟨hyi, hyb⟩)
            have hge2 := (hbMulti_spec y hyb).mp hyM
            rw [← hxy, hcard1] at hge2; omega
        refine ⟨i, hiH, ?_⟩
        have hyb : (hex_uniq i hiH).choose ∈ b := (Finset.mem_filter.mp (hex_uniq i hiH).choose_spec.1).1
        have hyi : (hex_uniq i hiH).choose ∈ lineOf i := (hex_uniq i hiH).choose_spec.2
        have hiL : lineOf i ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).2
        have hib : lineOf i ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).1
        exact Finset.card_le_one.mp (hlin _ hiL b hb hib) (hex_uniq i hiH).choose
          (Finset.mem_inter.mpr ⟨hyi, hyb⟩) x (Finset.mem_inter.mpr ⟨hxa, hxb⟩)
    have hpart_b : (bZero L b).card + row.cliques.length + H.card = b.card := by
      rw [hlen, hdone_card, hH_card]
      have hunion : bZero L b ∪ bMulti ∪ bOne = b := by
        ext x; simp only [Finset.mem_union, bZero, bOne, Finset.mem_filter]
        constructor
        · rintro ((⟨hxb, _⟩ | hxM) | ⟨hxb, _⟩)
          · exact hxb
          · exact hbMulti_sub hxM
          · exact hxb
        · intro hxb
          by_cases h0 : ((LU L b).filter (fun a => x ∈ a)).card = 0
          · left; left; refine ⟨hxb, fun a ha hxa => ?_⟩
            have hpos : 0 < ((LU L b).filter (fun a => x ∈ a)).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hxa⟩⟩
            omega
          · by_cases h1 : ((LU L b).filter (fun a => x ∈ a)).card = 1
            · exact Or.inr ⟨hxb, h1⟩
            · left; right; exact (hbMulti_spec x hxb).mpr (by omega)
      have hd0M : Disjoint (bZero L b) bMulti := Finset.disjoint_left.mpr fun x h0 hM => by
        have hge2 := (hbMulti_spec x (hbMulti_sub hM)).mp hM
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((LU L b).filter (fun a => x ∈ a)).card)
        exact (Finset.mem_filter.mp h0).2 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      have hd0M1 : Disjoint (bZero L b ∪ bMulti) bOne := Finset.disjoint_left.mpr fun x h0M h1 => by
        have hc1 := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h0M with h0 | hM
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((LU L b).filter (fun a => x ∈ a)).card)
          exact (Finset.mem_filter.mp h0).2 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        · have hge2 := (hbMulti_spec x (hbMulti_sub hM)).mp hM; omega
      have hcb : b.card = (bZero L b ∪ bMulti ∪ bOne).card := congrArg Finset.card hunion.symm
      rw [hcb, Finset.card_union_of_disjoint hd0M1, Finset.card_union_of_disjoint hd0M]
    have hH_spec : ∀ i : Fin m, used.testBit i.val = false → (i ∈ H ↔ ¬ Disjoint (lineOf i) b) := fun i hi => by
      simp [H, hi]
    rcases hb56 with hb5 | hb6
    · have hr5 : row.cliques.length ≤ 5 := by omega
      simp only [hr5, ↓reduceIte] at hw11
      rw [← hb5] at hw11
      exact color_of_checkWit L b hb hsize hlin hcov hu6 hsp eU lineOf hm row.cliques used hcliq
        H hH_spec hpart_b row.wit11 (b.card - row.cliques.length) (b.card - row.cliques.length)
        (by omega) (by omega) hw11
    · rw [← hb6] at hw12
      exact color_of_checkWit L b hb hsize hlin hcov hu6 hsp eU lineOf hm row.cliques used hcliq
        H hH_spec hpart_b row.wit12 (b.card - row.cliques.length) (b.card - row.cliques.length)
        (by omega) (by omega) hw12
  | cons x rest ih =>
    intro done idx row eU lineOf hm hget hrowSp hnod hcovM hsorted hpwRem hlen hcliqEq
    have hchk := BTree.all_get? hall hget
    simp only [checkRow, hrowSp, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨_, _⟩, hexts_ok⟩, _⟩, _⟩ := hchk
    have hlt6 : row.cliques.length < 6 := by
      have hlen_all : (done ++ x :: rest).length = bMulti.card := by
        have h1 : (done ++ x :: rest).toFinset = bMulti := by ext z; simp only [List.mem_toFinset]; exact hcovM z
        rw [← h1, List.toFinset_card_of_nodup hnod]
      have hbM_le : bMulti.card ≤ 6 := (Finset.card_le_card hbMulti_sub).trans (by omega)
      simp only [List.length_append, List.length_cons] at hlen_all
      omega
    simp only [hlt6, ↓reduceIte, Bool.and_eq_true] at hexts_ok
    obtain ⟨hexts_valid, hexts_cov⟩ := hexts_ok
    have hxM : x ∈ bMulti := (hcovM x).mp (by simp)
    have hxb : x ∈ b := hbMulti_sub hxM
    have hxNotDone : x ∉ done := by
      rw [List.nodup_append] at hnod
      exact fun h => hnod.2.2 x h x (List.mem_cons_self ..) rfl
    let Sx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => x ∈ lineOf i)
    have hSx_card_ge2 : 2 ≤ Sx.card := by
      rw [hcard_eq_LU eU lineOf hm x]; exact (hbMulti_spec x hxb).mp hxM
    have hSx_card_le3 : Sx.card ≤ 3 := by
      rw [hcard_eq_LU eU lineOf hm x]; exact hdeg_le3 x hxb
    let used := row.cliques.foldl (· ||| ·) 0
    have hSx_unused : ∀ i ∈ Sx, used.testBit i.val = false := by
      intro i hi
      cases hu : used.testBit i.val
      · rfl
      · exfalso
        obtain ⟨c, hc, hci⟩ := (foldl_or_testBit row.cliques i.val).mp hu
        obtain ⟨y, hyD, rfl⟩ := (hcliqEq c).mp hc
        obtain ⟨i', hi'y, hi'eq⟩ := (maskOf_testBit lineOf y i.val).mp hci
        have hyi : y ∈ lineOf i := (Fin.ext hi'eq) ▸ hi'y
        have hxi : x ∈ lineOf i := (Finset.mem_filter.mp hi).2
        have hyb : y ∈ b := hbMulti_sub ((hcovM y).mp (by simp [hyD]))
        have hiL : lineOf i ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).2
        have hib : lineOf i ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).1
        have hxy : x = y := Finset.card_le_one.mp (hlin _ hiL b hb hib) x
          (Finset.mem_inter.mpr ⟨hxi, hxb⟩) y (Finset.mem_inter.mpr ⟨hyi, hyb⟩)
        exact hxNotDone (hxy ▸ hyD)
    have hSx_disjU : ∀ i ∈ Sx, ∀ j ∈ Sx, i ≠ j → (B.getD i.val 0 &&& B.getD j.val 0) = 0 := by
      intro i hi j hj hij
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit, Nat.testBit_and]
      by_cases hk : k < 6
      · cases h1 : (B.getD i.val 0).testBit k
        · rfl
        · cases h2 : (B.getD j.val 0).testBit k
          · rfl
          · exfalso
            let u : Fin 6 := ⟨k, hk⟩
            have hyi : (eU u).1 ∈ lineOf i := (hm.2.2.2 i u).mpr h1
            have hyj : (eU u).1 ∈ lineOf j := (hm.2.2.2 j u).mpr h2
            have hxi : x ∈ lineOf i := (Finset.mem_filter.mp hi).2
            have hxj : x ∈ lineOf j := (Finset.mem_filter.mp hj).2
            have hxy : x ≠ (eU u).1 := fun h => (Finset.mem_sdiff.mp (eU u).2).2 (h ▸ hxb)
            have hsub : ({x, (eU u).1} : Finset (Fin n)) ⊆ lineOf i ∩ lineOf j := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hxi, hxj⟩
              · exact Finset.mem_inter.mpr ⟨hyi, hyj⟩
            have hiL : lineOf i ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 i)).1).2
            have hjL : lineOf j ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hm.1 j)).1).2
            have h2le := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
            have := hlin _ hiL _ hjL (fun h => hij (hm.2.2.1 h)); omega
      · obtain ⟨_, hlt64, _⟩ := spaceBlocks_props sp hsp
        have hi64 : B.getD i.val 0 < 64 := decide_eq_true_eq.mp (List.all_eq_true.mp hlt64 _
          (by rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt))
        have h1 : (B.getD i.val 0).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 6) hi64 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [h1]; rfl
    let cand := maskOf lineOf x
    have hex_ext : ∃ e ∈ row.exts, e.1 = cand := by
      have hSx_unused' : ∀ i ∈ Sx, (row.cliques.foldl (· ||| ·) 0).testBit i.val = false := hSx_unused
      by_cases hc2 : Sx.card = 2
      · obtain ⟨a, b', hab, hEq⟩ := Finset.card_eq_two.mp hc2
        have hord : ∃ i j : Fin m, i.val < j.val ∧ Sx = {i, j} := by
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
          · exact ⟨a, b', hlt, hEq⟩
          · exact ⟨b', a, hgt, by rw [hEq, Finset.pair_comm]⟩
        obtain ⟨i, j, hij, hSx_eq⟩ := hord
        have hiSx : i ∈ Sx := hSx_eq.symm ▸ by simp
        have hjSx : j ∈ Sx := hSx_eq.symm ▸ by simp
        have hcand_eq : cand = 2 ^ i.val ||| 2 ^ j.val := maskOf_pair lineOf x hSx_eq
        have h1 := allLt_spec hexts_cov j.isLt
        simp only [hSx_unused' j hjSx, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := allLt_spec h1 hij
        have hd0 := hSx_disjU i hiSx j hjSx (Fin.ne_of_lt hij)
        dsimp only [B] at hd0
        simp only [hSx_unused' i hiSx, hd0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at h2
        obtain ⟨e, heMem, heEq⟩ := List.any_eq_true.mp h2.1
        exact ⟨e, heMem, (beq_iff_eq.mp heEq).trans hcand_eq.symm⟩
      · have hc3 : Sx.card = 3 := by omega
        obtain ⟨a, b', c', hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp hc3
        have hord : ∃ h i j : Fin m, h.val < i.val ∧ i.val < j.val ∧ Sx = {h, i, j} := by
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h1 <;>
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h2 | h2 <;>
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with h3 | h3
          · exact ⟨a, b', c', h1, h3, hEq⟩
          · exact ⟨a, c', b', h2, h3, by rw [hEq]; ext z; simp; tauto⟩
          · omega
          · exact ⟨c', a, b', h2, h1, by rw [hEq]; ext z; simp; tauto⟩
          · exact ⟨b', a, c', h1, h2, by rw [hEq]; ext z; simp; tauto⟩
          · omega
          · exact ⟨b', c', a, h3, h2, by rw [hEq]; ext z; simp; tauto⟩
          · exact ⟨c', b', a, h3, h1, by rw [hEq]; ext z; simp; tauto⟩
        obtain ⟨h, i, j, hhi, hij, hSx_eq⟩ := hord
        have hhSx : h ∈ Sx := hSx_eq.symm ▸ by simp
        have hiSx : i ∈ Sx := hSx_eq.symm ▸ by simp
        have hjSx : j ∈ Sx := hSx_eq.symm ▸ by simp
        have hcand_eq : cand = 2 ^ h.val ||| (2 ^ i.val ||| 2 ^ j.val) := maskOf_triple lineOf x hSx_eq
        have hhas2_false : row.cliques.any (fun c => pop15 c == 2) = false := by
          cases h2 : row.cliques.any (fun c => pop15 c == 2)
          · rfl
          · exfalso
            obtain ⟨c, hc, hc2⟩ := List.any_eq_true.mp h2
            obtain ⟨y, hyD, rfl⟩ := (hcliqEq c).mp hc
            have hpop := beq_iff_eq.mp hc2
            rw [pop15_maskOf hm15, hcard_eq_LU eU lineOf hm y] at hpop
            have hge3 := hsorted y hyD x (List.mem_cons_self ..)
            rw [← hcard_eq_LU eU lineOf hm x] at hge3
            change Sx.card ≤ _ at hge3
            omega
        have h1 := allLt_spec hexts_cov j.isLt
        simp only [hSx_unused' j hjSx, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := allLt_spec h1 hij
        have hdij := hSx_disjU i hiSx j hjSx (Fin.ne_of_lt hij)
        dsimp only [B] at hdij
        simp only [hSx_unused' i hiSx, hdij, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, hhas2_false] at h2
        have h3 := allLt_spec h2.2 hhi
        have hdhi := hSx_disjU h hhSx i hiSx (Fin.ne_of_lt hhi)
        have hdhj := hSx_disjU h hhSx j hjSx (Fin.ne_of_lt (lt_trans hhi hij))
        dsimp only [B] at hdhi hdhj
        simp only [hSx_unused' h hhSx, hdhi, hdhj, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h3
        obtain ⟨e, heMem, heEq⟩ := List.any_eq_true.mp h3
        exact ⟨e, heMem, (beq_iff_eq.mp heEq).trans hcand_eq.symm⟩
    obtain ⟨⟨cand', dstId, p⟩, heMem, heEq⟩ := hex_ext
    dsimp only at heEq
    subst heEq
    have heOk := List.all_eq_true.mp hexts_valid (cand, dstId, p) heMem
    simp only [Bool.and_eq_true] at heOk
    obtain ⟨⟨hp, hpres⟩, hdstMatch⟩ := heOk
    cases hgetDst : tree.get? dstId with
    | none => simp [hgetDst] at hdstMatch
    | some dst =>
      simp only [hgetDst, Bool.and_eq_true, beq_iff_eq] at hdstMatch
      obtain ⟨⟨⟨hdstSp, hdstLen⟩, hdst1⟩, hdst2⟩ := hdstMatch
      obtain ⟨eU', lineOf', hm', hmask', hcard'⟩ := perm_step L b hsp hp hpres eU lineOf hm
      refine ih (x :: done) dstId dst eU' lineOf' hm' hgetDst hdstSp ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.cons_append, List.nodup_cons]
        rw [List.nodup_append] at hnod
        refine ⟨fun hx' => ?_, List.nodup_append.mpr ⟨hnod.1, (List.nodup_cons.mp hnod.2.1).2,
          fun a ha b' hb' => hnod.2.2 a ha b' (List.mem_cons_of_mem _ hb')⟩⟩
        rcases List.mem_append.mp hx' with hxD | hxR
        · exact hxNotDone hxD
        · exact (List.nodup_cons.mp hnod.2.1).1 hxR
      · intro z
        rw [← hcovM z]
        simp only [List.mem_cons, List.mem_append]; tauto
      · intro a ha b' hb'
        rcases List.mem_cons.mp ha with rfl | haD
        · exact (List.pairwise_cons.mp hpwRem).1 b' hb'
        · exact hsorted a haD b' (List.mem_cons_of_mem _ hb')
      · exact (List.pairwise_cons.mp hpwRem).2
      · rw [hdstLen, hlen]; simp
      · intro c
        constructor
        · intro hcDst
          obtain ⟨c0, hc0Mem, hc0Eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdst2 c hcDst)
          have hceq := beq_iff_eq.mp hc0Eq
          rcases List.mem_cons.mp hc0Mem with rfl | hc0Old
          · exact ⟨x, List.mem_cons_self .., by rw [hmask' x]; exact hceq⟩
          · obtain ⟨y, hyD, rfl⟩ := (hcliqEq c0).mp hc0Old
            exact ⟨y, List.mem_cons_of_mem _ hyD, by rw [hmask' y]; exact hceq⟩
        · rintro ⟨z, hzMem, rfl⟩
          rw [hmask' z]
          rcases List.mem_cons.mp hzMem with rfl | hzD
          · exact List.contains_iff_mem.mp (List.all_eq_true.mp hdst1 cand (List.mem_cons_self ..))
          · exact List.contains_iff_mem.mp (List.all_eq_true.mp hdst1 (maskOf lineOf z)
              (List.mem_cons_of_mem _ ((hcliqEq _).mpr ⟨z, hzD, rfl⟩)))

end Walk

private def sub15 : BTree Row := .node ⟨1,[56,130],[(257,22,44790),(68,22,33895)],.direct 6 [1,0,2,3,4,5,2,4,1],.direct 6 [1,0,2,3,4,5,2,4,1]⟩ (.node ⟨1,[24,68,130,257],[],.direct 6 [0,1,2,3,4,5,3,4,5],.direct 6 [0,1,2,3,4,5,3,4,5]⟩ (.node ⟨3,[136,1025],[(34,89,43680),(258,88,44790),(20,98,40770),(68,92,44760),(80,103,40770),(272,104,41850),(528,105,43680),(96,106,41850)],.direct 5 [0,1,4,2,4,3,4,3,1,0,2],.direct 5 [0,1,4,2,4,3,4,3,1,0,2]⟩ (.node ⟨3,[140,258,528,1025],[(96,164,43680)],.direct 6 [0,1,2,3,2,1,2,4,3,0,5],.direct 6 [0,1,2,3,2,1,2,4,3,0,5]⟩ (.node ⟨5,[168,20,1025],[(66,338,44790),(258,345,44790),(514,346,44790),(4098,347,44790),(320,348,44790),(2304,349,44790)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[168,20,514,2304,4097],[(1088,617,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,4,5,0,3],.direct 6 [0,2,4,1,1,2,5,3,1,4,5,0,3]⟩ (.node ⟨6,[1104,130,260,6144,8200,16896],[],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,4098,8224,16388],[(72,958,8350),(264,952,29630),(520,962,29670),(2056,958,44790),(80,953,1870),(144,968,29640),(528,946,29670),(2112,970,44785),(640,946,8410),(2176,953,44785),(768,971,29665)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,3,4,1,2,5,2,0,0,1,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,1025],[(66,523,44750),(514,524,44790),(4098,525,44790)],.direct 6 [0,5,2,1,3,4,2,2,3,5,1,4,0],.direct 6 [0,5,2,1,3,4,2,2,3,5,1,4,0]⟩ (.node ⟨5,[20,136,320,1536,2080,4098],[],.direct 6 [0,1,2,3,4,1,5,5,4,1,3,2,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2056,4128,8193],[(260,1052,44790),(16388,1055,44790),(768,1055,27145),(16896,1059,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,384,528],[(3,207,44790),(68,211,44790)],.direct 5 [0,0,3,1,2,2,3,4,1,4,3],.direct 5 [0,0,3,1,2,2,3,4,1,4,3]⟩ (.node ⟨5,[132,2080,4098],[(1025,406,44790),(24,484,30710),(264,474,29600),(1032,485,44790),(272,447,44790),(528,463,30745),(320,457,44790),(1088,486,44790),(1536,483,43640)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨5,[132,320,1536,2049,4098],[(24,623,38310),(40,631,29600)],.direct 6 [0,2,4,5,4,5,2,3,1,4,0,1,3],.direct 6 [0,2,4,5,4,5,2,3,1,4,0,1,3]⟩ (.node ⟨6,[130,1028,2112,4112,8200,16385],[],.direct 6 [0,1,2,3,4,5,1,2,3,3,4,0,0,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,264,4097],[],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,2080,4098],[(1025,527,44790),(1032,591,44790),(1088,591,43705),(1536,592,44790)],.direct 6 [0,1,2,4,2,1,5,3,5,1,4,0,3],.direct 6 [0,1,2,4,2,1,5,3,5,1,4,0,3]⟩ (.node ⟨6,[1104,16420,130,6144],[(513,815,44790),(8193,817,44790),(264,832,44790),(520,826,44790),(8200,815,10545),(768,832,6855)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4112,8320,16385],[(66,1113,34095),(258,1101,34095),(768,1113,26170)],.direct 6 [0,4,1,2,3,3,5,1,2,2,0,1,4,0,5],.direct 6 [0,4,1,2,3,3,5,1,2,2,0,1,4,0,5]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,258,528],[(1025,131,44790),(96,149,44790),(160,151,44790),(1088,146,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨3,[160,258,528,1088],[(12,172,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[132,264,2049],[(34,417,29600),(66,390,29600),(514,396,30750),(4098,425,29600),(528,390,44790),(4112,433,29600),(544,417,44790),(1088,433,44790),(1536,425,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4]⟩ (.node ⟨5,[132,320,1025,2080,4112],[(514,621,30750)],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0]⟩ (.node ⟨6,[1104,130,2056,4128,8193,16388],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4352,16448],[(130,995,37890),(8194,995,44790),(40,998,43140),(520,972,21565),(8200,985,44790),(48,972,33895),(144,985,37890),(528,998,22830),(8224,985,25730),(640,985,12560),(8320,997,44790)],.direct 5 [0,4,1,2,3,3,2,4,1,0,1,2,3,4,0],.direct 6 [0,4,1,2,5,3,2,4,1,5,1,0,0,4,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,2049],[(66,528,44750),(514,529,44790),(4098,561,44790),(1088,566,44790),(1536,567,44790)],.direct 6 [0,3,1,2,2,3,5,4,5,3,0,1,4],.direct 6 [0,3,1,2,2,3,5,4,5,3,0,1,4]⟩ (.node ⟨6,[1025,2052,16386],[(40,781,22410),(72,760,26320),(264,766,37890),(520,762,42270),(8200,756,44790),(48,762,22410),(80,760,19630),(144,756,37890),(528,781,42270),(4112,766,44790),(4128,782,44790),(8224,770,2050),(640,770,8950),(8320,783,44790),(768,782,37890),(4352,779,44790)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.hitDisj [(8,6,[0,1,2,0,5,2,1,5,3,3,4,0,0,4,2]),(16,6,[1,2,3,5,0,3,0,2,4,4,0,1,1,5,3]),(32,6,[1,2,0,3,4,0,5,2,3,3,4,5,1,2,0])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8200,16416],[(80,1097,1870),(144,1083,14420),(528,1099,14115),(640,1095,13625),(768,1081,14115)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,3,132,320,528],[],.direct 6 [0,1,4,2,3,3,4,2,2,5,4],.direct 6 [0,1,4,2,3,3,4,2,2,5,4]⟩ (.node ⟨5,[168,272,2049,4098],[(68,507,36085),(516,508,36085),(1088,509,44790),(1536,510,43680)],.direct 6 [0,4,3,1,1,2,3,3,4,5,5,2,0],.direct 6 [0,4,3,1,1,2,3,3,4,5,5,2,0]⟩ (.node ⟨5,[132,264,514,1088,2080],[(4097,626,36150),(4112,638,44790)],.direct 6 [0,1,2,3,4,3,1,3,1,4,0,2,5],.direct 6 [0,1,2,3,4,3,1,3,1,4,0,2,5]⟩ (.node ⟨6,[130,1025,2052,4112,8200,16448],[],.direct 6 [0,1,2,3,4,5,4,2,3,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,260,2049,16896],[(40,1023,2975),(8200,1040,44790),(4128,1042,44790),(8224,1015,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1088,2304,4098],[(24,611,43640),(40,600,29630),(528,600,30745),(544,611,44790)],.direct 6 [0,1,2,4,4,5,1,3,1,5,0,2,3],.direct 6 [0,1,2,4,4,5,1,3,1,5,0,2,3]⟩ (.node ⟨6,[1104,130,768,8224],[(2049,837,27145),(4097,866,27145),(16385,856,27145),(2052,853,35060),(16388,900,27145),(2056,884,27145),(6144,847,10545)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 6 [5,1,2,3,0,4,1,0,2,0,2,5,4,3,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4128,8320,16385],[(66,1110,29965),(258,1110,38310),(80,1110,38125),(528,1110,22410),(768,1110,22935)],.direct 6 [0,3,1,2,4,2,3,1,5,5,0,1,4,0,3],.direct 6 [0,3,1,2,4,2,3,1,5,5,0,1,4,0,3]⟩ (.leaf) (.leaf)))))) (.node ⟨2,[12,144,258,513],[],.direct 6 [0,2,3,4,2,5,4,3,5,1],.direct 6 [0,2,3,4,2,5,4,3,5,1]⟩ (.node ⟨3,[140,34,80],[(513,126,44790),(1025,124,44790)],.direct 6 [1,0,2,3,2,4,5,4,0,1,3],.direct 6 [1,0,2,3,2,4,5,4,0,1,3]⟩ (.node ⟨3,[160,258,513,1088],[(12,169,44790),(20,167,40770)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨5,[168,272,1088],[(2049,354,44790),(4097,355,44790),(514,376,44790),(4098,379,44790),(516,368,36085),(2052,378,44790)],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3]⟩ (.node ⟨5,[132,272,1025,2080,4098],[],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4]⟩ (.node ⟨6,[1104,130,2052,4128,8193,16896],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8320,16386],[(40,990,22410),(72,913,28705),(264,935,37890),(520,958,42270),(48,958,22410),(80,913,35605),(528,990,42270),(4112,935,44790),(4128,947,44790),(768,947,37890),(4352,981,44790)],.direct 6 [0,1,2,3,4,5,3,4,2,0,2,3,5,1,0],.direct 6 [0,1,2,3,4,5,3,4,2,0,2,3,5,1,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1025,4112],[(34,526,29600),(66,531,29600),(514,547,43640),(544,552,44790),(2080,553,44790)],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3]⟩ (.node ⟨6,[1104,130,16385],[(36,705,30685),(260,706,44790),(2052,707,44790),(40,708,16390),(264,708,44790),(520,709,28615),(2056,710,44790),(8200,709,16990),(4128,706,16390),(8224,711,4385),(768,711,14715),(4352,705,2285),(6144,707,16390)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.hitDisj [(4,6,[0,4,0,5,1,3,2,1,4,1,0,2,4,5,3]),(8,6,[2,5,4,0,1,1,0,4,3,3,2,4,5,2,0]),(32,6,[2,1,4,3,0,0,1,4,5,5,2,3,0,2,1])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8320,16416],[(66,1076,34095),(258,1063,38310),(72,1077,3735),(264,1072,29630),(520,1078,42130),(768,1068,33065)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,3,384,528],[(68,222,44790)],.direct 6 [0,1,4,2,3,3,4,5,2,5,4],.direct 6 [0,1,4,2,3,3,4,5,2,5,4]⟩ (.node ⟨5,[168,322,1025,2052],[(528,490,38240),(4112,491,44790)],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5]⟩ (.node ⟨5,[132,272,1032,2080,4098],[],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨6,[130,1025,2052,4112,8224,16896],[],.direct 6 [0,1,2,4,3,5,3,2,4,4,3,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,6144,16385],[(36,1019,30685),(8224,1031,44790)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1032,2080],[(4097,558,44790),(514,594,30750),(4098,599,44790),(528,593,36145),(4112,603,44790)],.direct 6 [0,3,1,2,2,5,3,4,2,5,0,1,4],.direct 6 [0,3,1,2,2,5,3,4,2,5,0,1,4]⟩ (.node ⟨6,[1104,130,4097,16388],[(40,837,15970),(264,857,44790),(520,857,15970),(2056,877,44790),(8200,837,44790),(8224,874,15135),(768,868,27145)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4352,8194,16448],[(513,1117,3575),(48,1117,33885),(144,1067,33885),(528,1124,33885),(640,1067,3575)],.direct 6 [4,0,1,2,3,5,3,1,2,2,3,1,0,5,4],.direct 6 [4,0,1,2,3,5,3,1,2,2,3,1,0,5,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,272,1025],[(12,148,44790),(68,148,44760)],.direct 6 [0,1,3,4,3,1,2,4,5,0,2],.direct 6 [0,1,3,4,3,1,2,4,5,0,2]⟩ (.node ⟨4,[3],[(68,181,38280),(132,181,44760),(516,181,38310),(1028,181,44790),(40,181,36120),(136,181,43680),(264,181,36150),(1032,181,43710),(48,181,29640),(80,181,30720),(272,181,29670),(528,181,30750),(544,181,38305),(1056,181,44785),(320,181,36145),(1088,181,43705),(384,181,29665),(640,181,30745)],.direct 5 [0,1,2,3,4,3,4,2,4,2,3],.split 0 (.hitDisj [(68,5,[0,1,0,2,3,2,0,4,3,4,2])]) (.hitDisj [(4,5,[0,1,0,4,2,4,2,3,2,3,4]),(8,5,[0,1,4,0,2,2,4,3,3,2,4]),(16,5,[0,1,4,2,0,2,3,4,3,4,2]),(32,5,[0,1,4,2,3,0,4,2,2,3,4]),(64,5,[0,1,2,4,3,4,0,2,3,2,4])])⟩ (.node ⟨5,[20,136,544],[(1025,388,44790),(2049,388,38280),(4097,410,44790),(66,439,38280),(258,439,44790),(4098,454,44790),(320,459,43705),(1088,460,44790),(2304,460,38280)],.direct 6 [0,3,1,2,2,3,1,1,2,4,4,0,5],.direct 6 [0,3,1,2,2,3,1,1,2,4,4,0,5]⟩ (.node ⟨5,[132,544,1025,2304,4112],[(66,623,43645)],.direct 6 [0,5,2,3,4,3,5,3,4,1,1,2,0],.direct 6 [0,5,2,3,4,3,5,3,4,1,1,2,0]⟩ (.node ⟨6,[130,1040,2049,4352,8200,16416],[],.direct 5 [0,1,4,2,3,3,1,4,2,2,0,4,3,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,513,6144],[(264,1007,44790),(8200,1010,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1032,2049],[(34,566,44785),(514,548,30750),(4098,580,44790),(528,530,36145),(4112,582,44790),(544,571,36145)],.direct 6 [0,5,4,2,4,2,3,2,1,4,3,1,0],.direct 6 [0,5,4,2,4,2,3,2,1,4,3,1,0]⟩ (.node ⟨6,[1104,2180,4354,16897],[(8232,800,44790),(40,801,44790),(8200,801,13590),(8224,801,7425)],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 6 [0,1,2,4,3,4,1,3,2,3,2,0,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4128,8320,16388],[(66,1081,2950),(258,1078,2950),(80,1081,27010),(528,1078,27010),(768,1109,22935)],.direct 5 [0,3,1,2,4,2,3,4,1,4,1,0,0,2,3],.direct 5 [0,3,1,2,4,2,3,4,1,4,1,0,0,2,3]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,272],[(1025,275,44790),(2049,283,44790),(4097,283,43705),(34,295,43710),(66,296,43670),(514,297,30750),(4098,298,43705),(40,296,44760),(1032,299,44790),(544,297,29665),(2080,298,44790),(1088,299,43705),(1536,300,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.hitDisj [(1,5,[0,3,1,4,2,4,3,4,3,0,0,1,2]),(2,5,[0,0,2,3,2,3,4,3,1,2,4,1,0]),(8,5,[0,3,1,0,1,4,3,2,3,1,0,4,2]),(32,5,[0,2,3,4,3,0,2,1,2,3,4,0,1])]⟩ (.node ⟨5,[168,20,514,1088],[(2049,497,44790),(4097,508,44790),(2304,517,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5]⟩ (.node ⟨5,[20,136,544,1025,2304,4098],[],.direct 6 [0,2,3,5,4,2,3,3,5,1,1,0,4],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,132,2056,4097,16386],[(8224,1049,15135),(768,1049,14715)],.direct 6 [2,1,3,4,0,3,1,0,4,0,2,5,5,2,3],.direct 6 [2,1,3,4,0,3,1,0,4,0,2,5,5,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,258,1088,4097],[],.direct 6 [0,2,4,1,1,2,4,3,1,2,0,5,3],.direct 6 [0,2,4,1,1,2,4,3,1,2,0,5,3]⟩ (.node ⟨6,[1025,2056,4098,16896],[(36,932,6380),(132,933,12280),(260,934,7460),(48,933,22360),(80,934,35180),(144,932,42920),(8224,910,44790),(8320,910,27150)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.direct 6 [0,1,4,2,3,4,3,1,2,2,3,0,0,5,4]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,264,513,6144],[],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub16 : BTree Row := .node ⟨1,[130,257],[(68,23,44790),(24,24,44790),(40,24,41850),(72,25,20925),(48,26,20925)],.direct 6 [0,1,2,5,3,4,2,3,4],.direct 6 [0,1,2,5,3,4,2,3,4]⟩ (.node ⟨1,[24,68,130,288],[],.direct 6 [2,0,1,3,4,5,3,4,2],.direct 6 [2,0,1,3,4,5,3,4,2]⟩ (.node ⟨3,[160,513],[(258,90,44790),(12,102,44790),(20,95,40770),(68,101,44760),(264,107,43680),(1032,108,40740),(80,106,40770),(272,109,44790),(1088,110,40770)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨3,[140,258,528,1088],[],.direct 5 [1,0,2,3,2,0,2,4,3,4,1],.direct 5 [1,0,2,3,2,0,2,4,3,4,1]⟩ (.node ⟨5,[168,272,2049],[(66,346,38305),(514,350,38305),(4098,351,44790),(68,352,43680),(516,353,36085),(1088,354,44790),(1536,355,43680)],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3]⟩ (.node ⟨5,[168,272,1025,2052,4098],[],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3]⟩ (.node ⟨6,[1104,130,2056,4352,8193,16416],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4112,16448],[(130,970,12560),(258,940,34095),(8194,920,44790),(40,972,44355),(264,969,3730),(520,969,29130),(8200,963,44790),(8224,948,44790),(640,940,12560),(8320,920,24460),(768,967,22830)],.direct 5 [0,3,1,4,2,1,2,3,4,4,2,0,0,3,1],.direct 6 [0,3,1,4,2,5,4,2,1,2,1,0,0,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,544,4097],[(66,523,36080),(1088,526,44790)],.direct 6 [0,1,2,3,2,3,5,3,4,2,0,4,1],.direct 6 [0,1,2,3,2,3,5,3,4,2,0,4,1]⟩ (.node ⟨6,[1104],[(16897,642,44370),(6145,642,41850),(8322,642,41160),(4354,642,29130),(16420,642,44790),(2180,642,42270),(8232,642,43680),(776,642,30390),(513,643,43680),(2049,643,36110),(4097,643,41160),(8193,644,43680),(16385,643,33590),(130,643,44790),(258,643,38240),(4098,643,44370),(8194,643,37820),(16386,644,44790),(36,643,43260),(132,643,40740),(260,644,40740),(2052,643,35060),(16388,643,32540),(40,643,42270),(264,643,31940),(520,643,41850),(2056,644,42270),(8200,643,31520),(4128,644,29665),(8224,643,15135),(16416,643,14115),(640,644,27145),(2176,643,11595),(8320,643,8835),(768,643,14715),(4352,643,8415),(16896,643,13065),(6144,643,10545)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.split 0 (.hitDisj [(16897,4,[0,3,2,1,0,0,1,3,2,0,2,1,0,3,0])]) (.split 1 (.hitDisj [(16897,4,[0,3,2,1,0,0,1,3,2,0,2,1,0,3,0]),(8322,4,[3,0,2,1,0,0,1,0,2,3,2,1,0,0,3])]) (.hitDisj [(1,6,[0,3,4,2,1,4,2,5,3,1,0,5,3,0,4]),(2,6,[5,0,4,0,1,4,0,1,3,1,2,5,3,2,4]),(4,6,[4,3,0,2,1,1,2,3,0,4,0,5,5,3,4]),(8,6,[3,4,2,0,1,1,0,4,5,3,2,0,5,4,3]),(32,6,[4,3,2,5,0,0,1,3,5,4,2,1,0,3,4])]))⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2056,8193,16896],[(36,1039,13065),(260,1053,44790),(4128,1059,44790),(4352,1039,27145)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,132,528],[(3,208,44790),(320,212,44790)],.direct 5 [0,0,3,1,2,2,3,1,1,4,3],.direct 5 [0,0,3,1,2,2,3,1,1,4,3]⟩ (.node ⟨5,[132,544,2304],[(1025,407,44790),(4097,407,29665),(66,454,43645),(4098,477,29665),(24,481,38310),(1032,484,44790),(4112,484,29665),(1088,477,44790)],.direct 6 [0,3,1,2,1,2,3,2,3,1,4,0,5],.direct 6 [0,3,1,2,1,2,4,2,3,1,4,0,5]⟩ (.node ⟨5,[132,320,1536,2049,4112],[(34,631,44785),(40,630,29600)],.direct 6 [0,5,1,2,2,4,3,4,2,5,3,1,0],.direct 6 [0,5,1,2,2,4,3,4,2,5,3,1,0]⟩ (.node ⟨6,[130,1040,2056,4097,8224,16388],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,264,6144],[(513,1007,44790),(8193,1007,21565)],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1032,2080],[(4097,564,44790),(66,588,43670),(514,589,30750),(4098,591,44790)],.direct 6 [0,3,1,2,2,5,3,4,3,5,0,1,4],.direct 6 [0,3,1,2,2,5,3,4,3,5,0,1,4]⟩ (.node ⟨6,[1104,16420,130,4352],[(513,821,25800),(2049,827,44790),(8193,816,44790),(520,827,25800),(2056,821,44790),(8200,816,25800)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8200,16896],[(66,1097,16485),(130,1117,44790),(48,1107,20670),(80,1116,7460),(144,1075,6380)],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,160,1025],[(258,132,44790),(80,144,44790),(272,148,44790),(528,150,44790)],.direct 6 [0,1,3,2,4,1,5,3,4,0,2],.direct 6 [0,1,3,2,4,1,5,3,4,0,2]⟩ (.node ⟨3,[160,258,528,1032],[(68,173,41820)],.direct 5 [1,0,3,3,2,0,4,3,2,1,4],.direct 5 [1,0,3,3,2,0,4,3,2,1,4]⟩ (.node ⟨5,[132,1032,2049],[(34,419,44750),(66,405,43640),(258,421,44790),(514,397,30750),(4098,426,44790),(272,416,44790),(528,391,30745),(4112,434,44790),(544,435,44790),(320,431,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4]⟩ (.node ⟨5,[20,136,320,514,2049],[],.direct 6 [0,2,1,3,3,5,2,4,3,5,0,1,4],.direct 6 [0,2,1,3,3,5,2,4,3,5,0,1,4]⟩ (.node ⟨6,[1104,130,768,2056,4128,16388],[],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,2180,4354,8232,16897],[],.direct 6 [0,1,2,3,4,2,1,4,3,3,0,5,5,0,1],.direct 6 [0,1,2,3,4,2,1,4,3,3,0,5,5,0,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1032,2049],[(34,560,44760),(66,533,43670),(514,549,30750),(4098,562,44790),(544,568,29665)],.direct 6 [0,3,1,2,2,5,3,4,3,5,0,1,4],.direct 6 [0,3,1,2,2,5,3,4,3,5,0,1,4]⟩ (.node ⟨6,[1025,2056,16386],[(36,749,43140),(132,749,44400),(260,773,37920),(48,784,23720),(80,785,37910),(144,784,28760),(528,763,42270),(4112,763,44790),(4128,781,23705),(8224,786,4205),(640,781,28745),(8320,786,2945),(768,774,22275),(4352,774,15975)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.hitDisj [(4,6,[1,3,0,4,0,5,0,3,4,2,0,1,1,5,2]),(16,6,[1,2,4,3,0,3,0,2,5,1,0,4,5,2,1]),(32,6,[1,2,4,0,3,0,3,4,5,5,3,4,2,0,1])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8200,16448],[(48,1068,1870),(144,1098,38070),(528,1100,24490),(640,1098,14420),(768,1068,25520)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,264,528,1088],[],.direct 6 [0,1,2,3,4,5,4,3,4,2,5],.direct 6 [0,1,2,3,4,5,4,3,4,2,5]⟩ (.node ⟨5,[168,272,514,4097],[(68,505,36085),(2052,507,38305),(1088,507,44790)],.direct 6 [0,2,4,1,4,2,5,3,1,4,5,0,3],.direct 6 [0,2,4,1,4,2,5,3,1,4,5,0,3]⟩ (.node ⟨5,[132,264,1536,2080,4098],[],.direct 6 [0,1,2,3,5,1,4,4,5,1,3,2,0],.direct 6 [0,1,2,3,5,1,4,4,5,1,3,2,0]⟩ (.node ⟨6,[130,260,1040,4097,8224,16896],[],.direct 5 [0,1,2,4,3,3,1,2,4,4,0,2,3,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,2049,16388],[(4128,1037,31940),(8224,1017,4385)],.direct 6 [2,1,3,4,0,5,1,0,3,0,2,4,5,2,1],.direct 6 [2,1,3,4,0,5,1,0,3,0,2,4,5,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1088,4098],[(2049,581,44790),(24,612,43645),(264,589,44790),(272,589,29665),(2304,611,44790)],.direct 6 [0,1,2,4,5,4,1,3,1,5,0,2,3],.direct 6 [0,1,2,4,5,4,1,3,1,5,0,2,3]⟩ (.node ⟨6,[1104,130,2052,16416],[(513,838,35060),(4097,872,44790),(8193,886,22270),(264,870,3395),(520,850,22270),(8200,901,44790),(768,836,14715),(4352,854,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [3,1,2,4,0,4,1,0,2,0,2,3,5,4,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4112,8194,16896],[],.direct 6 [4,0,1,2,3,5,3,1,0,2,3,1,0,4,5],.direct 6 [4,0,1,2,3,5,3,1,0,2,3,1,0,4,5]⟩ (.leaf) (.leaf)))))) (.node ⟨2,[12,18,192,288],[(513,50,44790)],.direct 5 [0,1,2,3,4,2,1,4,3,0],.direct 5 [0,1,2,3,4,2,1,4,3,0]⟩ (.node ⟨3,[140,258,1088],[(513,125,44790),(528,128,44790)],.direct 5 [1,0,2,3,2,0,2,4,3,4,1],.direct 5 [1,0,2,3,2,0,2,4,3,4,1]⟩ (.node ⟨3,[12,80,160,1025],[(258,165,44790)],.direct 6 [0,1,3,2,4,1,5,3,4,0,2],.direct 6 [0,1,3,2,4,1,5,3,4,0,2]⟩ (.node ⟨5,[168,1088,2304],[(4097,359,29600),(514,379,30710),(4098,380,44790),(20,373,44790),(516,371,36085),(528,370,30710),(4112,381,30710)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[20,136,258,544,2049],[(1088,619,44790)],.direct 6 [0,2,5,3,3,1,5,4,3,2,0,1,4],.direct 6 [0,2,5,3,3,1,5,4,3,2,0,1,4]⟩ (.node ⟨6,[1104,130,260,2049,8200,16896],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1028,2056,4098,16896],[(8193,988,38130),(48,919,22690),(80,988,35180),(144,926,16390),(8224,926,22905),(8320,919,16605)],.direct 5 [3,0,1,2,4,4,0,1,2,2,3,1,4,3,0],.direct 6 [3,0,1,2,4,4,0,1,2,2,3,1,4,5,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,544,1025],[(66,528,36080),(4098,549,44790),(4112,552,44790)],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0]⟩ (.node ⟨6,[1104,130,2049],[(36,712,43260),(260,713,44790),(16388,714,44790),(40,708,22690),(264,715,31940),(520,716,22690),(8200,717,44790),(4128,718,44790),(8224,705,44790),(16416,715,44790),(768,719,27145),(4352,720,44790),(16896,721,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.hitDisj [(4,6,[0,4,0,5,1,3,2,1,4,1,0,2,4,5,3]),(8,6,[2,3,4,0,1,4,0,1,5,1,2,0,5,2,3]),(32,6,[2,1,3,4,0,0,1,3,5,5,2,3,0,4,1])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8224,16448],[(130,1079,44790),(258,1063,31820),(132,1080,6975),(260,1073,31820),(640,1081,11610),(768,1064,35225)],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,3,132,528],[(320,223,44790)],.direct 6 [0,1,4,2,3,3,4,2,2,5,4],.direct 6 [0,1,4,2,3,3,4,2,2,5,4]⟩ (.node ⟨5,[168,322,20,1536],[(2049,490,44790),(4097,490,43705)],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5]⟩ (.node ⟨5,[132,272,1536,2080,4098],[],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨6,[130,1028,2112,4112,8193,16896],[],.direct 6 [0,1,2,4,3,4,5,2,1,3,0,2,1,4,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,2052,16385],[(4128,1023,22270),(8224,1032,4385)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,528,1032],[(2049,542,44790),(4097,570,44790),(2080,602,44790)],.direct 6 [0,1,2,3,5,1,4,3,4,1,0,2,5],.direct 6 [0,1,2,3,5,1,4,3,4,1,0,2,5]⟩ (.node ⟨6,[1104,130,2049,4352],[(36,858,2285),(16388,851,44790),(40,853,22690),(520,872,27145),(8200,875,16990),(8224,838,44790),(16416,835,44790),(16896,875,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 6 [2,4,3,1,0,5,1,0,3,0,2,1,4,2,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4352,8194,16416],[(513,1125,24800),(72,1065,21825),(520,1126,21825),(80,1079,34815),(528,1126,7075)],.direct 6 [2,0,1,3,4,4,5,0,3,3,2,1,4,2,5],.direct 6 [2,0,1,3,4,4,5,0,3,3,2,1,4,2,5]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,258,1088],[(513,143,44790),(12,147,44790),(20,150,40770),(528,159,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨4,[1028],[(3,181,44790),(40,182,29605),(136,183,43710),(264,184,15975),(48,184,44785),(80,182,43705),(272,185,38310),(528,184,10575),(544,183,29605),(320,182,36110),(384,184,44760),(640,182,44760)],.direct 5 [0,0,1,2,3,2,3,1,3,1,2],.direct 4 [0,0,1,2,3,2,3,1,3,1,2]⟩ (.node ⟨5,[132,320,1032],[(2049,431,44790),(4097,411,44790),(34,442,44785),(514,451,30750),(4098,455,44790),(528,452,36145),(4112,461,44790),(544,462,36145),(2080,463,44790)],.direct 6 [0,3,1,2,5,2,1,2,4,5,0,4,3],.direct 6 [0,3,1,2,5,2,1,2,4,5,0,4,3]⟩ (.node ⟨5,[20,160,258,1032,2049],[],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4]⟩ (.node ⟨6,[130,1028,2112,4097,8200,16896],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,4352,8193],[(520,1009,25800),(2056,1011,44790)],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,2049,4112],[(34,561,44785),(514,551,30750),(40,566,29600),(1032,582,44790),(544,570,36145),(1536,576,44790)],.direct 6 [0,5,1,2,2,5,3,3,2,4,4,1,0],.direct 6 [0,5,1,2,2,5,3,3,2,4,4,1,0]⟩ (.node ⟨6,[1104,2180,16897,258],[(40,802,24260),(8200,803,44790),(4128,804,44790),(8224,802,44790)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.direct 6 [0,3,1,4,2,4,3,2,1,2,1,0,0,5,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8194,16388],[(48,1072,27010),(80,1072,33885),(144,1101,33885),(528,1090,33885),(640,1110,37890)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,320],[(1025,276,44790),(2049,286,44790),(4097,281,44790),(34,296,44785),(514,301,30750),(4098,302,44790),(24,303,38310),(40,296,29600),(1032,304,44790),(528,301,36145),(4112,305,44790),(544,306,36145),(2080,307,44790),(1536,308,44790)],.direct 6 [0,5,1,3,3,4,1,2,3,5,0,4,2],.hitDisj [(1,5,[0,4,1,3,3,4,0,2,3,4,0,1,2]),(2,5,[0,0,4,3,4,3,1,3,2,4,1,2,0]),(8,6,[0,5,3,0,4,1,3,1,2,5,0,2,4]),(16,6,[0,4,1,5,0,4,3,3,2,1,5,2,0])]⟩ (.node ⟨5,[168,20,514,2304],[(1025,502,44790),(4097,511,44790),(1088,517,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5]⟩ (.node ⟨5,[20,136,258,544,1088,4097],[],.direct 6 [0,1,2,3,3,4,2,2,3,5,0,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,520,8193],[(4128,1050,27145),(16416,1051,41850),(6144,1051,44790)],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,320,514,2049],[],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨6,[1025,2056,8194,16896],[(36,909,4475),(132,914,4475),(260,935,4510),(48,932,22360),(80,915,22150),(144,936,35390),(4112,931,27150),(4128,937,44790),(4352,930,27145)],.direct 5 [0,1,3,2,4,2,1,4,3,4,3,0,0,2,1],.direct 6 [0,1,4,2,5,4,5,1,2,2,3,0,0,3,4]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,520,6144,8193],[],.direct 6 [3,2,0,5,1,1,2,4,0,3,0,5,1,4,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub17 : BTree Row := .node ⟨1,[24,130],[(257,24,44790),(68,26,44790),(288,27,44790)],.direct 5 [1,0,2,4,3,4,2,3,1],.direct 5 [1,0,2,4,3,4,2,3,1]⟩ (.node ⟨2,[513],[(18,35,38310),(66,35,38280),(258,35,37920),(12,35,44790),(36,35,44760),(132,35,44400),(72,35,44720),(264,35,44180),(48,35,38240),(144,35,37700),(288,35,37820),(192,35,44300)],.direct 6 [0,2,3,3,5,4,2,5,4,1],.split 0 (.hitDisj [(18,5,[0,0,4,4,0,2,3,3,2,1])]) (.direct 6 [0,2,3,3,5,4,2,5,4,1])⟩ (.node ⟨3,[160,1025],[(258,91,44790),(12,96,44790),(20,100,40770),(68,93,41820),(264,107,44790),(80,104,41820),(272,111,44790),(528,112,41820)],.direct 5 [0,1,3,3,4,1,2,3,4,0,2],.direct 5 [0,1,3,3,4,1,2,3,4,0,2]⟩ (.node ⟨3,[140,272,513,1088],[(34,164,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨5,[168,1025,2052],[(66,343,38305),(258,347,43680),(514,354,38305),(4098,356,44790),(272,357,44790),(528,358,30710),(4112,359,44790),(320,360,29600)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[168,20,1536,2304,4097],[(66,618,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3]⟩ (.node ⟨6,[1104,130,2052,4352,8193,16416],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4352,16416],[(66,941,17055),(130,923,37890),(8194,971,44790),(72,968,29125),(520,965,22830),(8200,941,44790),(80,965,39230),(144,960,37890),(528,972,30390),(640,960,19615),(8320,923,19615)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.direct 6 [0,2,1,3,4,3,2,4,1,4,1,0,0,5,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1025,2080],[(66,525,43670),(514,526,30750),(4098,527,44790)],.direct 6 [0,5,2,1,2,3,5,3,4,2,1,4,0],.direct 6 [0,5,2,1,2,3,5,3,4,2,1,4,0]⟩ (.node ⟨6,[1025],[(66,645,30170),(130,646,44400),(258,645,15050),(4098,645,29670),(8194,647,6860),(16386,645,44790),(36,645,30180),(132,645,28920),(260,647,40850),(2052,648,42270),(16388,648,44790),(40,646,43140),(72,645,28910),(264,645,13790),(520,645,27150),(2056,645,42270),(8200,647,5600),(48,645,15060),(80,647,25730),(144,645,13800),(528,648,27150),(4112,648,29670),(4128,645,29665),(8224,647,14415),(16416,645,44785),(2112,648,42265),(16448,648,44785),(640,645,27145),(2176,645,42265),(8320,647,13155),(768,648,27145),(4352,648,29665),(16896,647,44790),(6144,647,29670)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.split 0 (.hitDisj [(16450,4,[0,0,1,2,3,2,0,3,1,3,1,0,0,2,0])]) (.split 1 (.hitDisj [(16450,4,[0,0,1,2,3,2,0,3,1,3,1,0,0,2,0]),(2180,4,[0,2,0,3,1,3,1,0,2,0,1,0,2,3,0])]) (.hitDisj [(2,6,[0,0,2,4,5,4,1,2,3,5,1,2,3,4,0]),(4,6,[1,3,0,5,2,2,4,3,0,1,0,4,2,5,1]),(8,6,[0,4,1,0,5,1,2,4,3,3,2,0,5,4,1]),(16,6,[1,3,2,5,0,2,0,3,4,4,0,1,1,5,2]),(32,6,[0,4,1,2,3,0,2,4,5,5,1,2,3,4,0])]))⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,6144,16896],[(8193,1049,44790),(40,1060,40740),(8200,1023,44790),(8224,1023,27145)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,132,272],[(3,209,44790)],.direct 5 [0,0,3,1,2,2,3,1,1,2,3],.direct 4 [0,0,3,1,2,2,3,1,1,2,3]⟩ (.node ⟨5,[132,1088,2304],[(4097,429,43640),(34,448,44750),(514,473,43640),(4098,479,44790),(24,480,43640),(40,457,29630),(528,458,30745),(4112,486,43640),(544,477,44790)],.direct 6 [0,3,1,5,4,5,3,2,3,4,0,1,2],.direct 6 [0,3,1,5,4,5,3,2,3,4,0,1,2]⟩ (.node ⟨5,[132,264,1536,2049,4098],[],.direct 6 [0,2,1,3,5,4,2,4,2,5,3,1,0],.direct 6 [0,2,1,3,5,4,2,4,2,5,3,1,0]⟩ (.node ⟨6,[130,1028,2049,4112,8200,16896],[],.direct 5 [0,1,2,3,4,2,3,4,1,4,0,3,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,4352,16385],[(36,1015,30685),(8224,1016,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1032,4098],[(2049,562,44790),(544,590,29665),(2080,591,44790)],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨6,[1104,130,2049,8224],[(260,833,4385),(16388,834,44790),(264,835,31940),(520,836,22690),(768,837,27145),(4352,838,44790),(16896,839,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8320,16388],[(66,1115,20855),(258,1085,38310),(768,1118,22935)],.direct 5 [0,4,1,2,3,2,4,3,1,3,1,0,0,2,4],.direct 5 [0,4,1,2,3,2,4,3,1,3,1,0,0,2,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,160,258],[(513,135,44790),(1025,132,44790),(80,145,44790),(528,151,44790),(1088,147,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨3,[12,160,272,1088],[(513,173,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨5,[132,2049,4112],[(34,414,44750),(66,404,43640),(258,422,44790),(514,401,30750),(40,431,29630),(264,433,29600),(1032,434,44790),(544,435,29665),(320,432,44790),(1088,436,44790),(1536,437,43640)],.direct 6 [0,4,1,2,2,4,5,3,2,4,0,1,3],.direct 6 [0,4,1,2,2,4,5,3,2,4,0,1,3]⟩ (.node ⟨5,[132,258,528,1025,2080],[],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4]⟩ (.node ⟨6,[1104,132,768,2056,4097,8224],[],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,5,4,2,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,2180,4354,16897,40],[],.direct 6 [0,1,2,4,3,5,1,3,2,3,2,0,0,4,1],.direct 6 [0,1,2,4,3,5,1,3,2,3,2,0,0,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,544,2049],[(66,539,36080),(4098,569,44790),(4112,568,44790),(1088,563,44790)],.direct 6 [0,4,3,2,3,1,4,2,4,3,5,1,0],.direct 6 [0,4,3,2,3,1,4,2,4,3,5,1,0]⟩ (.node ⟨6,[1025,2056,16416],[(66,752,30100),(130,784,44370),(258,787,19830),(4098,762,23720),(8194,758,4210),(132,752,26340),(260,780,19860),(80,780,22360),(144,787,44370),(528,766,22270),(4112,750,31460),(640,762,28745),(8320,758,2945),(768,750,35225),(4352,766,15975)],.direct 5 [0,3,2,1,4,1,3,4,2,4,2,0,0,1,3],.hitDisj [(2,6,[0,0,2,1,5,1,3,2,4,5,3,2,4,1,0]),(4,6,[3,4,0,0,5,0,5,2,1,3,1,2,4,0,3]),(16,6,[2,5,3,0,0,0,1,3,4,2,1,3,4,5,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8194,16416],[(132,1069,5600),(260,1095,38130),(640,1095,23705),(768,1098,5600)],.direct 5 [0,1,4,2,3,2,3,4,1,0,3,4,1,2,0],.direct 5 [0,1,4,2,3,2,3,4,1,0,3,4,1,2,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,264,528,1056],[],.direct 6 [0,1,2,3,4,5,2,3,4,5,2],.direct 6 [0,1,2,3,4,5,2,3,4,5,2]⟩ (.node ⟨5,[168,20,514,4097],[(320,501,29600),(1088,508,44790),(2304,511,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,4,5,0,3],.direct 6 [0,2,4,1,1,2,5,3,1,4,5,0,3]⟩ (.node ⟨5,[132,264,1088,2080,4098],[(528,636,44790)],.direct 6 [0,1,2,3,5,1,4,4,5,1,3,2,0],.direct 6 [0,1,2,3,5,1,4,4,5,1,3,2,0]⟩ (.node ⟨6,[130,1028,2112,4112,8224,16385],[],.direct 6 [0,1,2,4,3,3,1,2,4,4,5,0,0,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,6144,16388],[(513,1018,30265),(8193,1043,44790),(8224,1018,15135)],.direct 6 [4,1,2,3,0,5,1,0,2,0,2,3,4,5,1],.direct 6 [4,1,2,3,0,5,1,0,2,0,2,3,4,5,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,320,1536],[(2049,556,38280),(4097,556,36110),(34,596,38280),(4098,612,43705),(2080,612,44790)],.direct 6 [0,3,1,2,2,3,1,1,2,3,0,4,5],.direct 6 [0,3,1,2,2,3,1,1,2,3,0,4,5]⟩ (.node ⟨6,[1104,130,2052,4352],[(513,834,35060),(8193,887,44790),(16385,834,2285),(40,900,8415),(520,854,27145),(8200,872,31520),(8224,872,15135),(16416,854,44790),(16896,874,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4098,8320,16416],[(513,1114,1865),(264,1103,42355),(520,1131,22905),(528,1114,33125),(768,1124,42355)],.direct 5 [2,0,1,4,3,3,0,1,4,4,2,1,3,2,0],.direct 5 [2,0,1,4,3,3,0,1,4,4,2,1,3,2,0]⟩ (.leaf) (.leaf)))))) (.node ⟨2,[12,48,192,258],[(513,51,44790)],.direct 5 [0,1,2,3,1,4,3,2,4,0],.direct 5 [0,1,2,3,1,4,3,2,4,0]⟩ (.node ⟨3,[140,34,272],[(513,127,40740),(1025,125,41850),(1088,129,41850)],.direct 5 [1,0,2,3,2,4,2,4,0,1,3],.direct 5 [1,0,2,3,2,4,2,4,0,1,3]⟩ (.node ⟨3,[12,80,160,258],[(513,168,41850),(1025,165,44790)],.direct 6 [1,0,3,2,3,0,4,5,2,1,4],.direct 6 [1,0,3,2,3,0,4,5,2,1,4]⟩ (.node ⟨5,[168,1088,2052],[(4097,363,36085),(258,372,43680),(514,378,38305),(4098,381,44790),(272,378,44790),(528,372,30710),(4112,381,38305)],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0]⟩ (.node ⟨5,[20,160,264,514,2049],[(1088,620,44790)],.direct 6 [0,2,1,3,5,4,2,3,2,4,0,1,5],.direct 6 [0,2,1,3,5,4,2,3,2,4,0,1,5]⟩ (.node ⟨6,[1104,130,2052,4128,8200,16896],[],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,6144,8194,16896],[(36,908,11595),(132,976,11595),(260,990,4940),(40,978,7280),(72,982,28700),(264,982,6020),(48,908,41835),(80,990,35180),(144,976,41835)],.direct 6 [0,1,2,3,4,3,5,4,1,4,2,0,1,3,5],.direct 6 [0,1,2,3,4,3,5,4,1,4,2,0,1,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1025,2080],[(66,530,29600),(514,547,44790),(4098,550,44790),(528,551,44790),(4112,553,44790)],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0]⟩ (.node ⟨6,[1104,130,8193],[(36,718,30685),(260,722,44790),(2052,723,44790),(16388,724,15970),(40,725,40740),(264,718,31940),(520,726,28615),(2056,727,44790),(4128,727,27145),(16416,726,3395),(768,724,14715),(4352,723,27145),(16896,728,44790),(6144,729,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.hitDisj [(4,6,[0,4,0,2,1,3,2,1,4,5,0,2,4,3,5]),(8,6,[3,0,5,0,1,1,0,5,4,4,2,3,1,2,0]),(32,6,[3,1,4,5,0,0,1,0,4,0,2,5,3,2,1])]⟩ (.leaf) (.leaf)) (.node ⟨6,[130,1028,4352,8193,16416],[(72,1070,8345),(520,1065,28580),(2056,1074,29600),(80,1079,7045),(528,1076,29670),(2112,1082,7045)],.direct 6 [0,1,2,3,4,3,4,2,1,0,4,2,5,3,0],.direct 6 [0,1,2,3,4,3,4,2,1,0,4,2,5,3,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,3,132,272],[],.direct 5 [0,1,4,2,3,3,4,2,2,3,4],.direct 5 [0,1,4,2,3,3,4,2,2,3,4]⟩ (.node ⟨5,[168,322,1536,2052],[(4097,491,29640),(4112,492,44790)],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5]⟩ (.node ⟨5,[132,264,528,2080,4098],[(1025,627,44790),(1088,636,44790)],.direct 6 [0,1,2,3,3,4,1,4,1,5,5,2,0],.direct 6 [0,1,2,3,3,4,1,4,1,5,5,2,0]⟩ (.node ⟨6,[130,1028,2049,4112,8224,16448],[],.direct 5 [0,1,2,4,3,2,4,3,1,3,0,4,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,513,4352,16416],[(2052,1020,35060),(2056,1029,43680),(8200,1020,16990)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,2080,4112],[(1025,543,44790),(514,595,30750),(1032,603,44790),(1536,604,44790)],.direct 6 [0,3,1,2,5,2,4,2,3,5,4,1,0],.direct 6 [0,3,1,2,5,2,4,2,3,5,4,1,0]⟩ (.node ⟨6,[1104,130,2049,16896],[(36,858,13065),(260,863,44790),(40,848,22690),(264,870,31940),(8200,876,44790),(4128,878,44790),(8224,839,44790),(4352,875,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8320,16448],[(40,1127,20925),(264,1064,20925),(520,1119,20925),(48,1111,34095),(528,1127,8765),(768,1064,8765)],.direct 6 [0,1,2,3,4,4,3,1,2,0,2,3,4,5,0],.direct 6 [0,1,2,3,4,4,3,1,2,0,2,3,4,5,0]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,80,160],[(513,152,41850),(1025,144,44790),(258,145,44790)],.direct 6 [0,1,2,3,2,1,4,3,5,0,4],.direct 6 [0,1,2,3,2,1,4,3,5,0,4]⟩ (.node ⟨4,[336,1064],[(644,186,44790),(3,187,44790),(132,188,44790),(516,188,38280),(640,188,43640)],.direct 5 [0,0,3,1,2,2,3,1,1,2,3],.direct 4 [0,0,3,1,2,2,3,1,1,2,3]⟩ (.node ⟨5,[132,320,4112],[(1025,391,44790),(2049,432,44790),(34,441,44785),(514,452,30750),(40,442,29600),(1032,461,44790),(544,464,36145),(2080,465,44790),(1536,466,44790)],.direct 6 [0,5,1,3,3,4,1,2,3,5,0,4,2],.direct 6 [0,5,1,3,3,4,1,2,3,5,0,4,2]⟩ (.node ⟨5,[20,160,264,2049,4098],[(1088,630,44790),(1536,631,44790)],.direct 6 [0,2,1,3,4,2,5,3,4,2,5,1,0],.direct 6 [0,2,1,3,4,2,5,3,4,2,5,1,0]⟩ (.node ⟨6,[130,1028,2049,4352,8200,16896],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,6144,8193],[(264,1007,21565),(520,1008,44790),(768,1007,6855)],.direct 6 [3,2,0,5,1,1,2,4,0,5,0,3,1,4,2],.direct 6 [3,2,0,5,1,1,2,4,0,5,0,3,1,4,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1088,2049],[(34,568,29600),(514,547,38240),(4098,578,44790),(528,534,44790),(4112,583,44790),(544,563,44790)],.direct 6 [0,5,4,2,4,5,3,3,1,4,2,1,0],.direct 6 [0,5,4,2,4,5,3,3,1,4,2,1,0]⟩ (.node ⟨6,[1104,2180,16897,264],[(4098,804,33895),(8194,805,38305),(4128,805,44790),(8224,804,20925)],.direct 5 [0,4,1,3,2,1,3,2,4,2,0,3,4,0,1],.direct 6 [0,4,1,3,2,1,3,2,4,2,0,3,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8194,16448],[(36,1111,15975),(132,1079,13505),(48,1103,15975),(144,1066,21065),(528,1091,33885),(640,1112,13575)],.direct 6 [0,1,4,2,3,2,3,4,5,5,3,0,0,2,1],.direct 6 [0,1,4,2,3,2,3,4,5,5,3,0,0,2,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,258],[(1025,277,44790),(2049,284,44790),(4097,284,43710),(24,306,44720),(40,306,43640),(1032,309,44790),(528,306,44790),(4112,310,43710),(544,306,43710),(2080,310,44790),(1088,311,44790),(1536,309,44720)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.hitDisj [(1,5,[0,2,4,3,4,3,0,3,1,4,0,1,2]),(8,6,[0,3,4,0,2,5,3,1,2,5,0,4,1]),(16,6,[0,3,1,5,0,5,4,4,2,1,0,2,3]),(32,6,[0,1,3,5,5,0,4,2,4,1,0,3,2])]⟩ (.node ⟨5,[168,20,320,1536],[(2049,498,44790),(4097,503,29600),(4098,518,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,5,4],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,5,4]⟩ (.node ⟨5,[132,264,528,1088,2049,4098],[],.direct 6 [0,2,1,3,4,2,5,5,4,2,3,1,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,2056,8193],[(4128,1052,44790),(16416,1050,44790),(16896,1053,44790)],.direct 6 [2,4,3,5,0,3,1,0,4,0,2,1,4,5,3],.direct 6 [2,4,3,5,0,3,1,0,4,0,2,1,4,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,514,1088,2049],[],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨6,[1025,4098,8320,16388],[(40,908,5885),(72,932,4820),(264,909,5885),(520,917,29670),(2056,924,44790),(48,938,13530),(80,939,4820),(528,935,29670),(2112,940,44785),(768,941,29665)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,5,1,2,0,2,5,4,3,0]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,2049,4352,8200],[],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub18 : BTree Row := .node ⟨1,[24,257],[(130,24,44790),(68,24,38305)],.direct 6 [0,1,2,4,5,3,2,1,3],.direct 6 [0,1,2,4,5,3,2,1,3]⟩ (.node ⟨2,[12],[(513,35,44790),(18,36,44790),(66,37,38125),(258,37,38305),(48,37,44610),(144,37,44790),(288,38,44610),(192,38,44790)],.direct 5 [0,3,1,2,3,1,4,4,2,0],.direct 5 [0,3,1,2,3,1,4,4,2,0]⟩ (.node ⟨3,[160,258],[(513,90,44790),(1025,91,44790),(12,97,44790),(20,94,40770),(68,99,44760),(1032,108,44790),(80,105,41820),(528,110,44790),(1088,112,44790)],.direct 5 [1,0,3,3,2,0,4,3,2,1,4],.direct 5 [1,0,3,3,2,0,4,3,2,1,4]⟩ (.node ⟨3,[12,80,258,1025],[(160,165,44790),(640,165,41850)],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[168,272,1025],[(66,340,38305),(514,350,44790),(4098,357,43680),(68,350,43680),(516,340,36085),(2052,357,44790)],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3]⟩ (.node ⟨5,[168,20,66,1536,4097],[(2304,618,44790)],.direct 6 [0,2,4,1,1,2,4,3,1,2,0,5,3],.direct 6 [0,2,4,1,1,2,4,3,1,2,0,5,3]⟩ (.node ⟨6,[1104,130,2052,4128,8200,16385],[],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4098,16416],[(72,946,8525),(264,950,23720),(520,961,8585),(8200,927,44790),(80,973,35180),(144,964,41835),(528,974,8585),(640,924,8585),(8320,951,44790),(768,943,23720)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,0,5,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,528,4097],[(34,528,43710),(66,529,30750),(2080,530,44790),(1088,531,44790)],.direct 6 [0,5,2,3,1,3,5,3,4,2,0,4,1],.direct 6 [0,5,2,3,1,3,5,3,4,2,0,4,1]⟩ (.node ⟨6,[1104,16420],[(6145,649,42270),(8322,649,13800),(4354,650,44790),(776,649,25860),(513,651,25800),(2049,652,44790),(4097,653,23965),(8193,651,18040),(130,653,44790),(258,654,44790),(4098,654,25800),(8194,653,37820),(264,653,21565),(520,652,25800),(2056,651,44790),(8200,651,39430),(640,651,23965),(2176,651,21565),(8320,652,6855),(768,653,6855),(4352,654,6855),(6144,653,10545)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.split 0 (.hitDisj [(6145,4,[0,2,0,3,1,3,2,1,0,1,0,0,0,3,2])]) (.hitDisj [(1,6,[0,4,0,3,2,2,3,4,5,1,0,3,5,4,1]),(2,6,[5,0,1,4,2,3,0,2,1,2,1,4,5,3,0]),(8,6,[3,4,2,0,0,0,1,4,5,3,2,1,5,4,3]),(128,6,[4,5,0,3,1,3,2,0,5,1,0,4,4,3,2])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,2056,4128],[(513,1027,27145),(8193,1052,44790),(16385,1027,44790),(16896,1061,44790)],.direct 6 [4,1,2,3,0,0,1,5,3,3,2,4,4,5,1],.direct 6 [4,1,2,3,0,0,1,5,3,3,2,4,4,5,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,132,320],[(3,210,44790),(528,212,44790)],.direct 5 [0,0,3,1,2,2,3,1,1,2,3],.direct 4 [0,0,3,1,2,2,3,1,1,2,3]⟩ (.node ⟨5,[132,1032,4098],[(2049,426,44790),(272,449,44790),(528,465,30745),(544,482,44790),(2080,485,44790),(320,455,44790),(2304,478,44790)],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨5,[132,264,1088,2049,4098],[(528,625,44790),(544,633,44790)],.direct 6 [0,2,1,3,5,4,2,4,2,5,3,1,0],.direct 6 [0,2,1,3,5,4,2,4,2,5,3,1,0]⟩ (.node ⟨6,[130,1028,2112,4112,8200,16896],[],.direct 6 [4,0,1,2,3,5,0,1,2,2,3,1,4,5,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,8224,16388],[(264,1017,4385),(520,1018,4385),(768,1019,44790),(4352,1020,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1536,2080],[(4097,565,43705),(66,587,43670),(4098,592,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4]⟩ (.node ⟨6,[1104,130,260,16385],[(40,840,16390),(520,841,27145),(2056,842,16390),(8200,843,16990),(4128,844,44790),(8224,845,4385),(6144,846,16390)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,5,2,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8224,16386],[(132,1088,21150),(260,1115,42130),(640,1115,5600),(768,1119,7065)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,34,80],[(513,137,44790),(1025,133,44790),(640,152,44790)],.direct 6 [1,0,3,4,3,2,2,5,0,1,4],.direct 6 [1,0,3,4,3,2,2,5,0,1,4]⟩ (.node ⟨3,[12,160,528,1088],[(258,172,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨5,[132,544,2049],[(66,410,43645),(258,420,43710),(4098,427,29665),(24,408,38310),(264,417,44790),(1032,435,44790),(272,417,29665),(4112,435,29665),(320,420,36145),(1088,427,44790)],.direct 6 [0,3,5,4,4,1,5,2,4,3,0,1,2],.direct 6 [0,3,5,4,4,1,5,2,4,3,0,1,2]⟩ (.node ⟨5,[132,258,1025,2080,4112],[],.direct 6 [0,2,3,4,3,4,1,4,5,3,1,0,2],.direct 6 [0,2,3,4,3,4,1,4,5,3,1,0,2]⟩ (.node ⟨6,[1104,130,260,520,6144,16416],[],.direct 6 [4,1,2,3,0,3,1,0,5,0,2,4,5,3,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,2180,16897,258,8224],[],.direct 6 [0,3,1,4,2,4,3,2,1,2,1,0,0,5,3],.direct 6 [0,3,1,4,2,4,3,2,1,2,1,0,0,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1032,4097],[(34,560,43710),(66,567,43670),(514,569,30750),(544,552,29665),(2080,564,44790)],.direct 6 [0,4,2,3,1,4,5,5,3,4,0,2,1],.direct 6 [0,4,2,3,1,4,5,5,3,4,0,2,1]⟩ (.node ⟨6,[1025,2056,4098],[(36,762,11470),(132,751,13640),(260,772,7460),(16388,762,44790),(48,751,23720),(80,772,35180),(144,762,39190),(528,762,27150),(8224,772,11765),(16416,762,23720),(16448,772,34095),(640,762,13640),(8320,772,2945),(768,772,15195),(16896,751,44790)],.direct 5 [0,1,3,2,4,2,1,4,3,4,3,0,0,2,1],.hitDisj [(4,6,[1,2,0,3,5,3,5,2,0,4,0,1,1,2,4]),(16,6,[1,2,0,3,0,3,2,5,0,4,0,1,1,5,4]),(32,6,[1,2,3,0,4,0,2,4,5,5,3,1,1,0,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8320,16896],[(66,1070,29965),(258,1081,38310),(72,1094,13415),(264,1068,13415),(80,1077,38125)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,320,528,1032],[],.direct 6 [0,1,2,3,4,5,4,3,3,2,5],.direct 6 [0,1,2,3,4,5,4,3,3,2,5]⟩ (.node ⟨5,[168,272,1088,2049],[(514,506,38305),(4098,509,44790),(516,511,36085)],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3]⟩ (.node ⟨5,[132,264,1088,2080,4112],[(514,638,44790)],.direct 6 [0,3,1,2,5,4,3,4,3,5,2,1,0],.direct 6 [0,3,1,2,5,4,3,4,3,5,2,1,0]⟩ (.node ⟨6,[130,1040,2112,4097,8224,16388],[],.direct 5 [0,1,2,4,3,3,1,2,4,4,0,2,3,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,8200,16388],[(4128,1044,44790),(768,1045,44790),(4352,1032,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1032,4098],[(2049,579,44790),(272,590,29665),(320,598,36145),(2304,613,44790)],.direct 6 [0,1,2,3,4,3,5,3,5,1,0,2,4],.direct 6 [0,1,2,3,4,3,5,3,5,1,0,2,4]⟩ (.node ⟨6,[1104,130,2056,16388],[(513,845,15970),(4097,877,44790),(8193,889,15970),(4128,889,44790),(8224,887,15135),(768,890,44790),(4352,845,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8320,16448],[(36,1123,39625),(48,1131,38305),(528,1123,6355)],.direct 6 [0,4,3,1,2,5,1,2,3,2,3,0,0,5,4],.direct 6 [0,4,3,1,2,5,1,2,3,2,3,0,0,5,4]⟩ (.leaf) (.leaf)))))) (.node ⟨2,[12,18,192,288,513],[],.direct 6 [0,2,3,4,5,3,2,5,4,1],.direct 6 [0,2,3,4,5,3,2,5,4,1]⟩ (.node ⟨3,[140,258,528],[(1025,127,44790),(96,129,40740),(1088,128,44790)],.direct 5 [1,0,2,3,2,0,2,4,3,4,1],.direct 5 [1,0,2,3,2,0,2,4,3,4,1]⟩ (.node ⟨3,[12,258,528,1088],[(160,172,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[168,1088,4112],[(2049,356,38305),(258,374,43680),(514,377,38305),(516,374,36085),(2052,381,38305),(2304,381,30710)],.direct 6 [0,4,5,1,1,2,4,3,1,5,0,2,3],.direct 6 [0,4,5,1,1,2,4,3,1,5,0,2,3]⟩ (.node ⟨5,[132,264,528,2080,4097],[(66,620,30750),(1088,621,44790)],.direct 6 [0,5,2,3,1,3,5,3,4,2,0,4,1],.direct 6 [0,5,2,3,1,3,5,3,4,2,0,4,1]⟩ (.node ⟨6,[1104,130,260,2049,4128,16896],[],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8194,16896],[(40,979,1895),(72,987,28700),(264,986,11200),(48,917,1895),(80,962,35180),(144,976,35390),(4112,988,44790),(4128,955,44790),(4352,923,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,5,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1025,2304,4098],[(24,554,43640),(40,555,29630),(528,555,30745),(544,554,44790)],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4]⟩ (.node ⟨6,[1104,130,260],[(513,706,27145),(2049,713,44790),(4097,713,27145),(8193,722,44790),(16385,706,44790),(40,730,40740),(520,726,27145),(2056,731,44790),(8200,732,31520),(4128,731,27145),(8224,732,15135),(16416,726,44790),(16896,733,44790),(6144,734,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.hitDisj [(1,6,[0,2,3,4,1,5,2,1,0,1,0,3,5,4,2]),(8,6,[4,0,3,0,1,1,0,3,2,5,2,3,1,4,5]),(32,6,[4,2,1,3,0,0,2,1,3,5,4,1,0,4,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4352,8200,16386],[(513,1081,14835),(48,1063,33500),(144,1075,31655),(528,1071,33500),(640,1083,14835)],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,3,132,320],[(528,223,44790)],.direct 5 [0,1,4,2,3,3,4,2,2,3,4],.direct 5 [0,1,4,2,3,3,4,2,2,3,4]⟩ (.node ⟨5,[168,20,66,1025],[(2304,493,44790)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[132,264,528,1088,4098],[(2049,625,44790),(2080,636,44790)],.direct 6 [0,1,2,3,2,1,4,4,5,1,3,5,0],.direct 6 [0,1,2,3,2,1,4,4,5,1,3,5,0]⟩ (.node ⟨6,[130,1040,2052,4097,8224,16448],[],.direct 5 [0,1,2,4,3,2,4,3,1,3,0,4,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,8200,16385],[(4128,1026,44790),(768,1033,27145),(4352,1017,44790)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1536,4112],[(2049,576,44790),(34,588,44785),(40,587,29600),(2080,604,44790)],.direct 6 [0,4,1,3,3,4,1,2,3,4,0,5,2],.direct 6 [0,4,1,3,3,4,1,2,3,4,0,5,2]⟩ (.node ⟨6,[1104,130,260,8193],[(40,879,40740),(520,880,44790),(2056,881,44790),(4128,881,27145),(16416,880,27145),(16896,882,44790),(6144,883,44790)],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4112,8200,16416],[(513,1127,13625),(66,1127,14055),(258,1126,5600),(768,1126,5815)],.direct 6 [4,3,0,1,2,1,5,2,3,2,4,5,3,4,0],.direct 6 [4,3,0,1,2,1,5,2,3,2,4,5,3,4,0]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,272,1088],[(513,153,44790),(34,153,41850),(160,161,44790),(640,161,41850)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨4,[1064,3],[(68,189,36085),(132,190,44790),(516,190,36085),(80,190,43705),(272,190,29640),(528,189,43705),(320,190,38240),(384,189,44790),(640,190,30710)],.direct 5 [0,1,4,2,3,3,4,2,2,3,4],.hitDisj [(4,5,[0,1,0,3,4,4,2,3,3,4,2]),(16,5,[0,1,4,3,0,2,4,3,3,2,4]),(64,5,[0,1,2,3,4,4,0,3,3,4,2]),(128,5,[0,1,4,2,3,3,4,0,2,3,4])]⟩ (.node ⟨5,[132,258,528],[(1025,394,44790),(2049,392,44790),(4097,420,44790),(40,459,36150),(1032,464,44790),(2080,462,44790),(1088,456,44790)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨5,[132,272,1032,2049,4098],[(544,632,29665)],.direct 6 [0,2,1,3,4,3,2,3,2,5,0,1,4],.direct 6 [0,2,1,3,4,3,2,3,2,5,0,1,4]⟩ (.node ⟨6,[130,1028,2056,4097,8224,16448],[],.direct 6 [0,1,2,3,4,3,4,2,1,5,0,2,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2176,4352,8200],[(513,1012,10545)],.direct 5 [4,3,0,2,1,1,2,3,0,4,0,2,1,3,4],.direct 5 [4,3,0,2,1,1,2,3,0,4,0,2,1,3,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2049,4112],[(34,565,44750),(66,555,43640),(258,573,44790),(514,550,30750),(544,584,44790),(320,582,44790)],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3]⟩ (.node ⟨6,[1104,4354,16420,2049],[(520,806,21565),(8200,807,44790),(640,807,21565),(8320,806,44790)],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0],.direct 6 [3,0,1,4,2,2,0,1,4,4,3,1,2,5,0]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8224,16386],[(72,1080,19595),(264,1113,29630),(520,1096,42130),(640,1078,24490),(768,1092,24490)],.direct 5 [0,1,2,4,3,2,3,1,4,4,3,0,0,1,2],.direct 5 [0,1,2,4,3,2,3,1,4,4,3,0,0,1,2]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,264],[(1025,278,44790),(2049,287,44790),(4097,278,29600),(34,297,29600),(66,301,29600),(514,312,44790),(4098,313,29600),(528,301,44790),(4112,314,29600),(544,297,44790),(2080,315,44790),(1088,314,44790),(1536,313,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.hitDisj [(1,5,[0,3,1,4,2,4,3,4,3,0,0,1,2]),(2,5,[0,0,2,3,2,3,4,3,1,2,4,1,0]),(16,5,[0,3,1,2,0,2,3,2,3,4,4,1,0]),(32,5,[0,2,3,1,3,0,2,4,2,3,1,0,4])]⟩ (.node ⟨5,[168,20,1088,4098],[(2049,499,44790),(2304,519,44790)],.direct 6 [0,2,3,1,5,2,3,3,4,2,1,4,0],.direct 6 [0,2,3,1,5,2,3,3,4,2,1,4,0]⟩ (.node ⟨5,[132,264,514,1025,2080,4112],[],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,8193,16896],[(40,1049,13065),(2056,1053,44790),(4128,1053,27145),(6144,1049,44790)],.direct 6 [2,1,3,5,0,5,1,0,4,0,2,3,4,5,1],.direct 6 [2,1,3,5,0,5,1,0,4,0,2,3,4,5,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,320,1536,2049],[(4098,615,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,4,0,2,5],.direct 6 [0,4,3,1,1,2,3,3,1,4,0,2,5]⟩ (.node ⟨6,[1025,4098,8200,16448],[(36,914,12760),(132,933,12760),(260,914,4805),(2052,928,44790),(48,911,21065),(144,925,21065),(528,942,29670),(640,925,29665),(2176,943,44785),(768,911,29665)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.direct 6 [0,1,3,2,4,5,2,4,3,4,3,0,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,513,6144,8200],[],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub19 : BTree Row := .node ⟨1,[130,288],[(68,25,44790),(24,27,44790),(72,28,38305)],.direct 5 [1,0,2,4,3,4,2,3,1],.direct 5 [1,0,2,4,3,4,2,3,1]⟩ (.node ⟨2,[12,513],[(18,39,44790),(66,40,38125),(258,40,38305),(48,40,44610),(144,40,44790),(288,41,44610),(192,41,44790)],.direct 6 [0,4,2,3,4,2,5,5,3,1],.direct 6 [0,4,2,3,4,2,5,5,3,1]⟩ (.node ⟨3,[12,80],[(513,98,41850),(1025,92,44790),(34,98,44790),(258,92,41850),(160,113,44790),(640,113,41850)],.direct 6 [0,1,2,3,2,4,4,3,1,0,5],.direct 6 [0,1,2,3,2,4,4,3,1,0,5]⟩ (.node ⟨3,[12,258,528,1025],[(96,166,44790),(160,167,44790)],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[168,20,4097],[(66,361,44790),(258,339,43680),(514,353,44790),(320,348,29600),(1088,362,44790),(2304,360,44790),(1536,358,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3]⟩ (.node ⟨5,[168,20,1088,2304,4097],[(514,617,44790)],.direct 6 [0,5,4,1,1,2,4,3,1,5,0,2,3],.direct 6 [0,5,4,1,1,2,4,3,1,5,0,2,3]⟩ (.node ⟨6,[1104,130,260,2056,4128,16385],[],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,5,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,4098,8320,16448],[(36,975,15000),(260,976,11265),(2052,977,44790),(40,978,13530),(264,908,13425),(520,979,29670),(2056,980,44790),(48,945,15000),(528,981,29670),(768,982,29665)],.direct 6 [0,1,4,3,2,3,2,1,5,5,2,0,0,3,4],.direct 6 [0,1,4,3,2,3,2,1,5,5,2,0,0,3,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1025,4098],[(24,532,44760),(40,533,29600),(528,534,36145),(544,535,36145),(2080,536,44790)],.direct 6 [0,2,3,5,3,5,1,4,2,3,1,0,4],.direct 6 [0,2,3,5,3,5,1,4,2,3,1,0,4]⟩ (.node ⟨6,[1104,130],[(513,655,27145),(2049,656,44790),(4097,656,27145),(8193,657,44790),(16385,655,44790),(36,656,30685),(260,658,44790),(2052,659,44790),(16388,660,44790),(40,661,40740),(264,656,31940),(520,662,27145),(2056,663,44790),(8200,659,31520),(4128,663,27145),(8224,659,15135),(16416,662,44790),(768,660,27145),(4352,659,27145),(16896,664,44790),(6144,665,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.split 0 (.hitDisj [(16897,5,[0,1,2,3,0,3,1,0,2,0,2,4,4,3,0])]) (.hitDisj [(1,6,[0,2,5,4,1,4,2,1,0,1,0,3,3,4,5]),(4,6,[4,2,0,3,1,3,2,1,0,5,0,4,4,3,5]),(8,6,[2,0,5,0,1,1,0,3,4,4,2,3,1,2,5]),(32,6,[4,1,2,3,0,0,1,0,5,5,2,4,4,3,1])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,2056,16896],[(4097,1042,27145),(8193,1053,44790),(4128,1061,44790),(8224,1042,13065)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,1088],[(40,213,2975),(264,214,44790),(48,215,30680),(272,213,29665),(528,213,30720),(544,213,17050)],.direct 6 [0,1,2,3,4,5,4,3,3,5,2],.direct 6 [0,1,2,3,4,5,4,3,3,5,2]⟩ (.node ⟨5,[20,136,320],[(1025,408,44790),(2049,408,38280),(4097,408,29600),(34,459,38280),(514,459,44790),(4098,481,29600),(544,459,43705),(2080,481,38280),(1536,481,44790)],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3]⟩ (.node ⟨5,[132,544,1032,2049,4098],[(272,632,29665),(320,635,36145)],.direct 6 [0,2,1,3,4,3,5,3,5,2,0,1,4],.direct 6 [0,2,1,3,4,3,5,3,5,2,0,1,4]⟩ (.node ⟨6,[130,1025,2112,4112,8200,16896],[],.direct 6 [0,1,4,2,3,2,1,3,4,3,4,0,0,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4352,16416],[(520,1017,8415),(8200,1021,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,528,4098],[(1025,548,44790),(2049,541,44790),(2080,593,44790),(1088,594,44790)],.direct 6 [0,1,2,3,2,3,1,3,1,4,4,5,0],.direct 6 [0,1,2,3,2,3,1,3,1,4,4,5,0]⟩ (.node ⟨6,[1104,130,2052,16385],[(40,847,16390),(264,848,44790),(520,849,27145),(8200,850,44790),(4128,846,44790),(8224,851,4385),(768,852,27145),(4352,834,2285)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 6 [2,1,3,4,0,5,1,0,3,0,2,4,5,2,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8200,16448],[(130,1119,44790),(258,1086,38310),(640,1086,24245),(768,1087,37665)],.direct 5 [0,4,1,2,3,1,3,4,2,2,3,0,0,4,1],.direct 5 [0,4,1,2,3,1,3,4,2,2,3,0,0,4,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,34,272],[(513,138,44790),(1025,136,41850),(1088,153,41850),(640,154,41850)],.direct 5 [1,0,3,4,3,2,3,2,0,1,4],.direct 5 [1,0,3,4,3,2,3,2,0,1,4]⟩ (.node ⟨3,[160,264,528,1088],[],.direct 6 [0,1,4,2,3,1,4,5,3,0,2],.direct 6 [0,1,4,2,3,1,4,5,3,0,2]⟩ (.node ⟨5,[132,1088,2049],[(34,416,44750),(258,423,44790),(514,399,30750),(4098,429,44790),(24,403,30710),(40,428,29630),(264,433,44790),(272,418,43705),(528,387,30745),(4112,436,44790),(544,427,44790)],.direct 6 [0,4,1,3,5,4,2,2,5,4,3,1,0],.direct 6 [0,4,1,3,5,4,2,2,5,4,3,1,0]⟩ (.node ⟨5,[132,264,514,1025,2080],[(4112,626,44790)],.direct 6 [0,2,3,4,5,4,2,4,2,1,1,3,0],.direct 6 [0,2,3,4,5,4,2,4,2,1,1,3,0]⟩ (.node ⟨6,[1104,130,2056,4128,8193,16896],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,2180,16897,258,8200],[(4128,1000,44790)],.direct 6 [0,3,1,4,2,1,3,2,5,2,0,4,5,0,1],.direct 6 [0,3,1,4,2,1,3,2,5,2,0,4,5,0,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,1536,2049],[(34,560,44720),(66,540,43670),(4098,565,44790),(40,566,44760)],.direct 6 [0,4,1,5,2,5,4,3,4,2,0,1,3],.direct 6 [0,4,1,5,2,5,4,3,4,2,0,1,3]⟩ (.node ⟨6,[1025,2056,8224],[(66,748,11765),(130,785,6795),(258,752,4205),(4098,772,11765),(16386,786,4205),(132,757,28705),(260,776,19860),(16388,783,42270),(80,788,39230),(144,780,6855),(528,753,27150),(4112,789,27150),(16448,776,42265),(640,760,14415),(768,771,27150),(4352,775,15975),(16896,748,44790)],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4],.hitDisj [(2,6,[0,0,1,3,5,1,2,4,3,3,2,4,5,0,1]),(4,6,[2,3,0,0,5,0,5,3,1,4,1,2,2,3,4]),(16,6,[2,5,3,0,0,0,1,3,4,2,1,3,4,5,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8200,16896],[(48,1071,1930),(80,1096,20490),(144,1071,13415)],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168],[(322,231,44790),(532,231,30750),(1025,232,44790),(2049,232,38305),(4097,232,36085),(66,233,38305),(258,233,43680),(514,234,38305),(4098,235,36085),(20,233,44790),(68,234,36085),(516,233,36085),(2052,235,38305),(272,234,44790),(528,233,30710),(4112,235,29600),(320,233,29600),(1088,235,44790),(2304,235,30710),(1536,235,43680)],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3],.hitDisj [(1025,5,[0,3,4,0,0,1,4,2,0,3,0,1,2]),(66,5,[2,0,4,3,3,0,0,1,3,0,2,4,1]),(516,5,[2,4,0,3,3,0,1,1,3,0,2,0,4]),(4112,5,[0,3,2,1,0,3,4,2,1,3,4,0,0]),(2304,5,[0,2,3,1,1,2,3,3,0,4,4,0,0])]⟩ (.node ⟨5,[168,272,1088,4097],[(514,507,44790),(516,502,36085),(2052,510,44790)],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3]⟩ (.node ⟨5,[132,544,1088,2304,4098],[(24,639,38310)],.direct 6 [0,1,2,5,4,5,1,3,1,4,0,2,3],.direct 6 [0,1,2,5,4,5,1,3,1,4,0,2,3]⟩ (.node ⟨6,[130,1088,2049,4112,8200,16388],[],.direct 6 [0,1,2,3,4,4,3,2,1,5,0,2,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4128,16388],[(264,1037,31940),(520,1043,22690),(8200,1044,44790),(768,1046,44790)],.direct 6 [2,1,3,4,0,4,1,3,5,5,2,3,0,2,1],.direct 6 [2,1,3,4,0,4,1,3,5,5,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2304,4112],[(34,592,43640),(66,600,43640),(514,608,30750),(544,614,44790)],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3]⟩ (.node ⟨6,[1104,130,768,16388],[(2049,868,44790),(4097,868,27145),(8193,890,32540),(40,900,14715),(2056,890,44790),(8200,900,44790),(4128,890,27145),(8224,900,27145),(6144,868,14715)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8194,16448],[(40,1132,44785),(520,1091,3645),(48,1091,32525),(144,1127,37890),(528,1133,33885),(640,1127,12560)],.direct 6 [0,1,2,3,4,3,4,5,2,5,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,4,5,2,5,2,0,0,3,1]⟩ (.leaf) (.leaf)))))) (.node ⟨2,[12,48,192,258,513],[],.direct 6 [0,2,3,4,2,5,4,3,5,1],.direct 6 [0,2,3,4,2,5,4,3,5,1]⟩ (.node ⟨3,[140,272,1088],[(513,129,44790),(34,129,41850)],.direct 5 [0,1,2,3,2,4,2,4,1,0,3],.direct 5 [0,1,2,3,2,4,2,4,1,0,3]⟩ (.node ⟨3,[12,160,258,1088],[(513,169,44790),(528,172,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[132,272,1025],[(34,382,43710),(66,383,43670),(514,384,30750),(4098,385,43705),(40,383,44760),(544,384,29665),(2080,385,44790)],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3]⟩ (.node ⟨5,[132,264,528,1088,4097],[(34,619,43710),(2080,621,44790)],.direct 6 [0,4,2,3,1,5,4,5,4,2,3,0,1],.direct 6 [0,4,2,3,1,5,4,5,4,2,3,0,1]⟩ (.node ⟨6,[1104,130,264,6144,8193,16388],[],.direct 6 [2,1,3,4,0,4,1,0,5,0,2,3,5,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1028,2056,4112,16896],[(8193,931,20490),(66,931,42920),(130,957,16390),(258,931,5050),(8194,992,44790),(8224,931,35435),(8320,957,39860)],.direct 5 [3,4,0,1,2,0,2,4,1,1,2,3,3,4,0],.direct 6 [3,4,0,1,2,0,2,4,5,1,2,3,3,4,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1025,4098],[(24,556,43645),(264,549,44790),(272,526,29665),(320,535,36145),(2304,554,44790)],.direct 6 [0,2,3,1,3,2,5,4,5,3,1,0,4],.direct 6 [0,2,3,1,3,2,5,4,5,3,1,0,4]⟩ (.node ⟨6,[1104,130,2052],[(513,705,35060),(4097,720,27145),(8193,723,44790),(16385,707,44790),(40,735,35060),(264,721,31940),(520,709,27145),(8200,736,31520),(4128,732,44790),(8224,720,4385),(16416,736,44790),(768,711,27145),(4352,737,44790),(16896,717,22270)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.hitDisj [(1,6,[0,3,0,5,1,4,2,1,0,1,0,2,3,5,4]),(8,6,[4,3,2,0,1,1,0,5,2,4,2,0,1,5,3]),(32,6,[4,3,1,2,0,0,2,0,1,5,1,2,4,3,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8320,16896],[(40,1066,27150),(72,1069,26970),(264,1063,44370),(48,1077,24490),(80,1080,24490)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,68,384,528],[(3,222,44790)],.direct 5 [0,0,3,1,4,2,4,1,4,2,3],.direct 5 [0,0,3,1,4,2,4,1,4,2,3]⟩ (.node ⟨5,[168,20,258,2049],[(1088,494,44790),(1536,495,43680)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[132,264,528,1088,2080],[(4097,621,44790),(4098,636,44790)],.direct 6 [0,5,1,2,4,2,5,2,3,1,0,3,4],.direct 6 [0,5,1,2,4,2,5,2,3,1,0,3,4]⟩ (.node ⟨6,[130,1040,2052,4097,8224,16896],[],.direct 5 [0,1,2,4,3,2,4,3,1,3,0,4,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4352,16388],[(40,1031,22690),(520,1018,2285),(8200,1032,44790),(8224,1020,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1536,2080],[(4097,555,44790),(4098,600,44790),(24,601,38310),(4112,604,44790)],.direct 6 [0,2,1,5,5,2,1,4,3,2,0,3,4],.direct 6 [0,2,1,5,5,2,1,4,3,2,0,3,4]⟩ (.node ⟨6,[1104,130,2052,8193],[(40,884,22270),(264,878,31940),(520,841,28615),(4128,885,44790),(16416,886,22270),(768,855,35060),(4352,887,44790),(16896,873,22270)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [2,4,3,1,0,3,1,0,5,0,2,1,5,4,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8320,16386],[(36,1091,5595),(48,1124,5595),(80,1126,31445),(528,1119,5805)],.direct 6 [0,1,4,2,3,4,3,1,2,2,3,0,0,5,4],.direct 6 [0,1,4,2,3,4,3,1,2,2,3,0,0,5,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,528,1088],[(34,155,44790),(258,146,44790),(160,162,44790)],.direct 5 [0,1,2,3,2,4,2,4,1,0,3],.direct 5 [0,1,2,3,2,4,2,4,1,0,3]⟩ (.node ⟨4,[1064,384],[(3,189,44790),(68,191,29640),(516,192,36085),(80,192,43705),(528,191,44790)],.direct 5 [0,0,3,1,2,2,3,1,4,2,3],.direct 5 [0,0,3,1,2,2,4,1,4,2,3]⟩ (.node ⟨5,[132,320,2080],[(1025,393,44790),(4097,404,44790),(514,453,30750),(4098,457,44790),(24,460,38310),(1032,463,44790),(528,451,36145),(4112,465,44790),(1536,467,44790)],.direct 6 [0,3,1,2,5,2,1,2,3,4,4,0,5],.direct 6 [0,3,1,2,5,2,1,2,3,4,4,0,5]⟩ (.node ⟨5,[132,264,544,1088,2049],[(4098,633,44790),(4112,632,44790)],.direct 6 [0,5,4,2,4,1,3,3,5,4,2,1,0],.direct 6 [0,5,4,2,4,1,3,3,5,4,2,1,0]⟩ (.node ⟨6,[130,1040,2052,4128,8200,16385],[],.direct 5 [0,1,2,3,4,2,3,4,1,4,0,3,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2056,4098,8193],[(640,1012,25800),(768,1011,4805)],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1032,2049],[(66,557,43645),(258,570,43710),(4098,579,44790),(272,568,29665),(4112,584,44790),(320,571,36145)],.direct 6 [0,4,1,2,5,2,4,2,4,3,3,1,0],.direct 6 [0,4,1,2,5,2,4,2,4,3,3,1,0]⟩ (.node ⟨6,[1104,16420,2176,8193],[(258,808,10545),(4098,809,44790),(264,810,21565),(520,811,21565),(768,810,6855),(4352,808,44790)],.direct 5 [3,4,0,2,1,1,2,4,0,3,0,2,1,4,3],.direct 6 [3,4,0,2,1,1,2,4,0,3,0,2,5,4,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8320,16386],[(72,1074,44605),(264,1104,4210),(520,1113,4210),(80,1076,38125),(528,1112,22410),(768,1110,11415)],.direct 6 [0,1,2,3,4,5,3,1,2,0,2,3,4,5,0],.direct 6 [0,1,2,3,4,5,3,1,2,0,2,3,4,5,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,2304],[(1025,279,44790),(4097,285,43640),(34,298,44750),(66,302,43640),(514,313,30750),(4098,316,44790),(24,317,30710),(40,307,29630),(1032,318,44790),(528,308,30745),(4112,319,43640),(544,320,44790),(1088,321,44790),(1536,322,43640)],.direct 6 [0,4,1,3,3,4,5,2,3,4,0,1,2],.hitDisj [(1,5,[0,4,0,3,3,4,1,2,3,4,1,0,2]),(2,6,[0,0,2,5,5,3,1,3,1,4,4,2,0]),(8,5,[0,2,3,0,3,4,2,1,2,3,0,4,1]),(16,5,[0,2,1,3,0,3,2,3,2,4,4,1,0])]⟩ (.node ⟨5,[168,20,2304,4098],[(1025,504,44790),(1088,519,44790),(1536,520,44790)],.direct 6 [0,2,4,1,1,2,4,3,1,2,5,0,3],.direct 6 [0,2,4,1,1,2,4,3,1,2,5,0,3]⟩ (.node ⟨5,[132,264,528,1025,2080,4098],[],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,6144,8193],[(40,1049,10545),(520,1051,44790),(16416,1051,27145),(16896,1049,44790)],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,1088,2049,4098],[],.direct 6 [0,4,3,1,5,2,3,3,4,5,1,2,0],.direct 6 [0,4,3,1,5,2,3,3,4,5,1,2,0]⟩ (.node ⟨6,[1025,2052,4112,8224],[(66,944,25720),(130,945,17050),(258,930,31460),(16386,946,44790),(72,912,24460),(264,947,31460),(520,935,27150),(16448,948,44790),(640,911,27150),(768,920,40840),(16896,934,44790)],.direct 5 [0,3,1,4,2,1,2,3,4,4,2,0,0,3,1],.direct 6 [0,3,1,4,2,2,4,3,1,5,1,0,0,3,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,2056,4352,8193],[],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub20 : BTree Row := .node ⟨1,[24,288],[(130,27,44790),(68,27,38305)],.direct 5 [0,1,2,3,4,3,2,1,0],.direct 5 [0,1,2,3,4,3,2,1,0]⟩ (.node ⟨2,[12,18],[(513,39,44790),(288,42,38310),(192,42,44790)],.direct 5 [0,1,2,3,4,2,1,4,3,0],.direct 5 [0,1,2,3,4,2,1,4,3,0]⟩ (.node ⟨3,[12,1088],[(513,99,41850),(34,101,41850),(258,93,44790),(272,114,44790),(528,115,44790),(160,116,44790),(640,117,41850)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨3,[12,160,258,1025],[(80,165,44790),(528,167,44790)],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[168,1025,2304],[(66,344,38305),(514,355,30710),(4098,359,43680),(20,349,44790),(68,351,36085),(516,341,36085),(528,362,30710),(4112,363,44790)],.direct 6 [0,4,3,1,5,2,3,3,4,5,1,2,0],.direct 6 [0,4,3,1,5,2,3,3,4,5,1,2,0]⟩ (.node ⟨5,[168,20,66,1536,2304],[(4097,618,44790)],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5]⟩ (.node ⟨6,[1104,130,2056,4352,8193,16388],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8224,16896],[(66,910,2265),(130,980,22195),(258,924,1895),(4098,954,44790),(72,983,2265),(264,984,35400),(80,958,2265),(144,983,22195),(4112,934,44790),(4352,960,27145)],.direct 5 [0,2,1,3,4,1,4,2,3,3,4,0,0,2,1],.direct 6 [0,2,1,3,4,3,5,2,1,4,1,0,0,2,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,544,1025],[(66,528,38280),(258,523,44790),(4098,532,44790),(320,537,43705),(2304,538,44790)],.direct 6 [0,4,2,5,3,4,2,2,5,1,1,0,3],.direct 6 [0,4,2,5,3,4,2,2,5,1,1,0,3]⟩ (.node ⟨6,[1104,16386],[(513,657,43680),(2049,663,22690),(4097,658,41160),(8193,666,31940),(36,657,43260),(132,658,40740),(260,666,36110),(2052,663,22270),(40,663,42270),(264,663,31940),(520,663,41850),(2056,667,44790),(8200,663,31520),(4128,666,41850),(8224,658,15135),(640,666,42270),(2176,663,5915),(8320,657,8835),(768,658,14715),(4352,657,8415),(6144,663,5495)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.split 0 (.hitDisj [(6145,5,[0,1,2,4,0,3,1,0,2,0,2,0,0,4,3])]) (.hitDisj [(1,6,[0,3,5,4,1,5,2,1,3,1,0,4,3,0,2]),(4,6,[5,3,0,4,1,1,2,3,0,5,0,4,1,3,2]),(8,6,[3,0,2,0,1,4,0,5,2,1,2,3,3,5,4]),(32,6,[5,3,2,4,0,0,1,0,2,0,2,5,3,4,1])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,768,8200,16388],[(2049,1045,44790),(4097,1019,27145),(4128,1054,27145),(6144,1019,14715)],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,5,5,4,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,5,5,4,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,1032],[(48,215,30685),(80,216,43680),(272,216,44790),(528,215,29665),(544,214,36080),(320,217,44790)],.direct 5 [0,1,2,3,4,4,2,3,3,4,2],.direct 5 [0,1,2,3,4,4,2,3,3,4,2]⟩ (.node ⟨5,[132,544,1032],[(2049,435,44790),(4097,409,29665),(66,460,43645),(258,464,43710),(4098,482,44790),(272,445,29665),(4112,487,44790),(320,462,36145),(2304,484,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,4,0,1,5],.direct 6 [0,3,1,2,4,2,3,2,3,4,0,1,5]⟩ (.node ⟨5,[132,320,1032,2049,4098],[(528,621,36145),(544,635,36145)],.direct 6 [0,2,1,3,3,5,2,4,3,5,0,1,4],.direct 6 [0,2,1,3,3,5,2,4,3,5,0,1,4]⟩ (.node ⟨6,[130,1028,2112,4112,8224,16896],[],.direct 6 [3,0,1,4,2,2,0,1,4,4,3,1,5,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,513,16388],[(4128,1016,30265),(8224,1022,18040),(6144,1018,30265)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,528,2080],[(1025,551,44790),(4097,530,44790),(66,586,30750),(4098,593,44790),(1088,595,44790)],.direct 6 [0,4,1,2,3,2,5,2,3,1,5,0,4],.direct 6 [0,4,1,2,3,2,5,2,3,1,5,0,4]⟩ (.node ⟨6,[1104,130,264,16385],[(36,837,43260),(2052,848,44790),(4128,840,44790),(8224,853,44790),(6144,847,44790)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 6 [2,3,4,1,0,4,1,0,3,0,2,1,3,5,4]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4128,8194,16448],[(513,1113,2050),(144,1078,41625),(528,1089,41625),(640,1085,15140),(768,1083,13575)],.direct 5 [4,0,1,2,3,2,3,1,0,4,3,1,0,2,4],.direct 5 [4,0,1,2,3,2,3,1,0,4,3,1,0,2,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,34,528],[(1025,134,44790),(1088,155,44790)],.direct 5 [1,0,3,4,3,2,3,2,0,1,4],.direct 5 [1,0,3,4,3,2,3,2,0,1,4]⟩ (.node ⟨3,[140,34,272,513,1088],[],.direct 6 [0,1,2,3,2,4,2,4,1,5,0],.direct 6 [0,1,2,3,2,4,2,4,1,5,0]⟩ (.node ⟨5,[132,1032,4097],[(34,419,43640),(66,424,43640),(258,421,43710),(514,425,43640),(272,418,44790),(528,432,30745),(544,409,29665),(2080,437,44790),(320,411,44790),(2304,430,44790)],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1]⟩ (.node ⟨5,[132,264,528,1025,4098],[(2080,627,44790)],.direct 6 [0,2,3,4,3,4,2,4,2,1,1,5,0],.direct 6 [0,2,3,4,3,4,2,4,2,1,1,5,0]⟩ (.node ⟨6,[1104,132,768,4097,8224,16386],[],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,2180,16897,258,4128],[(8200,1000,44790)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,528,4097],[(40,537,36150),(1032,570,44790),(2080,571,44790),(1088,572,44790)],.direct 6 [0,1,2,3,3,4,5,5,3,2,0,4,1],.direct 6 [0,1,2,3,3,4,5,5,3,2,0,4,1]⟩ (.node ⟨6,[1028,4112,16386],[(513,756,30390),(2049,756,38310),(8193,756,23010),(40,751,29600),(72,751,44180),(264,751,6020),(520,784,44180),(2056,784,29600),(8200,784,6020),(8224,790,22905),(2112,790,37665),(640,756,24275),(2176,756,16355),(8320,756,31655),(768,790,7065)],.direct 5 [3,0,1,4,2,4,2,1,0,3,2,1,0,4,3],.hitDisj [(1,6,[0,1,2,3,0,5,0,4,1,3,0,4,1,5,2]),(8,6,[3,0,1,0,2,1,2,4,0,3,2,5,5,4,1]),(32,6,[4,2,0,3,1,0,3,1,5,5,4,3,2,4,0])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4128,8200,16896],[(130,1101,44790),(258,1094,4835),(144,1075,20935)],.direct 5 [3,4,0,1,2,0,2,4,1,1,2,3,3,4,0],.direct 5 [3,4,0,1,2,0,2,4,1,1,2,3,3,4,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[1025],[(34,236,43680),(66,237,38270),(258,236,43710),(514,237,38240),(4098,238,43710),(20,236,44760),(68,237,36110),(132,236,44790),(516,237,36080),(2052,238,44790),(24,237,38280),(40,237,36120),(136,237,38310),(264,237,36150),(272,236,43705),(528,237,38245),(4112,238,43705),(160,236,44785),(544,237,36085),(2080,238,44785),(192,237,38305),(320,237,36145),(4224,238,43645),(2304,238,44725)],.direct 6 [0,2,3,1,3,5,2,4,2,5,1,0,4],.hitDisj [(34,5,[0,0,3,2,4,0,3,3,2,1,1,0,4]),(68,5,[0,3,0,2,4,2,0,2,3,1,1,0,4]),(24,5,[0,4,3,0,0,4,3,3,2,1,1,2,0]),(4224,5,[0,2,3,1,3,2,4,0,4,2,1,0,0]),(2304,5,[0,2,3,1,3,2,4,4,0,2,1,0,0])]⟩ (.node ⟨5,[168,1025,2052,4098],[(272,512,44790),(528,513,30710),(320,513,29600)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[20,136,320,1536,2080],[(4097,628,29600),(4098,639,44790)],.direct 6 [0,3,1,2,2,3,4,4,2,3,0,1,5],.direct 6 [0,3,1,2,2,3,4,4,2,3,0,1,5]⟩ (.node ⟨6,[130,1025,2052,4112,8200,16896],[],.direct 6 [0,1,2,3,4,5,4,2,3,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,768,2049,16388],[(40,1019,4805),(8200,1045,44790),(4128,1046,44790),(8224,1019,44790)],.direct 6 [2,1,3,4,0,0,1,3,4,5,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,5,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1032,2304],[(4097,559,29665),(66,597,43645),(4098,613,44790),(4112,614,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,4,0,1,5],.direct 6 [0,3,1,2,4,2,3,2,3,4,0,1,5]⟩ (.node ⟨6,[1104,130,6144,16896],[(8193,891,44790),(36,866,30685),(260,897,44790),(40,902,40740),(264,866,31940),(8200,848,31520),(8224,848,15135)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [4,1,2,3,0,5,1,0,2,0,2,3,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1040,2056,4352,8320,16386],[(513,1133,5805),(36,1133,5595)],.direct 6 [3,0,4,1,2,2,5,0,1,1,3,4,2,3,5],.direct 6 [3,0,4,1,2,2,5,0,1,1,3,4,2,3,5]⟩ (.leaf) (.leaf)))))) (.node ⟨3,[140],[(513,57,43680),(1025,57,44790),(34,57,40740),(258,57,41850),(80,58,44790),(272,59,41850),(528,59,43680),(96,59,40740),(1088,59,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨3,[140,528,1088],[(34,128,43680),(258,128,44790)],.direct 5 [0,1,2,3,2,4,2,4,1,0,3],.direct 5 [0,1,2,3,2,4,2,4,1,0,3]⟩ (.node ⟨3,[12,160,272,1025],[],.direct 6 [0,1,3,4,3,1,2,5,4,0,2],.direct 6 [0,1,3,4,3,1,2,5,4,0,2]⟩ (.node ⟨5,[132,320,1025],[(34,383,44785),(514,386,30750),(4098,387,44790),(24,388,44760),(40,389,29600),(528,390,36145),(4112,391,44790),(544,392,36145),(2080,393,44790)],.direct 6 [0,4,2,5,2,5,1,3,4,2,1,0,3],.direct 6 [0,4,2,5,2,5,1,3,4,2,1,0,3]⟩ (.node ⟨5,[20,136,544,1025,4098],[(320,622,43705),(2304,623,44790)],.direct 6 [0,2,3,5,4,2,3,3,5,1,1,0,4],.direct 6 [0,2,3,5,4,2,3,3,5,1,1,0,4]⟩ (.node ⟨6,[1104,130,2049,4128,8200,16388],[],.direct 6 [2,1,3,4,0,4,1,3,5,5,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1028,2176,4352,8194],[(513,984,20665),(16385,984,44790),(40,913,24800),(72,913,5525),(520,976,26965),(48,913,31805),(80,913,12560),(528,976,20665),(16416,976,44790),(16448,976,38130),(16896,936,44790)],.direct 6 [2,0,1,3,4,5,3,4,1,4,2,3,0,2,5],.direct 6 [2,0,1,3,4,5,3,4,1,4,2,3,0,2,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,2080,4097],[(514,534,30750),(24,557,38310),(1032,558,44790),(528,548,36145),(1536,555,44790)],.direct 6 [0,1,2,3,5,3,2,3,4,5,0,4,1],.direct 6 [0,1,2,3,5,3,2,3,4,5,0,4,1]⟩ (.node ⟨6,[1104,130,16388],[(513,711,15970),(2049,714,44790),(4097,719,44790),(8193,724,15970),(40,735,32540),(264,716,44790),(520,716,15970),(2056,738,44790),(8200,735,27145),(4128,724,44790),(8224,737,15135),(768,739,44790),(4352,711,44790),(6144,714,15970)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.hitDisj [(1,6,[0,2,5,4,1,4,2,5,0,1,0,3,3,4,2]),(8,6,[5,0,3,0,1,1,0,3,4,4,2,3,5,2,0]),(32,6,[4,2,1,3,0,0,2,0,1,4,1,5,5,3,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8200,16896],[(66,1083,1930),(130,1067,44790),(258,1078,38310),(80,1082,7460),(144,1063,13415)],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,132,320,528],[(3,223,44790)],.direct 5 [0,0,3,1,2,2,3,1,1,4,3],.direct 5 [0,0,3,1,2,2,3,1,1,4,3]⟩ (.node ⟨5,[168,20,514,2049],[(320,496,44790),(1088,497,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[20,136,320,514,2080],[(1025,622,44790),(4097,622,29600)],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,0,5],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,0,5]⟩ (.node ⟨6,[130,1028,2112,4352,8224,16385],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,513,4352,16388],[(40,1031,30265),(2056,1030,43680),(8200,1031,2285),(8224,1033,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,1032,2080],[(4097,573,43710),(528,602,44790),(4112,605,44790)],.direct 6 [0,1,2,3,5,3,4,3,4,5,0,2,1],.direct 6 [0,1,2,3,5,3,4,3,4,5,0,2,1]⟩ (.node ⟨6,[1104,130,4128,16388],[(513,855,30265),(2049,867,44790),(8193,888,44790),(264,859,18040),(520,871,28615),(2056,889,44790),(8200,884,44790),(768,890,27145)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4098,8320,16448],[(36,1117,13155),(260,1125,44370),(48,1103,34095),(528,1117,20855),(768,1125,28760)],.direct 6 [0,1,4,2,3,2,3,1,5,5,3,0,0,2,4],.direct 6 [0,1,4,2,3,2,3,1,5,5,3,0,0,2,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,160,1088],[(513,154,44790),(258,147,44790),(272,161,44790),(528,162,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨4,[1064,132],[(3,190,44790),(80,193,1905),(272,193,44790),(528,192,44790),(320,194,44790)],.direct 5 [0,0,3,1,2,2,3,1,1,2,3],.direct 4 [0,0,3,1,2,2,3,1,1,2,3]⟩ (.node ⟨5,[132,320,1536],[(2049,424,44790),(4097,405,44790),(34,443,44785),(4098,458,44790),(24,460,44760),(40,441,29600),(4112,466,44790),(2080,467,44790)],.direct 6 [0,4,1,5,1,5,2,2,3,1,0,3,4],.direct 6 [0,4,1,5,1,5,2,2,3,1,0,3,4]⟩ (.node ⟨5,[132,272,1032,2080,4097],[(66,631,43670),(514,633,30750)],.direct 6 [0,4,2,3,1,3,4,3,4,5,0,2,1],.direct 6 [0,4,2,3,1,3,4,3,4,5,0,2,1]⟩ (.node ⟨6,[130,1040,2052,4128,8193,16448],[],.direct 6 [0,1,2,4,3,3,4,2,1,0,5,4,1,5,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,513,2176,8200],[(258,1012,44790),(4098,1012,23965),(4352,1012,10545)],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,5,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,5,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1088,2049,4112],[(34,562,44750),(258,574,44790),(514,553,30750),(40,580,29630),(264,583,44790),(544,579,29665)],.direct 6 [0,4,1,2,2,5,3,3,2,5,0,1,4],.direct 6 [0,4,1,2,2,5,3,3,2,5,0,1,4]⟩ (.node ⟨6,[1104,16420,130,8193],[(264,812,18040),(520,813,25800),(2056,814,44790),(768,815,6855),(4352,816,44790),(6144,817,44790)],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 6 [3,2,0,5,1,1,2,4,0,3,0,5,1,4,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8224,16448],[(130,1111,44790),(258,1068,38310),(264,1104,29630),(520,1104,42130),(640,1068,24245),(768,1087,33895)],.direct 5 [0,3,1,4,2,1,2,3,4,4,2,0,0,3,1],.direct 5 [0,3,1,4,2,1,2,3,4,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,544],[(1025,280,44790),(2049,290,44790),(4097,280,29665),(66,303,43645),(258,306,43710),(4098,317,29665),(24,323,38310),(264,297,44790),(1032,324,44790),(272,297,29665),(4112,324,29665),(320,306,36145),(1088,317,44790),(2304,320,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.hitDisj [(1,5,[0,4,1,3,2,3,4,3,4,0,0,1,2]),(2,5,[0,0,2,1,2,1,3,1,4,2,3,4,0]),(8,5,[0,3,2,0,2,1,3,4,3,2,0,1,4]),(16,5,[0,3,1,2,0,2,3,2,3,4,4,1,0])]⟩ (.node ⟨5,[168,20,1536,4098],[(2049,500,44790),(320,518,44790),(2304,520,44790)],.direct 6 [0,2,3,1,5,2,3,3,4,2,1,4,0],.direct 6 [0,2,3,1,5,2,3,3,4,2,1,4,0]⟩ (.node ⟨5,[20,136,320,1025,2080,4098],[],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,4128,8200,16388],[(513,1034,44790),(2049,1044,44790),(768,1054,27145)],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,5,5,4,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,5,5,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,1536,2049,4098],[(320,615,44790)],.direct 6 [0,4,3,1,5,2,3,3,5,4,1,2,0],.direct 6 [0,4,3,1,5,2,3,3,5,4,1,2,0]⟩ (.node ⟨6,[1025,2052,8200,16386],[(48,932,37665),(80,910,37700),(144,933,37665),(528,926,42270),(4112,919,44790),(4128,949,44790),(640,950,42270),(768,944,42270),(4352,942,44790)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,4,3,1,2,0,2,3,5,1,0]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,258,513,2176,8200],[],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,5,1,3,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub21 : BTree Row := .node ⟨1,[144,288],[(68,28,44790),(72,29,44790)],.direct 5 [0,1,2,3,3,3,2,1,0],.direct 4 [0,1,2,3,3,3,2,1,0]⟩ (.node ⟨2,[12,144],[(513,40,44790),(66,43,44515),(258,44,44790),(288,43,44790)],.direct 5 [0,3,1,2,3,4,2,1,4,0],.direct 5 [0,3,1,2,3,4,2,1,4,0]⟩ (.node ⟨3,[12,528],[(1025,94,44790),(34,100,44790),(258,95,44790),(96,118,44790),(160,119,44790),(1088,115,44790)],.direct 5 [0,1,2,3,2,4,2,4,1,0,3],.direct 5 [0,1,2,3,2,4,2,4,1,0,3]⟩ (.node ⟨3,[12,34,80,1025],[(640,168,44790)],.direct 6 [0,1,4,3,4,2,2,5,1,0,3],.direct 6 [0,1,4,3,4,2,2,5,1,0,3]⟩ (.node ⟨5,[168,20,66],[(1025,338,44790),(2049,338,38305),(4097,361,44790),(2304,364,38305),(1536,364,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,4,5],.direct 6 [0,2,3,1,1,2,3,3,4,2,0,4,5]⟩ (.node ⟨5,[168,20,514,1088,2304],[(4097,617,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5]⟩ (.node ⟨6,[1104,130,260,513,6144,8224],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,4112,8194,16388],[(40,978,7210),(72,961,24460),(264,961,39580),(520,926,29670),(2056,926,44790),(2112,985,25720),(640,986,29665),(2176,986,44785),(768,985,40840)],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 6 [0,1,2,4,3,4,1,3,2,3,2,5,0,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,4097],[(66,539,44750),(514,529,43640),(1088,540,44790),(1536,533,44790)],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1]⟩ (.node ⟨6,[1025,16386],[(36,668,8600),(132,669,44400),(260,670,22380),(2052,671,44790),(40,672,8600),(72,668,26320),(264,673,6020),(520,674,29670),(2056,672,44790),(8200,668,5600),(48,673,8600),(80,675,8600),(144,676,28920),(528,677,29670),(4112,669,29670),(4128,671,8530),(8224,678,2050),(2112,678,44785),(640,677,41715),(2176,673,42270),(8320,675,42270),(768,679,22275),(4352,670,31445),(6144,668,42270)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.split 0 (.hitDisj [(2180,4,[0,1,0,3,2,3,2,0,1,0,2,0,1,3,0])]) (.hitDisj [(4,6,[3,2,0,4,0,1,0,2,5,4,0,3,5,2,1]),(8,6,[0,1,4,0,5,2,3,4,1,0,3,4,5,2,0]),(16,6,[1,2,3,5,0,3,0,2,4,4,0,1,1,5,3]),(32,6,[0,1,4,2,3,0,3,4,5,5,3,4,1,2,0])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,8200,16416],[(513,1022,22270),(4097,1022,44790),(768,1022,3395),(4352,1022,31520)],.direct 6 [4,1,2,3,0,0,1,5,2,5,2,3,0,4,1],.direct 6 [4,1,2,3,0,0,1,5,2,5,2,3,0,4,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,1056],[(264,213,44790),(80,216,44750),(272,218,44790),(528,213,29600),(320,216,29665)],.direct 5 [0,1,2,4,3,3,2,4,4,3,2],.direct 5 [0,1,2,4,3,3,2,4,4,3,2]⟩ (.node ⟨5,[132,1032,4112],[(2049,434,44790),(34,450,43640),(66,467,43640),(258,468,43710),(514,474,43640),(544,487,44790),(2080,488,44790),(320,461,44790),(2304,483,44790)],.direct 6 [0,3,1,2,1,2,5,2,4,1,0,4,3],.direct 6 [0,3,1,2,1,2,5,2,4,1,0,4,3]⟩ (.node ⟨5,[132,544,1088,2049,4098],[(24,628,38310),(264,633,44790),(272,633,29665)],.direct 6 [0,2,4,5,4,1,2,3,2,4,0,1,3],.direct 6 [0,2,4,5,4,1,2,3,2,4,0,1,3]⟩ (.node ⟨6,[130,1040,2112,4097,8224,16896],[],.direct 5 [0,1,3,4,2,2,1,3,4,4,0,3,2,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,4097,8200,16388],[(768,1019,27145)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,528,1088],[(2049,534,44790),(4097,531,44790),(34,585,43710),(4098,594,44790),(2080,595,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,1,0,5,4],.direct 6 [0,3,1,2,4,2,3,2,3,1,0,5,4]⟩ (.node ⟨6,[1104,130,4352,16416],[(513,849,44790),(2049,835,44790),(8193,841,3395),(2052,854,44790),(520,850,8415),(2056,843,44790),(8200,838,16990)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4112,8224,16385],[(66,1120,21090),(258,1107,21090),(72,1107,34385),(264,1084,21090),(520,1093,34385),(768,1093,21090)],.direct 5 [0,3,1,4,2,1,4,2,3,2,0,4,3,0,1],.direct 5 [0,3,1,4,2,1,4,2,3,2,0,4,3,0,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,272,513],[(34,138,44790),(96,155,41850),(160,156,44790),(1088,153,44790)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨3,[12,80,160,258,1025],[],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[1025,2052,4098],[(24,426,38280),(40,426,36120),(136,426,38310),(264,426,36150),(272,412,43705),(528,436,38245),(160,412,44785),(544,436,36085),(192,436,38305),(320,436,36145)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[132,264,544,1025,4098],[],.direct 6 [0,2,3,4,5,4,2,4,2,1,1,3,0],.direct 6 [0,2,3,4,5,4,2,4,2,1,1,3,0]⟩ (.node ⟨6,[1104,130,260,2056,4128,16896],[],.direct 6 [4,1,2,3,0,0,1,5,3,3,2,4,4,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,2180,16897,264,4128],[(8194,1001,44790)],.direct 5 [0,4,1,3,2,1,3,2,4,2,0,3,4,0,1],.direct 5 [0,4,1,3,2,1,3,2,4,2,0,3,4,0,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,1032,2049],[(528,542,44790),(4112,573,44790),(544,570,43710)],.direct 6 [0,2,1,3,5,3,4,3,4,5,0,1,2],.direct 6 [0,2,1,3,5,3,4,3,4,5,0,1,2]⟩ (.node ⟨6,[1025,2052,4098],[(40,781,14710),(72,758,12560),(264,761,6380),(520,763,27150),(8200,750,44790),(48,759,23720),(80,770,12560),(144,764,12560),(528,781,27150),(8224,764,44790),(16416,770,44790),(16448,777,44790),(640,750,12560),(8320,789,44790),(768,761,15195),(16896,758,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.hitDisj [(8,6,[0,1,2,0,5,2,1,5,3,3,4,0,0,4,1]),(16,6,[3,2,0,5,0,1,4,2,5,3,0,4,1,2,3]),(32,6,[1,2,0,3,4,0,2,4,5,5,0,1,1,3,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4352,8200,16896],[(130,1072,4835),(48,1072,24295),(144,1102,32305)],.direct 5 [3,4,0,1,2,0,2,4,1,1,2,3,3,4,0],.direct 5 [3,4,0,1,2,0,2,4,1,1,2,3,3,4,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132],[(1025,236,44790),(2049,237,44790),(4097,237,43640),(34,239,43640),(66,240,43640),(258,241,44790),(514,242,30750),(4098,243,43640),(24,244,43640),(40,240,29630),(264,242,44790),(1032,245,44790),(272,239,44790),(528,240,30745),(4112,246,43640),(544,244,44790),(2080,246,44790),(320,240,44790),(1088,247,44790),(2304,243,44790),(1536,245,43640)],.direct 6 [0,3,1,2,4,5,3,2,3,5,0,1,4],.hitDisj [(1025,5,[0,3,0,2,4,2,3,1,3,4,0,0,1]),(66,5,[0,0,1,4,1,4,0,2,3,1,0,3,2]),(24,5,[0,3,1,0,0,4,3,2,3,1,0,4,2]),(544,5,[0,1,2,3,4,0,1,3,1,0,0,2,4]),(2304,5,[0,2,1,3,1,3,2,3,0,4,4,0,0])]⟩ (.node ⟨5,[168,272,1025,2052],[(66,497,38305),(514,506,44790),(4098,512,44790)],.direct 6 [0,5,3,1,4,2,3,3,5,4,1,2,0],.direct 6 [0,5,3,1,4,2,3,3,5,4,1,2,0]⟩ (.node ⟨5,[132,544,1032,2304,4098],[],.direct 6 [0,1,2,3,4,3,5,3,5,1,0,2,4],.direct 6 [0,1,2,3,4,3,5,3,5,1,0,2,4]⟩ (.node ⟨6,[130,1028,2056,4352,8193,16448],[],.direct 6 [0,1,2,3,4,3,4,2,1,5,4,0,0,3,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,2049,16416],[],.direct 6 [2,3,4,1,0,0,1,5,3,5,2,1,0,2,4],.direct 6 [2,3,4,1,0,0,1,5,3,5,2,1,0,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2080,4098],[(272,591,44790),(528,603,30745),(320,599,44790)],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨6,[1104,130,520,16416],[(2049,864,22690),(4097,864,23965),(8193,894,41850),(260,892,44790),(2052,850,22270),(4352,850,8415),(6144,903,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8320,16448],[(40,1133,44785),(520,1123,44155),(48,1123,38305),(528,1133,37675)],.direct 6 [0,3,1,4,2,4,2,1,3,5,2,0,0,4,5],.direct 6 [0,3,1,4,2,4,2,1,3,5,2,0,0,4,5]⟩ (.leaf) (.leaf)))))) (.node ⟨3,[1025],[(34,60,44760),(258,60,44790),(12,61,44790),(20,62,40770),(68,61,44760),(132,62,40740),(136,63,44790),(264,64,43680),(80,63,44760),(272,65,44760),(528,66,41820),(96,64,43710),(160,65,44790),(640,66,41850)],.direct 5 [0,1,3,3,4,1,2,3,4,0,2],.direct 5 [0,1,3,3,4,1,2,3,4,0,2]⟩ (.node ⟨3,[12,258,1025],[(80,130,44790),(528,131,44790),(96,131,41850),(160,132,44790),(640,132,41850)],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨3,[12,96,258,528],[(1025,166,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[132,258,1025],[(24,394,44720),(40,394,43640),(528,394,44790),(4112,395,43710),(544,394,43710),(2080,395,44790)],.direct 6 [0,2,3,4,3,4,1,4,5,3,1,0,2],.direct 6 [0,2,3,4,3,4,1,4,5,3,1,0,2]⟩ (.node ⟨5,[20,160,264,1536,4097],[(66,624,44750)],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1]⟩ (.node ⟨6,[1104,130,768,2049,8200,16388],[],.direct 6 [2,1,3,4,0,0,1,3,4,5,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4098,8320],[(40,990,14710),(72,915,12560),(264,912,14710),(520,962,27150),(48,952,11840),(80,951,12560),(528,990,27150),(16416,951,44790),(16448,977,44790),(768,912,27150),(16896,915,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,4,3,1,2,0,2,3,4,5,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1536,4097],[(34,533,44785),(24,557,44760),(40,525,29600),(2080,555,44790)],.direct 6 [0,4,2,5,5,4,2,1,3,4,0,3,1],.direct 6 [0,4,2,5,5,4,2,1,3,4,0,3,1]⟩ (.node ⟨6,[1104,132,4097],[(258,735,38240),(8194,735,37820),(16386,730,44790),(40,708,29665),(264,708,18040),(520,708,28615),(2056,725,44790),(8200,708,16990),(8224,740,15135),(16416,735,3395),(768,740,14715),(16896,735,2975)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.hitDisj [(2,6,[2,0,4,0,1,3,0,1,5,5,2,0,3,2,4]),(8,6,[2,5,3,0,1,3,0,1,4,1,2,0,4,2,5]),(32,6,[3,4,1,2,0,0,2,4,1,3,5,2,0,5,3])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8320,16386],[(36,1084,5600),(260,1085,5735),(768,1086,5805)],.direct 5 [0,1,4,2,3,2,3,4,1,0,3,4,1,2,0],.direct 5 [0,1,4,2,3,2,3,4,1,0,3,4,1,2,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,264,1056],[(80,224,36120),(528,225,44790)],.direct 6 [0,1,2,3,5,3,2,4,4,5,2],.direct 6 [0,1,2,3,5,3,2,4,4,5,2]⟩ (.node ⟨5,[168,20,2049,4098],[(320,498,29600),(1088,499,44790),(1536,500,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,4,5,2,0],.direct 6 [0,4,3,1,1,2,3,3,1,4,5,2,0]⟩ (.node ⟨5,[20,136,544,1088,4098],[(2049,623,38280),(2304,637,44790)],.direct 6 [0,1,2,3,4,1,2,2,5,4,3,5,0],.direct 6 [0,1,2,3,4,1,2,2,5,4,3,5,0]⟩ (.node ⟨6,[130,260,1040,6144,8224,16385],[],.direct 5 [0,1,2,4,3,3,1,2,4,4,0,2,3,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,8224,16385],[(2052,1032,4385),(6144,1031,44790)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,2080,4112],[(1025,546,44790),(1032,605,44790),(1088,606,44790),(1536,605,44720)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨6,[1104,132,2056,4097],[(258,884,20560),(8194,884,19510),(16386,879,44790),(8224,891,15135),(16416,884,14115),(768,891,14715),(16896,884,13065)],.direct 6 [2,4,3,1,0,5,1,0,4,0,2,3,4,2,5],.direct 6 [2,4,3,1,0,5,1,0,4,0,2,3,4,2,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8320,16386],[(40,1127,5735),(72,1065,5735),(520,1117,5735),(48,1117,31445),(80,1065,31445),(528,1127,31445)],.direct 6 [0,1,2,3,4,5,3,4,2,0,2,3,5,1,0],.direct 6 [0,1,2,3,4,5,3,4,2,0,2,3,5,1,0]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,160,272],[(513,156,44790),(1025,148,44790),(1088,161,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨4,[3,1028],[(40,195,29605),(136,196,43710),(264,197,15975),(48,197,44785),(80,195,43705),(272,198,38310),(528,197,10575),(544,196,29605),(320,195,36110),(384,197,44760),(640,195,44760)],.direct 5 [0,1,2,3,4,3,4,2,4,2,3],.hitDisj [(8,5,[0,1,3,0,4,2,4,3,4,3,2]),(16,5,[0,1,2,3,0,3,4,2,4,2,3]),(32,5,[0,1,3,2,4,0,4,3,4,3,2]),(64,5,[0,1,2,3,4,3,0,2,4,2,3])]⟩ (.node ⟨5,[132,258,1032],[(2049,421,44790),(4097,421,43710),(528,464,44790),(4112,468,43710),(544,464,43710),(2080,468,44790)],.direct 6 [0,1,2,3,2,3,5,3,4,2,0,4,1],.direct 6 [0,1,2,3,2,3,5,3,4,2,0,4,1]⟩ (.node ⟨5,[132,272,1536,2049,4098],[(40,630,44760)],.direct 6 [0,2,1,4,3,4,2,4,2,5,0,1,3],.direct 6 [0,2,1,4,3,4,2,4,2,5,0,1,3]⟩ (.node ⟨6,[130,1040,2052,4128,8193,16896],[],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,2056,4352],[(513,1005,44790),(8193,1011,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2080,4097],[(66,576,43640),(258,573,43710),(514,578,30750),(272,564,44790),(528,582,30745),(320,558,44790)],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1]⟩ (.node ⟨6,[1104,16420,2056,8193],[(130,814,44790),(258,818,39430),(4098,819,44790),(640,820,25800),(768,814,4805),(4352,819,4805)],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 6 [3,4,0,2,1,1,2,4,0,3,0,5,1,4,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8200,16386],[(80,1074,1870),(144,1072,4210),(528,1099,44355),(640,1114,4210),(768,1110,34110)],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,1032],[(2049,288,44790),(4097,292,44790),(34,300,43640),(66,308,43640),(258,309,44790),(514,313,43640),(4098,322,44790),(272,299,44790),(528,305,30745),(4112,325,44790),(544,324,44790),(2080,326,44790),(320,304,44790),(2304,318,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.hitDisj [(1,5,[0,4,1,3,3,4,0,2,3,4,0,1,2]),(2,5,[0,0,1,2,1,2,3,2,4,1,3,4,0]),(16,5,[0,3,1,2,0,2,3,2,3,4,4,1,0]),(32,6,[0,2,3,1,4,0,5,1,5,2,0,3,4])]⟩ (.node ⟨5,[168,20,1088,2304],[(4097,515,44790),(514,517,44790),(4098,519,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[20,136,544,1088,2304,4097],[],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,4128,8193],[(264,1042,31940),(520,1024,27145),(768,1028,27145),(16896,1039,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,320,514,1025],[],.direct 6 [0,2,3,1,4,2,3,3,5,4,1,5,0],.direct 6 [0,2,3,1,4,2,3,3,5,4,1,5,0]⟩ (.node ⟨6,[1025,2052,8320,16416],[(66,913,3305),(258,915,37890),(4098,951,44790),(72,952,28705),(264,934,19830),(520,953,42265),(80,938,35605),(528,945,42265),(4112,911,44790),(768,930,37890),(4352,923,19615)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.direct 6 [0,2,1,3,4,3,2,4,1,4,1,0,5,3,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,520,2049,4352],[],.direct 6 [3,2,0,4,1,1,2,0,4,5,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub22 : BTree Row := .node ⟨1,[56,130,257],[(68,30,44790)],.direct 6 [0,1,2,3,4,5,2,4,5],.direct 6 [0,1,2,3,4,5,2,4,5]⟩ (.node ⟨2,[12,192],[(513,41,44790),(18,42,44790),(258,43,38305),(48,43,44610),(288,42,44300)],.direct 5 [0,3,1,2,3,4,2,1,4,0],.direct 5 [0,3,1,2,3,4,2,1,4,0]⟩ (.node ⟨3,[12,160],[(513,102,44790),(1025,96,44790),(258,97,44790),(80,113,44790),(272,117,44790),(528,119,44790),(1088,116,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨3,[12,34,528,1025],[],.direct 5 [0,1,4,3,4,2,4,2,1,0,3],.direct 5 [0,1,4,3,4,2,4,2,1,0,3]⟩ (.node ⟨5,[168,20,258],[(1025,345,44790),(2049,339,44790),(4097,339,43680),(1088,365,44790),(1536,365,43680)],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,4,5],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5]⟩ (.node ⟨5,[168,20,320,1536,4098],[(2049,615,44790)],.direct 6 [0,2,3,1,5,2,3,3,4,2,1,4,0],.direct 6 [0,2,3,1,5,2,3,3,4,2,1,4,0]⟩ (.node ⟨6,[1104,130,260,513,6144,8200],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4112,8194],[(40,979,17050),(72,922,24460),(264,974,39580),(520,919,27150),(16416,987,44790),(16448,920,44790),(640,982,27150),(768,963,27150),(16896,988,44790)],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 6 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,528,2049],[(34,539,43710),(66,524,30750),(4098,541,44790),(1088,534,44790)],.direct 6 [0,3,4,2,2,3,4,5,1,3,0,1,5],.direct 6 [0,3,4,2,2,3,4,5,1,3,0,1,5]⟩ (.node ⟨6,[1028,4098],[(513,672,30750),(2049,680,38310),(8193,680,38130),(16385,681,21930),(40,672,29600),(72,672,28700),(264,682,6380),(520,683,30750),(2056,672,14060),(8200,672,13160),(48,680,15000),(80,680,14820),(144,681,14160),(528,672,15210),(8224,681,22905),(16416,680,34785),(2112,681,22185),(16448,680,33885),(640,672,24275),(2176,680,11475),(8320,680,10575),(768,682,7425),(16896,672,8735)],.direct 5 [2,0,1,4,3,3,0,1,4,4,2,1,3,2,0],.split 0 (.hitDisj [(16897,5,[0,0,1,4,2,1,2,0,3,0,2,4,3,0,0])]) (.hitDisj [(1,6,[0,2,3,4,0,3,5,2,4,4,0,1,1,2,5]),(8,6,[3,0,1,0,5,1,0,5,2,2,3,4,4,3,0]),(16,6,[0,2,3,4,0,1,2,5,3,4,0,5,1,0,2]),(32,6,[4,2,0,3,1,0,2,5,3,3,4,5,1,4,0])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,132,768,4097,8224],[(16386,1060,44790),(2056,1057,44790)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,264,516],[(48,215,44785),(80,215,43705),(1056,215,44750),(1088,215,43670)],.direct 6 [0,1,2,3,4,3,2,5,4,5,2],.direct 6 [0,1,2,3,4,3,2,5,4,5,2]⟩ (.node ⟨5,[132,1032,2080],[(4097,437,44790),(66,466,43640),(258,468,44790),(514,473,30750),(4098,485,44790),(272,448,44790),(528,461,30745),(4112,488,44790),(320,463,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4]⟩ (.node ⟨5,[132,320,1032,2049,4112],[(34,630,44785),(514,627,30750),(544,634,36145)],.direct 6 [0,5,1,2,4,2,3,2,5,4,3,1,0],.direct 6 [0,5,1,2,4,2,3,2,5,4,3,1,0]⟩ (.node ⟨6,[130,1028,2049,4128,8200,16896],[],.direct 5 [0,1,2,3,4,2,3,4,1,4,0,3,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4352,8224],[(16388,1020,44790),(520,1022,27145),(16896,1021,8415)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,544,4098],[(1025,532,44790),(2049,532,38280),(320,596,43705),(1088,597,44790),(2304,597,38280)],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,5,0],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,5,0]⟩ (.node ⟨6,[1104,130,2056,16385],[(36,833,16390),(260,842,16390),(4128,842,44790),(8224,855,44790),(768,855,16390),(4352,833,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8224,16448],[(264,1105,25520),(520,1086,22185),(144,1120,44760),(528,1118,33015),(640,1098,27025),(768,1086,25520)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,160,513],[(258,135,44790),(80,152,41850),(272,156,44790),(1088,154,44790)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨3,[12,96,258,528,1025],[],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[1025,2052,4112],[(34,402,43680),(66,430,30720),(258,406,43710),(514,437,30750),(40,430,29630),(136,434,38310),(264,429,36150),(160,406,44785),(544,437,29665),(192,429,38305),(320,434,36145)],.direct 6 [0,3,2,4,2,4,1,4,5,2,1,0,3],.direct 6 [0,3,2,4,2,4,1,4,5,2,1,0,3]⟩ (.node ⟨5,[132,264,1025,2080,4098],[(528,627,44790)],.direct 6 [0,2,3,4,5,4,1,4,2,5,1,3,0],.direct 6 [0,2,3,4,5,4,1,4,2,5,1,3,0]⟩ (.node ⟨6,[1104,260,2056,4128,8193,16386],[],.direct 6 [2,4,3,5,0,3,1,0,4,0,2,1,4,5,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,4354,16420,2049,8320],[(520,1002,21930)],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,2049,4112],[(40,571,43640),(1032,573,44790),(544,571,43710),(1088,574,44790),(1536,573,44720)],.direct 6 [0,2,1,3,3,5,4,4,3,5,0,1,2],.direct 6 [0,2,1,3,3,5,4,4,3,5,0,1,2]⟩ (.node ⟨6,[1025,2052,16416],[(66,760,8585),(130,786,37890),(258,758,37890),(4098,770,44790),(8194,791,44790),(72,767,44390),(264,790,37890),(520,764,8955),(8200,776,44790),(80,778,37700),(144,780,37890),(528,792,2475),(4112,775,44790),(640,772,37890),(8320,757,44790),(768,761,37890),(4352,769,44790)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.hitDisj [(2,6,[0,0,3,4,5,1,4,2,3,5,3,4,1,2,0]),(8,6,[5,4,2,0,0,0,1,4,2,3,2,1,5,4,3]),(16,6,[2,4,0,5,0,0,1,3,4,2,1,3,4,5,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8224,16896],[(66,1072,2300),(130,1103,44790),(258,1094,38310),(72,1073,26970),(264,1074,32505)],.direct 5 [0,3,1,4,2,1,2,3,4,4,2,0,0,3,1],.direct 5 [0,3,1,4,2,1,2,3,4,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[1032],[(2049,238,38310),(4097,238,36150),(34,245,43680),(66,243,38270),(258,245,43710),(514,243,38240),(4098,248,43710),(20,245,44760),(68,243,36110),(132,245,44790),(516,243,36080),(2052,248,44790),(272,247,43705),(528,246,38245),(4112,249,43710),(160,247,44785),(544,246,36085),(2080,249,44790),(192,246,38305),(320,246,36145),(4224,249,43680),(2304,249,44760)],.direct 6 [0,2,3,1,1,5,4,4,1,5,0,3,2],.hitDisj [(2049,5,[0,1,2,3,2,3,4,3,4,0,0,0,1]),(34,5,[0,0,3,1,4,0,3,3,1,2,2,0,4]),(20,5,[0,4,0,1,0,1,3,1,3,2,2,0,4]),(320,5,[0,1,3,2,2,1,0,4,0,1,0,3,4]),(4224,5,[0,2,3,1,1,2,4,0,4,2,0,3,0])]⟩ (.node ⟨5,[168,20,1536,4097],[(66,514,44790),(258,494,43680),(320,503,29600),(2304,513,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3]⟩ (.node ⟨5,[132,544,1032,2304,4112],[(66,637,43645)],.direct 6 [0,3,1,2,4,2,5,2,5,4,0,1,3],.direct 6 [0,3,1,2,4,2,5,2,5,4,0,1,3]⟩ (.node ⟨6,[130,1025,2052,4112,8200,16416],[],.direct 6 [0,1,2,3,4,5,1,2,3,3,4,0,0,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,8200,16416],[(260,1041,31520),(768,1035,31520),(4352,1021,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1088,2080,4098],[(24,613,30710),(264,609,44790),(272,591,43705),(528,599,30745)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨6,[1104,130,2056,16416],[(513,843,3395),(4097,871,44790),(8193,893,44790),(260,893,3395),(768,871,3395),(4352,843,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 6 [2,1,4,3,0,0,1,4,3,3,2,4,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4098,8224,16385],[(264,1132,42355),(520,1133,22905),(144,1134,21930),(528,1129,42355),(640,1129,25520),(768,1133,42355)],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1]⟩ (.leaf) (.leaf)))))) (.node ⟨3,[12],[(513,62,41850),(1025,61,44790),(34,62,44790),(258,61,41850),(80,67,44790),(272,68,41850),(528,69,44790),(96,69,41850),(160,70,44790),(1088,68,44790),(640,70,41850)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨3,[12,258,513],[(80,133,41850),(96,134,41850),(160,135,44790),(1088,136,44790)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨3,[12,160,528,1025],[(258,167,44790)],.direct 6 [0,1,3,2,4,1,5,3,4,0,2],.direct 6 [0,1,3,2,4,1,5,3,4,0,2]⟩ (.node ⟨5,[132,264,1025],[(34,384,29600),(66,386,29600),(514,396,44790),(4098,397,44790),(528,398,44790),(4112,399,44790),(544,400,44790),(2080,401,44790)],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3]⟩ (.node ⟨5,[132,264,528,1088,2049],[(34,624,43710),(4098,625,44790)],.direct 6 [0,4,3,2,2,4,3,5,1,4,0,1,5],.direct 6 [0,4,3,2,2,4,3,5,1,4,0,1,5]⟩ (.node ⟨6,[1104,130,768,2049,4128,16388],[],.direct 6 [2,1,3,4,0,3,1,0,4,0,2,5,5,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4112,16896],[(66,949,42920),(130,993,43130),(258,950,5120),(8194,988,44790),(40,993,14150),(72,950,44180),(264,949,6380),(8200,988,27150),(8224,934,44790),(8320,934,27150)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.direct 6 [0,3,1,4,2,4,3,2,1,2,1,0,0,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1025,2080,4098],[(24,559,43640),(264,550,44790),(272,527,44790),(528,558,30745),(320,536,44790)],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4],.direct 6 [0,2,3,1,3,2,5,4,5,2,1,0,4]⟩ (.node ⟨6,[1104,130,16416],[(513,709,3395),(2049,715,44790),(4097,716,23965),(8193,726,3395),(260,726,44790),(2052,736,44790),(264,715,3395),(520,741,44790),(2056,742,44790),(8200,736,3395),(768,716,14715),(4352,709,44790),(6144,741,14115)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.hitDisj [(1,6,[0,2,3,5,1,1,2,4,5,4,0,3,1,0,2]),(4,6,[0,2,0,4,1,1,2,3,4,3,0,5,5,0,2]),(8,6,[4,0,2,0,1,1,0,3,2,3,2,5,5,4,0])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1040,2176,4352,8200,16386],[(513,1087,31725),(36,1088,31520)],.direct 5 [4,0,3,1,2,2,1,0,3,4,3,1,2,0,4],.direct 5 [4,0,3,1,2,2,1,0,3,4,3,1,2,0,4]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,264,1088],[(48,226,36120),(528,224,44790),(544,224,29665)],.direct 6 [0,1,2,3,4,5,4,3,4,5,2],.direct 6 [0,1,2,3,4,5,4,3,4,5,2]⟩ (.node ⟨5,[168,20,320,2049],[(514,496,44790),(4098,498,29600),(1536,498,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[132,258,528,1088,2080],[(4097,635,44790)],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5]⟩ (.node ⟨6,[130,1040,2052,4352,8224,16385],[],.direct 6 [0,1,2,4,3,3,4,2,1,5,0,4,3,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,4352,16416],[(513,1020,35060),(8193,1025,44790),(520,1033,35060),(8200,1022,31520)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,1088,2080],[(4097,574,43710),(24,598,44720),(528,598,44790),(4112,606,44790)],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5]⟩ (.node ⟨6,[1104,130,260,16416],[(513,841,44790),(2049,862,44790),(4097,859,44790),(8193,880,27145),(520,892,44790),(2056,893,3395),(8200,886,31520),(6144,894,27145)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 6 [4,1,2,3,0,3,1,0,5,0,2,4,4,3,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8200,16416],[(66,1112,17050),(130,1126,44790),(258,1067,31460),(640,1125,13625),(768,1064,31460)],.direct 6 [0,4,1,2,3,2,3,4,1,5,1,0,0,4,5],.direct 6 [0,4,1,2,3,2,3,4,1,5,1,0,0,4,5]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,96,528],[(1025,149,41850),(258,149,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨4,[132,1088],[(3,195,44790),(40,199,2975),(264,200,44790),(48,201,30680),(272,199,29665),(528,199,30720),(544,199,17050)],.direct 5 [0,0,1,2,3,4,3,2,2,4,1],.direct 5 [0,0,1,2,3,4,3,2,2,4,1]⟩ (.node ⟨5,[132,258,2080],[(1025,395,44790),(4097,422,43710),(24,462,44720),(1032,468,44790),(528,462,44790),(4112,469,44790),(1088,470,44790),(1536,468,44720)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨5,[20,160,264,1088,2049],[(514,620,44790),(4098,630,44790)],.direct 6 [0,5,3,2,4,1,3,3,5,4,2,1,0],.direct 6 [0,5,3,2,4,1,3,3,5,4,2,1,0]⟩ (.node ⟨6,[130,1028,2049,4112,8224,16896],[],.direct 5 [0,1,2,4,3,2,4,3,1,3,0,4,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2049,4098,8200],[(640,1004,23965),(768,1009,4805)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,258,1032],[(2049,560,44790),(4097,560,43680)],.direct 6 [0,1,2,3,3,1,5,4,3,1,0,2,4],.direct 6 [0,1,2,3,3,1,5,4,3,1,0,2,4]⟩ (.node ⟨6,[1104,16420,130,2056],[(513,810,44790),(4097,812,44790),(8193,814,44790),(768,815,25800),(4352,821,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4128,8194,16388],[(80,1073,27010),(144,1094,27010),(528,1089,27010),(640,1114,2950),(768,1109,33030)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,2080],[(1025,282,44790),(4097,289,43640),(66,305,43640),(258,310,44790),(514,314,30750),(4098,319,44790),(24,324,30710),(264,315,44790),(1032,326,44790),(272,298,44790),(528,304,30745),(4112,327,44790),(320,307,44790),(1088,328,44790),(1536,325,43640)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.hitDisj [(1,5,[0,3,0,4,4,3,1,2,4,3,1,0,2]),(2,5,[0,0,2,1,2,1,4,1,3,2,4,3,0]),(8,6,[0,5,2,0,4,1,5,1,3,2,0,3,4]),(16,5,[0,3,1,2,0,2,3,2,3,4,4,1,0])]⟩ (.node ⟨5,[168,20,1536,2304],[(4097,513,44790),(66,516,44790),(4098,520,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[20,160,264,1088,2049,4098],[],.direct 6 [0,2,1,3,4,2,5,5,4,2,3,1,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,4128,8200],[(513,1016,27145),(16385,1026,44790),(768,1025,31520),(16896,1041,44790)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,514,1025,2304],[],.direct 6 [0,5,3,1,4,2,3,3,4,2,1,0,5],.direct 6 [0,5,3,1,4,2,3,3,4,2,1,0,5]⟩ (.node ⟨6,[1025,2052,4098,16896],[(40,921,1895),(72,929,28700),(264,916,6380),(8200,931,44790),(48,925,1895),(80,946,35180),(144,939,42920),(8224,954,44790),(8320,915,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,258,520,2049,8320],[],.direct 6 [3,2,0,4,1,1,2,0,4,5,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub23 : BTree Row := .node ⟨1,[68,130,257],[(24,31,44790),(40,31,41850),(48,31,20925)],.direct 6 [0,1,2,3,4,5,3,4,5],.direct 6 [0,1,2,3,4,5,3,4,5]⟩ (.node ⟨2,[12,18,513],[(288,45,38310),(192,45,44790)],.direct 6 [0,2,3,4,5,3,2,5,4,1],.direct 6 [0,2,3,4,5,3,2,5,4,1]⟩ (.node ⟨3,[80,136],[(513,103,41850),(1025,103,40770),(34,103,44790),(258,103,44760)],.direct 6 [0,1,4,2,3,1,4,5,2,3,0],.direct 6 [0,1,4,2,3,1,4,5,2,3,0]⟩ (.node ⟨3,[12,160,258,513],[(80,168,41850),(1088,169,44790)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨5,[168,20,514],[(1025,346,44790),(2049,340,44790),(4097,353,44790),(320,366,44790),(1088,367,44790),(2304,368,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,4,5,0,3],.direct 6 [0,2,4,1,1,2,5,3,1,4,5,0,3]⟩ (.node ⟨5,[168,20,1088,2304,4098],[],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨6,[1104,130,264,6144,8224,16385],[],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4112,16416],[(66,947,42920),(130,986,17050),(258,916,31460),(8194,987,44790),(72,953,44180),(264,949,31460),(520,964,44180),(8200,982,44790),(640,984,22830),(8320,911,44790),(768,940,31460)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.direct 6 [0,3,1,4,2,2,4,3,1,5,1,0,0,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1025,4112],[(34,525,44785),(514,530,30750),(40,540,29600),(544,542,36145),(2080,543,44790)],.direct 6 [0,4,2,5,2,5,1,3,4,2,1,0,3],.direct 6 [0,4,2,5,2,5,1,3,4,2,1,0,3]⟩ (.node ⟨6,[1025,16896],[(66,675,30100),(130,680,33945),(258,670,20985),(4098,668,27150),(8194,675,2255),(36,675,30120),(132,670,8375),(260,684,22165),(2052,678,37890),(40,680,8745),(72,670,8385),(264,675,11200),(2056,668,44790),(8200,675,33755),(48,670,20975),(80,684,4525),(144,675,11220),(4112,678,11430),(4128,668,27145),(8224,675,2265),(2112,678,37875),(2176,668,44785),(8320,675,33765),(4352,678,11415),(6144,682,44790)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.split 0 (.hitDisj [(8322,4,[0,0,3,2,1,3,1,0,2,2,1,0,0,0,3])]) (.hitDisj [(2,6,[0,0,5,4,1,4,3,1,2,1,3,5,2,4,0]),(4,6,[1,5,0,3,2,3,5,2,0,2,0,4,4,3,1]),(8,6,[0,3,5,0,2,1,2,4,3,0,2,4,3,1,5]),(16,6,[0,3,2,5,0,2,1,3,5,0,1,4,4,3,2])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,520,6144,16416],[(8193,1058,41850),(260,1058,44790)],.direct 6 [2,1,5,3,0,4,1,0,5,0,2,3,4,2,1],.direct 6 [2,1,5,3,0,4,1,0,5,0,2,3,4,2,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,264,1056],[(3,213,44790),(80,219,36120),(528,220,44790)],.direct 5 [0,0,1,2,4,2,1,3,3,4,1],.direct 5 [0,0,1,2,4,2,1,3,3,4,1]⟩ (.node ⟨5,[132,2080,4112],[(1025,412,44790),(66,465,43640),(258,469,44790),(514,476,30750),(264,476,29600),(1032,488,44790),(320,465,44790),(1088,489,44790),(1536,488,43640)],.direct 6 [0,3,1,2,5,2,3,2,3,4,4,1,0],.direct 6 [0,3,1,2,5,2,3,2,3,4,4,1,0]⟩ (.node ⟨5,[132,264,1088,2049,4112],[(34,632,29600),(514,626,30750),(544,632,44790)],.direct 6 [0,5,4,2,4,5,3,3,1,4,2,1,0],.direct 6 [0,5,4,2,4,5,3,3,1,4,2,1,0]⟩ (.node ⟨6,[130,1028,2056,4112,8193,16448],[],.direct 5 [0,1,2,3,4,3,4,2,1,0,4,2,1,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,8224,16896],[(260,1015,44790),(264,1021,31940),(4352,1021,8415)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1032,4098],[(2049,580,44790),(528,595,36145),(544,598,36145),(2080,599,44790)],.direct 6 [0,1,2,3,3,5,1,4,3,5,0,2,4],.direct 6 [0,1,2,3,3,5,1,4,3,5,0,2,4]⟩ (.node ⟨6,[1104,130,4352,16388],[(513,852,44790),(2049,851,44790),(8193,855,2285),(40,856,8415),(520,836,15970),(2056,845,44790),(8200,853,2285),(8224,854,15135)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4128,8194,16385],[(264,1121,42355),(520,1087,22905),(144,1121,22195),(528,1087,41625),(640,1087,22195),(768,1087,42355)],.direct 6 [0,1,2,3,4,3,1,2,5,5,0,2,4,0,1],.direct 6 [0,1,2,3,4,3,1,2,5,5,0,2,4,0,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[34,80,136],[(513,139,43710),(1025,139,44790)],.direct 6 [1,0,3,3,4,2,2,5,0,4,1],.direct 6 [1,0,3,3,4,2,2,5,0,4,1]⟩ (.node ⟨3,[12,160,258,528,1025],[],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[20,160,258],[(1025,382,44790),(2049,413,44790),(4097,413,43680),(1032,438,44790),(1088,438,43705),(1536,438,44725)],.direct 6 [0,1,2,3,3,1,2,2,3,1,0,4,5],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,0,5]⟩ (.node ⟨5,[132,264,528,1025,2080],[(66,620,38240),(4098,627,44790)],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0]⟩ (.node ⟨6,[130,1028,2049,4352,8200,16416],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,4354,16420,2049,8200],[(640,1003,21930)],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,1088,2049],[(24,535,44720),(40,572,43640),(528,535,44790),(4112,574,44790),(544,572,43710)],.direct 6 [0,2,1,4,4,2,3,3,4,2,0,1,5],.direct 6 [0,2,1,4,4,2,3,3,4,2,0,1,5]⟩ (.node ⟨6,[1025,2052,4112],[(66,782,42920),(130,792,12560),(258,761,31460),(8194,774,44790),(16386,766,44790),(40,792,31460),(72,761,12560),(264,782,6380),(520,766,27150),(8200,774,27150),(8224,755,44790),(16416,775,44790),(16448,768,44790),(640,775,27150),(8320,755,27150),(768,768,27150),(16896,790,44790)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.hitDisj [(2,6,[0,0,1,5,2,5,2,3,1,4,1,0,0,3,4]),(8,6,[0,5,1,0,2,3,2,5,1,4,1,0,0,3,4]),(32,6,[2,4,0,3,1,0,4,1,5,5,0,2,2,3,4])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8320,16386],[(40,1066,42130),(72,1070,16690),(264,1101,29630),(520,1096,24490),(768,1104,24490)],.direct 6 [0,1,2,4,3,5,4,3,1,0,2,4,1,5,0],.direct 6 [0,1,2,4,3,5,4,3,1,0,2,4,1,5,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,322],[(532,250,44790),(1025,251,44790),(2049,251,38240),(4097,251,29640),(20,252,44790),(516,252,29640),(2052,253,38240),(528,252,38240),(4112,253,29640),(1536,253,44790)],.direct 6 [0,1,3,2,5,1,3,3,2,1,0,4,5],.hitDisj [(1,5,[0,0,2,1,4,0,2,2,3,0,1,3,4]),(4,5,[1,2,0,3,3,2,0,4,3,2,0,1,4]),(16,5,[1,2,3,0,0,2,3,3,4,2,0,4,1]),(512,5,[1,0,3,2,2,4,3,3,2,0,1,4,0])]⟩ (.node ⟨5,[168,1025,2052,4112],[(66,499,38305),(258,504,43680),(514,509,38305),(320,515,29600)],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3]⟩ (.node ⟨5,[168,20,320,1536,2049,4098],[],.direct 6 [0,4,3,1,5,2,3,3,4,5,1,2,0],.direct 0 []⟩ (.node ⟨6,[130,1025,2052,4352,8200,16448],[],.direct 6 [0,1,2,3,4,5,4,2,3,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,4097,16416],[(260,1038,44790),(768,1043,23965)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1032,4112],[(2049,584,44790),(66,601,43645),(258,602,43710),(320,602,36145),(2304,614,44790)],.direct 6 [0,3,1,2,1,2,5,2,4,1,0,4,3],.direct 6 [0,3,1,2,1,2,5,2,4,1,0,4,3]⟩ (.node ⟨6,[1104,130,2056,4128],[(513,842,27145),(8193,895,44790),(16385,842,44790),(260,898,44790),(16388,889,44790),(768,889,27145),(16896,904,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [2,1,4,3,0,0,1,4,3,3,2,4,5,2,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[130,1025,4112,8224,16388],[(72,1130,29640),(264,1130,44760),(520,1130,29670),(2056,1130,44790),(2112,1132,44790),(768,1132,29670)],.direct 6 [0,1,2,4,3,4,3,2,1,5,3,2,1,0,5],.direct 6 [0,1,2,4,3,4,3,2,1,5,3,2,1,0,5]⟩ (.leaf) (.leaf)))))) (.node ⟨3,[136],[(513,63,43680),(1025,63,44790),(34,63,40740),(258,63,41850),(20,67,43710),(68,67,44760),(80,71,44790),(272,72,41850),(528,72,43680),(96,72,40740),(1088,72,44790)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨3,[12,34,513],[(80,137,44790),(272,138,44790),(1088,138,41850)],.direct 6 [0,1,4,5,3,2,2,4,1,3,0],.direct 6 [0,1,4,5,3,2,2,4,1,3,0]⟩ (.node ⟨3,[12,160,258,528],[(1025,167,44790),(1088,172,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[132,1025,2304],[(34,385,44750),(66,387,43640),(514,397,43640),(4098,402,44790),(24,403,43640),(40,404,29630),(528,405,30745),(4112,406,43640),(544,407,44790)],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3]⟩ (.node ⟨5,[132,258,528,1088,2049],[(40,622,38240)],.direct 6 [0,2,1,5,3,2,4,4,5,2,0,1,3],.direct 6 [0,2,1,5,3,2,4,4,5,2,0,1,3]⟩ (.node ⟨6,[1104,130,2052,4352,8193,16896],[],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8194,16416],[(72,971,28700),(264,993,29960),(520,922,8585),(80,987,2045),(144,975,41835),(528,994,42265),(4112,987,44790),(640,980,42265),(768,922,42265),(4352,971,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,5,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1025,2304],[(66,532,43645),(4098,554,44790),(24,556,44760),(4112,559,44790)],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0]⟩ (.node ⟨6,[1104,130,2056],[(513,706,30265),(4097,718,27145),(8193,727,44790),(16385,710,44790),(36,713,30685),(260,731,44790),(16388,738,44790),(4128,743,44790),(8224,723,15135),(16416,742,44790),(768,724,27145),(4352,732,27145),(16896,744,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.hitDisj [(1,6,[0,3,5,4,1,4,2,1,3,1,0,2,3,0,5]),(4,6,[5,4,0,3,1,3,2,1,0,1,0,2,5,3,4]),(32,6,[4,3,2,1,0,0,3,0,5,5,2,4,4,1,3])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8200,16386],[(640,1089,24490),(768,1090,37665)],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,320,544],[(1032,226,29665)],.direct 6 [0,1,2,3,5,3,2,4,4,5,2],.direct 6 [0,1,2,3,5,3,2,4,4,5,2]⟩ (.node ⟨5,[168,20,1088,2049],[(258,494,44790),(514,497,44790),(4098,499,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[132,320,1032,2080,4098],[(528,636,36145)],.direct 6 [0,1,2,3,3,5,1,4,3,5,0,2,4],.direct 6 [0,1,2,3,3,5,1,4,3,5,0,2,4]⟩ (.node ⟨6,[130,1025,2052,4112,8224,16448],[],.direct 6 [0,1,2,4,3,5,3,2,4,4,3,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,8224,16385],[(260,1028,4385),(768,1034,27145),(4352,1016,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,514,1088],[(2049,547,38240),(4097,547,36150),(4112,607,36150),(2080,607,44790)],.direct 6 [0,1,2,3,2,3,1,3,1,2,0,5,4],.direct 6 [0,1,2,3,2,3,1,3,1,2,0,5,4]⟩ (.node ⟨6,[1104,130,2056,8193],[(36,861,30685),(260,881,44790),(16388,889,15970),(4128,895,44790),(16416,893,44790),(768,888,27145),(4352,885,27145),(16896,896,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [2,1,4,3,0,3,1,0,4,0,2,5,5,3,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4098,8224,16448],[(132,1073,13155),(260,1128,38130),(144,1107,2945),(528,1097,8600),(640,1095,8600),(768,1125,8600)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[12,160,528],[(1025,150,44790),(258,151,44790),(1088,162,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨4,[132,1032],[(3,196,44790),(48,201,30685),(80,202,43680),(272,202,44790),(528,201,29665),(544,200,36080),(320,203,44790)],.direct 5 [0,0,1,2,3,3,1,2,2,3,1],.direct 4 [0,0,1,2,3,3,1,2,2,3,1]⟩ (.node ⟨5,[132,258,1088],[(2049,423,44790),(4097,423,43710),(24,456,44720),(40,456,43640),(528,456,44790),(4112,470,43710),(544,456,43710),(2080,470,44790)],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5]⟩ (.node ⟨5,[20,160,264,1536,2049],[(66,619,44750),(4098,631,44790)],.direct 6 [0,5,4,2,3,1,4,4,5,3,2,1,0],.direct 6 [0,5,4,2,3,1,4,4,5,3,2,1,0]⟩ (.node ⟨6,[130,1025,2056,4112,8224,16448],[],.direct 6 [0,1,4,2,3,5,1,3,4,3,4,0,0,2,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2056,4352,8320],[(513,1006,6855)],.direct 5 [4,2,0,3,1,3,2,1,0,1,0,4,4,3,2],.direct 5 [4,2,0,3,1,3,2,1,0,1,0,4,4,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,258,544],[(1025,523,44790),(2049,528,44790),(4097,539,44790),(1088,585,44790)],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,0,5],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,0,5]⟩ (.node ⟨6,[1104,16420,2056,4098],[(513,808,21565),(8193,819,44790),(640,818,21565),(8320,822,39430),(768,816,4805)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8320,16416],[(72,1080,14420),(264,1073,44370),(520,1115,14420),(80,1106,34095),(528,1112,14850),(768,1081,44370)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,1088],[(2049,291,44790),(4097,291,43640),(34,299,44750),(258,311,44790),(514,314,43640),(4098,321,43640),(24,317,43640),(40,302,29630),(264,314,44790),(272,299,43705),(528,302,30745),(4112,328,43640),(544,317,44790),(2080,328,44790),(2304,321,44790)],.direct 6 [0,3,1,4,4,5,2,2,4,5,0,1,3],.hitDisj [(1,5,[0,3,4,0,4,1,3,2,3,4,0,1,2]),(2,6,[0,0,1,5,3,2,1,5,4,2,0,4,3]),(8,5,[0,3,2,0,2,4,3,1,3,2,0,4,1]),(16,5,[0,3,1,2,0,2,3,2,3,4,4,1,0])]⟩ (.node ⟨5,[168,68,272,514],[(1025,505,44790),(2049,505,38305),(4097,505,36085)],.direct 6 [0,2,4,1,4,2,3,3,5,4,1,5,0],.direct 6 [0,2,4,1,4,2,3,3,5,4,1,5,0]⟩ (.node ⟨5,[20,160,264,1536,2049,4098],[],.direct 6 [0,2,1,3,4,2,5,5,4,2,3,1,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,4352,8193],[(40,1054,35060),(520,1025,27145),(16416,1025,44790),(16896,1047,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,320,1025,4098],[],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,5,0],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,5,0]⟩ (.node ⟨6,[1025,2056,4128,16896],[(66,909,15050),(130,918,28920),(258,925,7280),(8194,937,44790),(132,925,28705),(260,948,35185),(80,952,11610),(144,909,28920),(8320,937,27145)],.direct 5 [0,3,2,1,4,1,3,4,2,4,2,0,0,1,3],.direct 6 [0,3,2,1,5,1,3,5,2,0,2,4,4,1,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,2049,8224,16896],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub24 : BTree Row := .node ⟨1,[24,130,257],[(68,31,44790)],.direct 6 [0,1,2,5,3,4,2,3,4],.direct 6 [0,1,2,5,3,4,2,3,4]⟩ (.node ⟨2,[12,144,513],[(66,46,44515),(258,47,44790),(288,46,44790)],.direct 6 [0,4,2,3,4,5,3,2,5,1],.direct 6 [0,4,2,3,4,5,3,2,5,1]⟩ (.node ⟨3,[136,1088],[(513,105,44790),(34,106,43680),(258,104,44790),(20,113,40770),(272,120,44790),(528,121,44790)],.direct 5 [0,1,3,2,3,1,3,4,2,4,0],.direct 5 [0,1,3,2,3,1,3,4,2,4,0]⟩ (.node ⟨3,[12,258,513,1088],[(160,169,44790)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨5,[168,20,4098],[(1025,347,44790),(2049,341,44790),(320,369,29600),(1088,370,44790),(2304,371,44790),(1536,372,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,2,5,4,0],.direct 6 [0,2,3,1,1,2,3,3,1,5,5,4,0]⟩ (.node ⟨5,[168,20,1536,2304,4098],[],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨6,[1104,130,2049,4352,8200,16388],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8200,16416],[(66,951,29960),(130,976,28700),(258,939,30170),(4098,927,44790),(80,983,37700),(144,914,44355),(528,986,42265),(4112,982,44790),(640,983,42265),(768,912,42265),(4352,941,44790)],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0],.direct 6 [0,3,1,2,4,2,4,3,1,5,1,0,0,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,528,2049],[(40,537,38240),(1032,542,44790),(1088,535,44790)],.direct 6 [0,2,1,5,3,2,4,4,5,2,0,1,3],.direct 6 [0,2,1,5,3,2,4,4,5,2,0,1,3]⟩ (.node ⟨6,[1025,16388],[(66,678,24470),(130,681,21150),(258,679,34110),(4098,669,44790),(8194,670,42270),(40,680,34110),(72,671,24470),(264,677,34110),(520,677,42270),(2056,671,42270),(8200,680,42270),(48,670,34110),(80,678,8780),(144,669,21150),(528,679,29670),(4112,681,44790),(4128,670,8780),(8224,684,42270),(2112,685,42270),(640,679,8780),(2176,678,42270),(8320,670,24470),(768,686,42270),(4352,679,24470),(6144,678,34110)],.direct 5 [0,2,1,3,4,4,3,2,1,0,1,3,4,2,0],.split 0 (.hitDisj [(8322,4,[0,0,1,2,3,3,2,0,1,0,1,2,3,0,0])]) (.hitDisj [(2,6,[2,0,1,5,4,5,0,3,1,4,1,2,2,3,0]),(8,6,[0,5,1,0,2,1,2,4,3,0,2,4,3,5,0]),(16,6,[1,4,2,5,0,2,0,3,4,1,0,3,4,5,1]),(32,6,[1,4,0,2,3,0,2,4,5,5,0,2,3,4,1])])⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2056,4128,16896],[(8193,1059,44790),(260,1061,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,264,1088],[(3,214,44790),(48,221,36120),(528,219,44790),(544,219,29665)],.direct 5 [0,0,1,2,3,4,3,2,3,4,1],.direct 5 [0,0,1,2,3,4,3,2,3,4,1]⟩ (.node ⟨5,[132,1088,2080],[(4097,436,43640),(258,470,44790),(514,475,30750),(4098,486,44790),(24,482,30710),(264,476,44790),(272,449,43705),(528,455,30745),(4112,489,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4]⟩ (.node ⟨5,[132,544,1032,2049,4112],[(66,629,43645),(258,634,43710),(320,634,36145)],.direct 6 [0,5,1,2,2,5,4,4,2,3,3,1,0],.direct 6 [0,5,1,2,2,5,4,4,2,3,3,1,0]⟩ (.node ⟨6,[130,1028,2056,4112,8193,16896],[],.direct 6 [0,1,2,3,4,3,5,2,1,4,0,2,1,3,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,4128,16385],[(2052,1023,22270)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,528,1088],[(2049,535,44790),(4097,572,44790),(40,596,36150),(2080,598,44790)],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5],.direct 6 [0,1,2,4,4,1,3,3,4,1,0,2,5]⟩ (.node ⟨6,[1104,130,264,4097],[(36,857,18040),(2052,858,35060),(16388,857,44790),(8224,858,15135),(16416,857,23965),(16896,858,2975)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 6 [2,3,4,1,0,4,1,0,3,0,2,1,3,5,4]⟩ (.leaf) (.leaf)) (.node ⟨6,[130,1028,4112,8224,16385],[(72,1116,24460),(264,1088,21090),(520,1088,29670),(2056,1116,44790),(2112,1121,44790),(768,1122,29670)],.direct 5 [0,1,2,4,3,2,4,3,1,3,0,4,1,0,2],.direct 5 [0,1,2,4,3,2,4,3,1,3,0,4,1,0,2]⟩ (.leaf) (.leaf))))) (.node ⟨3,[136,258,1088],[(513,141,44790),(20,144,40770),(528,157,44790)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨3,[12,34,80,640,1025],[],.direct 6 [0,1,4,3,4,2,2,5,1,0,3],.direct 6 [0,1,4,3,4,2,2,5,1,0,3]⟩ (.node ⟨5,[20,160,264],[(1025,383,44790),(2049,415,44790),(4097,389,44790),(66,439,44750),(514,440,44790),(4098,441,44790),(1088,442,44790),(1536,443,44790)],.direct 6 [0,4,1,2,3,2,1,1,3,5,5,0,4],.direct 6 [0,4,1,2,3,2,1,1,3,5,5,0,4]⟩ (.node ⟨5,[132,264,544,1025,4112],[(66,619,36080)],.direct 6 [0,4,2,1,2,3,4,3,4,2,1,5,0],.direct 6 [0,4,2,1,2,3,4,3,4,2,1,5,0]⟩ (.node ⟨6,[130,1025,2052,4128,8200,16448],[],.direct 6 [0,1,2,3,4,5,4,2,3,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2176,4352,8193],[(520,1004,6855)],.direct 5 [3,4,0,2,1,1,2,4,0,3,0,2,1,4,3],.direct 5 [3,4,0,2,1,1,2,4,0,3,0,2,1,4,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1536,2049],[(34,567,44785),(4098,575,44790),(24,538,38310),(40,561,29600),(4112,576,44790)],.direct 6 [0,5,3,4,3,4,2,4,1,3,2,1,0],.direct 6 [0,5,3,4,3,4,2,4,1,3,2,1,0]⟩ (.node ⟨6,[1025,2052,8194],[(40,793,29960),(72,791,28700),(264,792,25730),(520,749,42270),(48,749,25720),(80,786,25730),(144,771,24460),(528,794,42270),(4112,774,44790),(4128,792,44790),(16416,791,44790),(16448,795,44790),(640,771,42265),(768,774,25730),(4352,796,44790),(16896,786,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.hitDisj [(8,6,[0,2,3,0,4,5,2,4,3,4,1,0,0,1,5]),(16,6,[1,2,3,5,0,3,0,2,4,4,0,1,1,5,3]),(32,6,[1,2,0,4,3,0,5,3,0,3,0,4,2,1,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4352,8194,16896],[(40,1070,21825),(72,1070,39835),(48,1070,7075),(80,1070,33885)],.direct 6 [3,0,1,2,4,4,5,0,2,2,3,1,4,3,5],.direct 6 [3,0,1,2,4,4,5,0,2,2,3,1,4,3,5]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,1025],[(66,254,38305),(258,255,43680),(514,256,38305),(4098,257,43680),(20,255,44790),(68,256,36085),(516,254,36085),(2052,257,44790),(272,258,44790),(528,259,30710),(4112,260,43680),(320,259,29600),(2304,260,44790)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.hitDisj [(2,5,[0,0,3,2,2,1,3,3,2,4,4,1,0]),(4,5,[0,3,0,2,2,3,4,1,2,3,4,0,1]),(16,5,[0,2,3,1,0,2,3,3,4,2,1,4,0]),(64,6,[0,5,1,2,4,3,0,1,4,5,2,3,0])]⟩ (.node ⟨5,[168,20,2304,4097],[(66,514,38305),(514,511,44790),(1088,515,44790),(1536,513,44790)],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3]⟩ (.node ⟨5,[168,272,514,1088,2052,4097],[],.direct 6 [0,2,4,1,4,2,5,3,5,4,1,0,3],.direct 0 []⟩ (.node ⟨6,[130,1088,2052,4112,8193,16416],[],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,4097,16416],[(264,1035,22270),(520,1017,22270),(8200,1022,44790),(768,1018,35060)],.direct 6 [2,1,3,4,0,0,1,3,5,5,2,4,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,5,5,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2080,4112],[(66,604,43640),(258,605,44790),(514,609,30750),(320,603,44790)],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3]⟩ (.node ⟨6,[1104,130,2056,16896],[(4097,878,27145),(8193,896,44790),(36,860,13065),(260,899,44790),(4128,904,44790),(8224,878,13065),(4352,860,27145)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,2180,16897,258,4128,8200],[],.direct 6 [0,3,1,4,2,4,3,2,1,2,1,0,0,5,3],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[1032],[(513,66,40740),(34,65,40740),(258,64,40740),(20,69,43710),(68,68,44760),(132,70,40740),(80,72,44760),(272,73,44760),(528,74,40740),(96,73,40740),(160,75,44790),(640,76,41850)],.direct 5 [0,1,3,2,3,1,3,4,2,4,0],.direct 5 [0,1,3,2,3,1,3,4,2,4,0]⟩ (.node ⟨3,[136,258,1025],[(20,133,40770),(68,133,44760),(80,139,44760),(528,140,44790),(96,140,41850)],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨3,[12,34,80,640],[(1025,168,44790)],.direct 6 [1,0,3,4,3,2,2,4,0,1,5],.direct 6 [1,0,3,4,3,2,2,4,0,1,5]⟩ (.node ⟨5,[132,544,1025],[(66,388,43645),(258,394,43710),(4098,403,44790),(24,408,44760),(264,400,44790),(272,384,29665),(4112,409,44790),(320,392,36145),(2304,407,44790)],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0],.direct 6 [0,4,2,3,5,3,4,3,4,1,1,2,0]⟩ (.node ⟨5,[132,320,1025,2080,4098],[(24,623,44760),(528,625,36145)],.direct 6 [0,2,3,4,5,4,1,4,2,5,1,3,0],.direct 6 [0,2,3,4,5,4,1,4,2,5,1,3,0]⟩ (.node ⟨6,[1104,130,2049,4128,8200,16896],[],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4128,8194],[(72,993,7030),(264,972,17025),(520,921,27145),(80,986,23705),(144,945,23705),(528,994,27145),(16448,970,44790),(640,979,27145),(768,974,27145),(16896,955,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,320,1025],[(34,544,38280),(514,537,44790),(4098,556,43705),(544,537,43705),(2080,556,44790)],.direct 6 [0,4,2,1,3,4,2,2,3,4,1,0,5],.direct 6 [0,4,2,1,3,4,2,2,3,4,1,0,5]⟩ (.node ⟨6,[1104,130,16896],[(2049,721,44790),(4097,721,27145),(8193,728,44790),(36,717,30685),(260,733,44790),(2052,717,22270),(40,740,13065),(264,717,31940),(2056,744,44790),(8200,721,2975),(4128,744,27145),(8224,721,13065),(4352,717,8415),(6144,740,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.hitDisj [(1,6,[0,5,0,4,1,4,2,1,5,1,0,3,3,4,2]),(4,6,[4,2,0,5,1,3,2,1,0,1,0,4,3,5,2]),(8,6,[4,0,5,0,1,3,0,5,2,1,2,4,4,3,0])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8194,16448],[(40,1091,42130),(264,1092,29630),(520,1090,3645),(640,1064,12560),(768,1087,3645)],.direct 6 [0,1,2,4,3,4,3,5,2,5,2,0,0,4,1],.direct 6 [0,1,2,4,3,4,3,5,2,5,2,0,0,4,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,272,1032],[(544,224,36080)],.direct 5 [0,1,2,3,4,4,2,3,3,4,2],.direct 5 [0,1,2,3,4,4,2,3,3,4,2]⟩ (.node ⟨5,[168,20,1536,2049],[(66,493,38305),(258,495,43680),(4098,500,44790),(320,498,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,4,0,2,5],.direct 6 [0,4,3,1,1,2,3,3,1,4,0,2,5]⟩ (.node ⟨5,[132,320,1536,2080,4098],[(24,637,38310)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨6,[130,1025,2056,4352,8224,16388],[],.direct 6 [0,1,2,3,4,5,4,2,1,0,4,2,5,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,513,8200,16388],[(4128,1034,44790),(4352,1031,2285),(6144,1031,5495)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1536,4098],[(2049,577,44790),(2080,608,44790)],.direct 6 [0,1,2,3,2,4,1,4,1,2,3,5,0],.direct 6 [0,1,2,3,2,4,1,4,1,2,3,5,0]⟩ (.node ⟨6,[1104,130,8193,16896],[(36,873,30685),(260,882,44790),(2052,873,22270),(40,891,13065),(264,873,31940),(2056,896,44790),(4128,896,27145),(4352,873,8415),(6144,891,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [2,1,4,3,0,3,1,0,4,0,2,5,5,3,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4352,8194,16385],[(40,1082,21135),(72,1074,21135),(520,1125,5525),(48,1074,34815),(80,1082,34815),(528,1125,31805)],.direct 6 [0,1,2,3,4,5,1,4,3,3,0,2,5,0,1],.direct 6 [0,1,2,3,4,5,1,4,3,3,0,2,5,0,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[136,272,1088],[(513,158,44790),(34,158,41850)],.direct 5 [0,1,3,2,3,4,3,4,1,0,2],.direct 5 [0,1,3,2,3,4,3,4,1,0,2]⟩ (.node ⟨4,[132,1056],[(3,197,44790),(264,199,44790),(80,202,44750),(272,204,44790),(528,199,29600),(320,202,29665)],.direct 5 [0,0,1,3,2,2,1,3,3,2,1],.direct 4 [0,0,1,3,2,2,1,3,3,2,1]⟩ (.node ⟨5,[132,264,514],[(1025,396,44790),(2049,396,30750),(4097,396,36150),(4112,471,36150),(2080,471,30750),(1088,471,44790)],.direct 6 [0,1,2,3,2,3,1,3,1,2,0,4,5],.direct 6 [0,1,2,3,2,4,1,3,1,2,0,4,5]⟩ (.node ⟨5,[132,264,544,2049,4112],[(66,624,36080),(1088,632,44790)],.direct 6 [0,4,1,2,2,5,4,5,4,3,3,1,0],.direct 6 [0,4,1,2,2,5,4,5,4,3,3,1,0]⟩ (.node ⟨6,[130,1040,2052,4352,8193,16896],[],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,264,2049],[],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,514],[(1025,524,44790),(2049,529,44790),(4097,529,43640),(1088,586,44790)],.direct 6 [0,1,2,3,3,1,2,2,4,5,5,4,0],.direct 6 [0,1,2,3,3,1,2,2,4,5,5,4,0]⟩ (.node ⟨6,[1104,16420,2049,8200],[(130,813,44790),(258,823,39430),(4098,822,44790),(640,811,23965),(768,813,4805),(4352,822,4805)],.direct 5 [3,4,0,2,1,1,2,4,0,3,0,2,1,4,3],.direct 6 [3,4,0,2,1,1,2,4,0,3,0,2,5,4,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[130,1028,6144,8193,16416],[(72,1077,10535),(264,1080,37920),(520,1088,29600),(80,1111,7045),(528,1077,29670),(768,1080,19645)],.direct 5 [0,1,2,3,4,3,4,2,1,0,4,2,1,3,0],.direct 5 [0,1,2,3,4,3,4,2,1,0,4,2,1,3,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[1032,2052],[(4097,293,29670),(34,322,43680),(66,322,30720),(258,322,43710),(514,322,30750),(4098,329,44790),(272,328,44725),(528,328,38245),(4112,330,44790),(160,328,44785),(544,327,29665),(192,328,38305),(320,327,36145),(4224,330,44760)],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3],.hitDisj [(1,5,[0,2,3,4,3,4,0,4,1,3,0,1,2]),(2,5,[0,0,1,2,1,2,3,2,4,1,3,4,0]),(16,6,[0,3,1,2,0,2,5,5,4,1,0,4,3]),(32,5,[0,3,4,1,1,0,4,4,1,2,2,0,3])]⟩ (.node ⟨5,[168,272,514,1088],[(2049,506,38305),(4097,507,44790),(2052,521,44790)],.direct 6 [0,2,3,1,5,2,3,3,1,4,4,0,5],.direct 6 [0,2,3,1,5,2,3,3,1,4,4,0,5]⟩ (.node ⟨5,[132,264,544,1088,2049,4112],[],.direct 6 [0,5,4,2,4,1,3,3,5,4,2,1,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,4128,8193,16388],[(264,1038,18040),(520,1038,28615),(2056,1055,44790),(768,1056,14715)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,1025,2304,4098],[],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨6,[1025,2056,8320,16896],[(66,913,40970),(258,927,20985),(4098,910,27150),(36,941,29965),(260,947,20805),(48,949,20975),(80,951,20795),(4112,954,27150),(4128,937,27145),(4352,955,27145)],.direct 5 [0,4,3,1,2,1,4,2,3,2,3,0,0,1,4],.direct 6 [0,5,2,1,4,4,5,2,1,1,3,2,4,3,0]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2056,4352,8224,16385],[],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub25 : BTree Row := .node ⟨1,[68,130,288],[(24,32,44790)],.direct 6 [2,0,1,3,4,5,3,4,2],.direct 6 [2,0,1,3,4,5,3,4,2]⟩ (.node ⟨2,[12,192,513],[(18,45,44790),(258,46,38305),(48,46,44610),(288,45,44300)],.direct 6 [0,4,2,3,4,5,3,2,5,1],.direct 6 [0,4,2,3,4,5,3,2,5,1]⟩ (.node ⟨3,[160,1088],[(513,110,40770),(258,112,44790),(12,116,44790),(20,119,40770),(264,122,44790),(272,123,44760),(528,122,41820)],.direct 5 [0,1,3,3,4,2,2,3,1,4,0],.direct 5 [0,1,3,3,4,2,2,3,1,4,0]⟩ (.node ⟨3,[12,34,80,513],[],.direct 6 [0,1,4,5,3,2,2,4,1,3,0],.direct 6 [0,1,4,5,3,2,2,4,1,3,0]⟩ (.node ⟨5,[168,20,320],[(1025,348,44790),(2049,342,44790),(4097,348,29600),(514,366,44790),(4098,369,29600),(1536,369,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[168,272,514,1088,2052],[(4097,616,44790)],.direct 6 [0,2,3,1,5,2,3,3,1,4,4,0,5],.direct 6 [0,2,3,1,5,2,3,3,1,4,4,0,5]⟩ (.node ⟨6,[1104,130,513,4352,8224,16388],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4098,16448],[(40,985,20925),(264,940,20925),(520,963,20925),(8200,928,44790),(48,948,34095),(144,966,12560),(528,985,8765),(8224,966,44790),(640,928,12560),(8320,977,44790),(768,940,8765)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,5,3,4,2,4,2,0,0,5,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1025,2080],[(514,531,30750),(4098,536,44790),(24,538,44760),(528,541,36145),(4112,543,44790)],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0]⟩ (.node ⟨6,[1104,2180,16897],[(4354,687,44790),(8232,687,20670),(258,688,44790),(4098,688,33895),(8194,689,41850),(40,688,38305),(264,689,44790),(8200,688,41850),(4128,689,25730),(8224,688,20925),(4352,688,22395)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.hitDisj [(2,6,[2,0,3,5,1,4,0,1,3,1,3,2,4,5,0]),(8,6,[2,5,3,0,1,3,0,1,4,1,4,0,5,2,3]),(32,6,[2,4,0,3,1,0,3,1,5,1,2,3,5,4,0])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,2056,4128,8193,16386],[(132,1052,40740),(260,1062,44790),(640,1062,30685),(768,1052,14715)],.direct 6 [2,3,4,5,0,4,1,3,5,5,2,1,0,3,4],.direct 6 [2,3,4,5,0,4,1,3,5,5,2,1,0,3,4]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,320,544],[(3,215,44790),(1032,221,29665)],.direct 5 [0,0,1,2,4,2,1,3,3,4,1],.direct 5 [0,0,1,2,4,2,1,3,3,4,1]⟩ (.node ⟨5,[1032,2052,4098],[(272,489,43705),(528,489,30745),(160,489,44785),(544,489,29665),(192,489,38305),(320,489,36145)],.direct 6 [0,1,2,3,2,3,1,3,1,2,0,4,5],.direct 6 [0,1,2,3,2,3,1,3,4,2,0,4,5]⟩ (.node ⟨5,[20,136,258,544,1088],[(2049,619,44790),(4097,624,44790)],.direct 6 [0,1,2,3,3,4,2,2,3,5,0,4,1],.direct 6 [0,1,2,3,3,4,2,2,3,5,0,4,1]⟩ (.node ⟨6,[130,1028,2056,4128,8193,16448],[],.direct 5 [0,1,2,3,4,3,4,2,1,0,4,2,1,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,260,513,16416],[(2056,1024,3395),(8200,1025,3395),(6144,1026,30265)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,2080,4098],[(1025,536,44790),(24,597,38310),(1032,599,44790),(528,594,36145),(1536,600,44790)],.direct 6 [0,1,2,3,5,3,4,3,1,5,4,2,0],.direct 6 [0,1,2,3,5,3,4,3,1,5,4,2,0]⟩ (.node ⟨6,[1104,130,260,2049],[(40,840,22690),(520,859,27145),(8200,860,31520),(4128,861,44790),(8224,833,4385),(16416,862,44790),(16896,863,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4128,8194,16385],[(80,1104,41625),(144,1092,41625),(528,1090,41625),(640,1092,3790),(768,1104,3790)],.direct 6 [0,1,2,3,4,3,1,2,5,5,0,2,4,0,1],.direct 6 [0,1,2,3,4,3,1,2,5,5,0,2,4,0,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[136,513,1088],[(34,140,43680),(258,141,44790),(20,145,40770),(272,158,44790)],.direct 5 [0,1,4,3,4,1,4,2,3,2,0],.direct 5 [0,1,4,3,4,1,4,2,3,2,0]⟩ (.node ⟨3,[12,160,258,513,1088],[],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨5,[132,264,544],[(1025,400,44790),(2049,417,44790),(4097,384,44790),(66,439,36080),(4098,444,44790),(4112,445,44790),(1088,446,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨5,[132,264,1025,2080,4112],[(66,621,29600),(514,626,44790)],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0]⟩ (.node ⟨6,[130,1025,2052,4352,8200,16416],[],.direct 6 [0,1,2,3,4,5,1,2,3,3,4,0,0,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2176,4098,8193],[(264,1005,21565),(520,1006,25800),(768,1005,6855)],.direct 5 [3,4,0,2,1,1,2,4,0,3,0,2,1,4,3],.direct 5 [3,4,0,2,1,1,2,4,0,3,0,2,1,4,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1536,2049],[(34,569,29600),(66,541,29600),(4098,577,44790),(4112,578,29600)],.direct 6 [0,5,3,2,3,5,4,4,1,3,2,1,0],.direct 6 [0,5,3,2,3,5,4,4,1,3,2,1,0]⟩ (.node ⟨6,[1025,4112,16388],[(66,792,42920),(130,797,4940),(258,792,5120),(8194,773,44790),(40,793,44390),(72,781,24460),(264,781,39580),(520,781,29670),(2056,781,44790),(8200,794,44790),(8224,798,44790),(2112,799,44785),(640,792,41535),(2176,792,3735),(8320,773,39580),(768,799,29665)],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.hitDisj [(2,6,[0,0,2,4,3,1,5,3,2,3,2,5,0,4,1]),(8,6,[0,3,1,0,2,1,2,4,3,0,2,5,5,4,0]),(32,6,[2,3,0,4,1,0,5,1,0,1,0,5,2,4,3])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4128,8194,16896],[(132,1083,26965),(260,1104,38130),(80,1080,20490),(144,1070,15935)],.direct 5 [0,1,3,2,4,2,1,4,3,4,3,0,0,2,1],.direct 5 [0,1,3,2,4,2,1,4,3,4,3,0,0,2,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,20],[(1025,255,44790),(2049,254,44790),(4097,259,44790),(66,261,44790),(258,262,44790),(514,263,44790),(4098,264,44790),(320,265,44790),(1088,266,44790),(2304,267,44790),(1536,268,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.hitDisj [(1,5,[0,1,2,0,3,1,2,2,4,1,0,4,3]),(2,5,[1,0,3,2,2,0,3,3,2,4,4,0,1]),(64,5,[1,3,4,2,2,3,0,0,2,3,1,4,0]),(256,5,[1,2,3,0,4,2,3,3,0,2,0,1,4])]⟩ (.node ⟨5,[168,20,66,4097],[(2304,514,38305),(1536,514,44790)],.direct 6 [0,2,4,1,1,2,4,3,1,2,0,5,3],.direct 6 [0,2,4,1,1,2,4,3,1,2,0,5,3]⟩ (.node ⟨5,[168,20,514,1088,2304,4097],[],.direct 6 [0,2,4,1,1,2,4,3,1,5,5,0,3],.direct 0 []⟩ (.node ⟨6,[130,264,1025,2112,4112,16388],[],.direct 5 [0,1,2,3,4,3,4,2,1,0,4,2,1,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4128,8200],[(260,1039,31520),(16388,1044,44790),(768,1047,31520),(16896,1048,44790)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1088,2080,4112],[(258,606,44790),(514,610,30750),(264,610,44790)],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4]⟩ (.node ⟨6,[1104,2056,4128,8193],[(130,895,44790),(258,895,38240),(16386,905,44790),(132,895,40740),(260,905,40740),(16388,895,32540),(640,905,27145),(768,895,14715),(16896,895,13065)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [2,1,4,3,0,3,1,4,5,5,2,4,0,3,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,2180,16897,264,4128,8194],[],.direct 5 [0,3,1,4,2,4,3,2,1,2,1,0,0,4,3],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[140,1025],[(34,77,43680),(258,78,44790),(80,79,40740),(272,80,41850),(528,81,40740),(96,82,41850)],.direct 5 [0,1,2,3,2,4,2,4,1,0,3],.direct 5 [0,1,2,3,2,4,2,4,1,0,3]⟩ (.node ⟨3,[136,258,513],[(20,130,43710),(68,137,44760),(80,139,43680),(96,141,40740),(1088,141,44790)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨3,[12,272,513,1088],[(34,170,44790),(160,173,44790)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨5,[132,320,4097],[(34,389,44785),(514,390,30750),(24,410,38310),(40,383,29600),(1032,411,44790),(528,398,36145),(544,394,36145),(2080,404,44790),(1536,405,44790)],.direct 6 [0,4,2,5,5,4,2,1,3,4,0,3,1],.direct 6 [0,4,2,5,5,4,2,1,3,4,0,3,1]⟩ (.node ⟨5,[20,136,320,514,1025],[(2080,622,44790)],.direct 6 [0,2,3,4,4,2,3,3,4,1,1,0,5],.direct 6 [0,2,3,4,4,2,3,3,4,1,1,0,5]⟩ (.node ⟨6,[1104,130,260,6144,8193,16896],[],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1028,2176,4098,16416],[(513,979,30390),(8193,995,38130),(72,979,28700),(264,978,28910),(520,996,30390),(8200,979,13160),(80,995,14820),(528,979,14850),(768,978,30385)],.direct 6 [3,0,1,4,2,1,2,0,4,4,2,3,3,0,5],.direct 6 [3,0,1,4,2,1,2,0,4,4,2,3,3,0,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1025,4112],[(66,538,43645),(258,545,43710),(264,552,44790),(320,542,36145),(2304,559,44790)],.direct 6 [0,4,2,3,2,3,4,3,4,1,1,5,0],.direct 6 [0,4,2,3,2,3,4,3,4,1,1,5,0]⟩ (.node ⟨6,[1104,130,6144],[(513,707,30265),(8193,729,44790),(16385,707,16390),(36,714,30685),(260,734,44790),(16388,714,15970),(40,740,10545),(264,714,31940),(520,741,41850),(8200,707,31520),(8224,707,15135),(16416,741,14115),(768,714,14715),(16896,740,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.hitDisj [(1,6,[0,3,4,5,1,4,2,1,5,1,0,2,3,0,4]),(4,6,[0,4,0,5,1,3,2,1,4,1,0,2,4,5,3]),(8,6,[2,3,5,0,1,1,0,4,3,4,2,0,1,2,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8320,16416],[(66,1066,5595),(80,1085,39625),(528,1092,19830)],.direct 5 [0,4,3,1,2,1,4,2,3,2,3,0,0,1,4],.direct 5 [0,4,3,1,2,1,4,2,3,2,3,0,0,1,4]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,320,1032],[(48,226,43680),(528,226,44790),(544,226,29665)],.direct 5 [0,1,2,3,4,4,2,3,3,4,2],.direct 5 [0,1,2,3,4,4,2,3,3,4,2]⟩ (.node ⟨5,[168,20,258,1025],[],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5]⟩ (.node ⟨5,[20,136,544,1088,2304],[(4097,629,44790),(4098,637,44790)],.direct 6 [0,3,1,2,2,4,1,1,2,3,0,4,5],.direct 6 [0,3,1,2,2,4,1,1,2,3,0,4,5]⟩ (.node ⟨6,[130,1028,2112,4128,8193,16896],[],.direct 6 [0,1,2,3,4,3,4,2,1,0,4,2,1,3,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,264,4097,16388],[(8224,1035,4385)],.direct 6 [2,1,3,4,0,4,1,0,3,0,2,5,5,2,1],.direct 6 [2,1,3,4,0,4,1,0,3,0,2,5,5,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1088,4098],[(2049,578,44790),(528,594,44790),(544,589,44790),(2080,609,44790)],.direct 6 [0,1,2,3,5,4,1,4,1,5,3,2,0],.direct 6 [0,1,2,3,5,4,1,4,1,5,3,2,0]⟩ (.node ⟨6,[1104,130,6144,8193],[(36,867,30685),(260,883,44790),(16388,867,15970),(40,891,10545),(264,867,31940),(520,892,41850),(16416,892,14115),(768,867,14715),(16896,891,44790)],.direct 6 [2,1,4,5,0,0,1,3,5,5,2,4,0,3,1],.direct 6 [2,1,4,5,0,0,1,3,5,5,2,4,0,3,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8200,16448],[(130,1127,44790),(48,1108,12760),(144,1100,44760),(528,1129,37675),(640,1118,38070)],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0]⟩ (.leaf) (.leaf))))) (.node ⟨3,[136,528,1088],[(34,157,43680),(258,157,44790)],.direct 5 [0,1,3,2,3,4,3,4,1,0,2],.direct 5 [0,1,3,2,3,4,3,4,1,0,2]⟩ (.node ⟨4,[264,516],[(3,198,44790),(48,201,44785),(80,201,43705),(1056,201,44750),(1088,201,43670)],.direct 5 [0,0,1,2,3,2,1,4,3,4,1],.direct 5 [0,0,1,2,3,2,1,4,3,4,1]⟩ (.node ⟨5,[132,264,1536],[(2049,425,44790),(4097,397,29600),(34,444,29600),(66,451,29600),(4098,472,44790),(4112,473,29600),(2080,474,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨5,[132,264,544,2049,4098],[(1088,633,44790)],.direct 6 [0,2,1,3,5,3,2,3,2,4,4,1,0],.direct 6 [0,2,1,3,5,3,2,3,2,4,4,1,0]⟩ (.node ⟨6,[130,1028,2049,4352,8224,16896],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,520,2049],[(4352,1013,44790)],.direct 6 [3,2,0,4,1,1,2,0,4,5,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,5,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,4098],[(1025,525,44790),(2049,561,44790),(1088,587,44790),(1536,588,44790)],.direct 6 [0,1,2,3,3,1,2,2,5,1,4,5,0],.direct 6 [0,1,2,3,3,1,2,2,5,1,4,5,0]⟩ (.node ⟨6,[1104,16420,2056,4352],[(513,809,21565),(8193,819,4805),(130,821,44790),(8194,821,37820),(640,819,23965),(8320,823,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,4,0,2,1,1,2,4,0,3,0,5,1,4,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4128,8194,16448],[(132,1082,13505),(260,1105,39625),(144,1077,2945),(528,1093,28805),(640,1115,13155),(768,1078,39625)],.direct 5 [0,1,4,2,3,2,3,4,1,0,3,4,1,2,0],.direct 5 [0,1,4,2,3,2,3,4,1,0,3,4,1,2,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[1032,2080],[(4097,294,36150),(66,318,38270),(258,325,43710),(514,321,38240),(4098,330,43710),(20,318,44760),(68,316,29640),(132,326,44790),(516,319,29670),(272,321,44725),(528,325,30745),(4112,330,30745),(192,326,38305),(320,319,36145),(4224,331,44790)],.direct 6 [0,2,3,1,5,1,4,1,4,5,0,3,2],.hitDisj [(1,5,[0,2,4,3,4,3,0,3,1,4,0,1,2]),(2,5,[0,0,3,1,3,1,2,1,4,3,2,4,0]),(4,5,[0,4,0,2,3,2,4,2,4,1,1,0,3]),(16,5,[0,3,2,1,0,1,3,1,3,4,4,2,0])]⟩ (.node ⟨5,[168,272,2052,4098],[(1025,512,44790),(1088,522,44790),(1536,522,43680)],.direct 6 [0,2,4,1,4,2,5,3,1,2,5,0,3],.direct 6 [0,2,4,1,4,2,5,3,1,2,5,0,3]⟩ (.node ⟨5,[132,264,544,1088,2049,4098],[],.direct 6 [0,2,1,3,5,4,2,4,2,5,3,1,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2056,4128,16388],[(513,1028,15970),(8193,1055,44790),(768,1056,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,68,272,514,1025],[],.direct 6 [0,2,4,1,4,2,3,3,5,4,1,5,0],.direct 6 [0,2,4,1,4,2,3,3,5,4,1,5,0]⟩ (.node ⟨6,[1025,2052,4128,16896],[(66,937,8745),(130,922,22195),(258,943,5120),(8194,955,44790),(72,950,8745),(264,940,6380),(8200,916,44790),(80,953,8745),(144,912,22195),(8320,930,44790)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.direct 6 [0,2,1,3,4,3,2,4,1,4,1,0,0,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,4352,8200,16385],[],.direct 6 [2,1,3,4,0,5,1,0,3,0,2,4,5,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub26 : BTree Row := .node ⟨1,[24,68,130],[(257,31,44790),(288,32,44790)],.direct 6 [2,0,1,3,4,5,3,4,2],.direct 6 [2,0,1,3,4,5,3,4,2]⟩ (.node ⟨2,[12,18,192],[(513,45,44790),(288,48,44790)],.direct 5 [0,1,2,3,4,4,1,2,3,0],.direct 5 [0,1,2,3,4,4,1,2,3,0]⟩ (.node ⟨3,[160,272],[(513,109,44790),(1025,111,44790),(12,117,44790),(68,117,44760),(1032,123,44790),(1088,123,44760)],.direct 5 [0,1,2,4,2,1,2,3,4,3,0],.direct 5 [0,1,2,4,2,1,2,3,4,3,0]⟩ (.node ⟨3,[12,34,272,513],[(1088,170,44790)],.direct 6 [0,1,4,5,3,2,2,4,1,3,0],.direct 6 [0,1,4,5,3,2,2,4,1,3,0]⟩ (.node ⟨5,[168,20,1088],[(2049,343,44790),(4097,362,44790),(258,365,44790),(514,367,44790),(4098,370,44790),(2304,373,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[168,272,1088,2052,4098],[],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3],.direct 6 [0,2,4,1,4,2,5,3,5,2,1,0,3]⟩ (.node ⟨6,[1104,130,513,4128,8200,16388],[],.direct 6 [2,1,3,4,0,4,1,3,5,5,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,4098,8224,16448],[(132,950,8345),(260,983,1865),(2052,966,44790),(264,938,29630),(520,987,8415),(2056,983,44790),(144,965,13530),(528,973,29670),(640,929,29665),(2176,950,44785),(768,987,29665)],.direct 5 [0,1,2,4,3,2,3,1,4,4,3,0,0,1,2],.direct 6 [0,1,3,2,5,2,5,1,3,4,3,0,0,1,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,528,1025],[(40,544,36150),(2080,545,44790)],.direct 6 [0,2,3,4,3,4,5,4,5,1,1,0,2],.direct 6 [0,2,3,4,3,4,5,4,5,1,1,0,2]⟩ (.node ⟨6,[1104,4354,16420],[(513,690,29130),(2049,690,44790),(8193,690,21930),(520,690,25800),(2056,690,17700),(8200,690,40740),(640,690,37635),(2176,690,15135),(8320,690,6855)],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0],.hitDisj [(1,6,[0,2,0,3,1,1,2,4,5,5,0,3,1,4,2]),(8,6,[3,1,2,0,0,0,1,4,2,5,2,3,0,4,5]),(128,6,[3,0,1,4,2,2,0,0,1,5,1,3,2,4,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,260,2056,8193,16386],[(4128,1062,44790),(640,1062,42270)],.direct 6 [2,4,3,5,0,3,1,0,4,0,2,1,4,5,3],.direct 6 [2,4,3,5,0,3,1,0,4,0,2,1,4,5,3]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,272,1032],[(3,216,44790),(544,219,36080)],.direct 5 [0,0,1,2,3,3,1,2,2,3,1],.direct 4 [0,0,1,2,3,3,1,2,2,3,1]⟩ (.node ⟨5,[1032,2052,4112],[(34,478,43680),(66,478,30720),(258,485,43710),(514,485,30750),(160,486,44785),(544,488,29665),(192,486,38305),(320,488,36145)],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3]⟩ (.node ⟨5,[20,160,264,514,1088],[(2049,620,44790),(4097,620,43640)],.direct 6 [0,1,2,3,3,4,2,2,5,4,0,5,1],.direct 6 [0,1,2,3,3,4,2,2,5,4,0,5,1]⟩ (.node ⟨6,[130,260,1040,2049,8200,16896],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,4128,16385],[(260,1027,44790),(768,1028,14715)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1536,4098],[(2049,575,44790),(24,597,44760),(40,588,29600),(2080,600,44790)],.direct 6 [0,1,2,4,4,5,1,3,4,5,0,2,3],.direct 6 [0,1,2,4,4,5,1,3,4,5,0,2,3]⟩ (.node ⟨6,[1104,130,2049,16388],[(40,847,22690),(264,864,44790),(520,865,22690),(8200,866,44790),(4128,867,44790),(8224,834,44790),(768,868,44790),(4352,851,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8194,16448],[(264,1121,39625),(520,1092,13505),(144,1111,22195),(528,1123,41625),(640,1119,22195),(768,1092,39625)],.direct 6 [0,1,2,3,4,3,4,5,2,5,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,4,5,2,5,2,0,0,3,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[136,258,528],[(1025,140,44790),(68,152,44760),(96,158,40740),(1088,157,44790)],.direct 5 [1,0,4,2,4,0,4,3,2,3,1],.direct 5 [1,0,4,2,4,0,4,3,2,3,1]⟩ (.node ⟨3,[12,34,272,513,1088],[],.direct 6 [0,1,4,5,3,2,2,4,1,3,0],.direct 6 [0,1,4,5,3,2,2,4,1,3,0]⟩ (.node ⟨5,[132,272,2080],[(1025,385,44790),(4097,414,43705),(66,441,43670),(514,446,30750),(4098,447,44790),(1032,448,44790),(1088,449,43705),(1536,450,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨5,[132,544,1025,2304,4098],[(24,628,44760)],.direct 6 [0,2,3,4,5,4,2,4,2,1,1,3,0],.direct 6 [0,2,3,4,5,4,2,4,2,1,1,3,0]⟩ (.node ⟨6,[130,1025,2056,4112,8224,16896],[],.direct 6 [0,1,4,2,3,2,5,3,4,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,513,2056],[(4352,1005,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2049,4098],[(272,562,44790),(528,543,30745),(544,579,44790),(320,580,44790)],.direct 6 [0,2,1,3,4,3,2,3,2,5,0,1,4],.direct 6 [0,2,1,3,4,3,2,3,2,5,0,1,4]⟩ (.node ⟨6,[1025,6144,16896],[(66,771,43130),(130,793,44370),(258,771,12890),(8194,785,44790),(36,771,43140),(132,771,44400),(260,798,37705),(40,793,41850),(72,771,44390),(264,771,14150),(8200,785,42270),(48,771,12900),(80,798,7465),(144,771,14160),(8224,785,44785),(8320,785,42265)],.direct 6 [0,2,1,3,4,4,2,5,1,3,1,0,4,5,2],.hitDisj [(2,6,[0,0,3,4,2,5,1,2,3,2,3,4,0,5,1]),(4,6,[1,4,0,5,3,2,5,3,4,3,0,1,4,0,2]),(8,6,[0,4,5,0,2,2,1,4,3,0,3,1,2,4,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[130,1028,4112,8193,16416],[(72,1094,42160),(264,1069,5540),(520,1084,29600),(2056,1094,5540),(2112,1105,7045),(768,1106,44550)],.direct 5 [0,1,2,4,3,4,3,2,1,0,3,2,1,4,0],.direct 5 [0,1,2,4,3,4,3,2,1,0,3,2,1,4,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,272],[(1025,258,44790),(2049,256,44790),(4097,256,43680),(66,263,38305),(514,269,44790),(4098,270,43680),(68,269,43680),(516,263,36085),(2052,270,44790),(1088,271,44790),(1536,271,43680)],.direct 6 [0,2,5,1,1,2,5,3,4,2,0,4,3],.hitDisj [(1,5,[0,4,3,0,3,1,4,2,4,3,0,1,2]),(2,6,[1,0,5,2,4,0,3,3,2,0,1,5,4]),(4,6,[1,5,0,2,2,3,0,0,4,3,1,4,5]),(64,6,[1,3,5,2,4,3,0,0,2,4,1,5,0])]⟩ (.node ⟨5,[168,20,1088,4097],[(258,495,44790),(514,508,44790),(2304,515,44790)],.direct 6 [0,5,4,1,1,2,4,3,1,5,0,2,3],.direct 6 [0,5,4,1,1,2,4,3,1,5,0,2,3]⟩ (.node ⟨5,[168,20,66,1536,2304,4097],[],.direct 6 [0,2,4,1,1,2,5,3,1,2,0,4,3],.direct 0 []⟩ (.node ⟨6,[130,1025,2056,4112,8224,16388],[],.direct 6 [0,1,2,3,4,3,4,2,1,5,4,2,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,4352,16896],[(8193,1047,44790),(40,1045,8415),(8200,1035,44790),(8224,1035,27145)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,322,20,1536,2049],[],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5]⟩ (.node ⟨6,[1104,2056,4128,16386],[(513,881,30265),(8193,905,44790),(132,881,24385),(260,905,41850),(640,906,30685),(8320,881,8835),(768,881,14715)],.direct 6 [5,1,2,3,0,3,1,4,2,5,2,4,0,3,5],.direct 6 [5,1,2,3,0,3,1,4,2,5,2,4,0,3,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,4354,16420,513,2176,8200],[],.direct 6 [3,0,1,4,2,2,0,1,4,4,3,5,2,3,0],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[140,80],[(513,79,41850),(1025,79,40740),(34,79,44790),(258,79,43680)],.direct 6 [0,1,2,3,2,4,5,4,1,0,3],.direct 6 [0,1,2,3,2,4,5,4,1,0,3]⟩ (.node ⟨3,[160,258,513],[(12,135,44790),(20,131,40770),(68,138,44760),(1032,142,44790),(80,140,40770),(1088,143,44790)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨3,[12,160,513,1088],[(258,169,44790),(272,173,44790)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨5,[132,1025,2080],[(66,391,43640),(258,395,44790),(514,399,43640),(4098,406,44790),(24,409,43640),(264,401,44790),(272,385,44790),(528,411,30745),(4112,412,44790),(320,393,44790)],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0]⟩ (.node ⟨5,[20,136,544,1025,2304],[(66,619,38280),(4098,623,44790)],.direct 6 [0,4,2,3,3,4,5,5,3,1,1,2,0],.direct 6 [0,4,2,3,3,4,5,5,3,1,1,2,0]⟩ (.node ⟨6,[1104,130,260,2056,8193,16416],[],.direct 6 [2,4,3,5,0,5,1,0,4,0,2,1,4,5,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,4112,8200,16388],[(66,994,25720),(130,996,7030),(258,994,40840),(2112,997,44785),(640,994,29665),(2176,994,44785),(768,997,29665)],.direct 6 [0,4,1,2,3,2,5,3,1,3,1,0,0,4,5],.direct 6 [0,4,1,2,3,2,5,3,1,3,1,0,0,4,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,544,4097],[(66,539,38280),(258,539,44790),(320,544,43705),(1088,557,44790),(2304,557,38280)],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1],.direct 6 [0,4,2,3,5,3,4,1,4,5,0,2,1]⟩ (.node ⟨6,[1104,2056,4128],[(513,731,30265),(8193,745,44790),(16385,731,16390),(130,743,44790),(258,727,38240),(8194,731,37820),(16386,746,44790),(132,727,24385),(260,747,44790),(16388,727,15970),(640,746,27145),(8320,731,8835),(768,727,14715),(16896,743,13065)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.hitDisj [(1,6,[0,5,0,3,1,3,2,5,0,4,0,2,1,3,4]),(2,6,[5,0,2,0,1,3,0,4,2,5,2,4,1,3,5]),(4,6,[0,4,0,2,1,1,2,3,4,5,0,3,4,0,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8320,16448],[(258,1067,34095),(36,1093,42130),(260,1089,31820),(768,1086,31820)],.direct 5 [0,3,4,1,2,1,2,4,3,0,2,4,3,1,0],.direct 5 [0,3,4,1,2,1,2,4,3,0,2,4,3,1,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[3,132,272,1056],[],.direct 5 [0,1,2,4,3,3,2,4,4,3,2],.direct 5 [0,1,2,4,3,3,2,4,4,3,2]⟩ (.node ⟨5,[168,20,514,1025],[(320,501,44790),(2304,502,44790)],.direct 6 [0,2,3,1,4,2,3,3,5,4,1,5,0],.direct 6 [0,2,3,1,4,2,3,3,5,4,1,5,0]⟩ (.node ⟨5,[132,258,528,1032,2080],[(4097,634,44790)],.direct 6 [0,1,2,3,3,1,5,4,3,1,0,2,4],.direct 6 [0,1,2,3,3,1,5,4,3,1,0,2,4]⟩ (.node ⟨6,[130,1028,2112,4097,8224,16896],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,8224,16896],[(4097,1036,27145),(264,1036,31940),(4352,1035,27145)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1536,2080],[(4097,550,29600),(66,593,29600),(4098,608,44790),(4112,609,29600)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨6,[1104,132,4097,16386],[(40,840,29665),(264,840,18040),(520,840,28615),(2056,879,44790),(8200,840,16990),(8224,897,15135),(768,897,14715)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 6 [2,1,3,4,0,3,1,0,4,0,2,5,5,2,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8224,16448],[(130,1126,15975),(132,1115,6975),(144,1085,31820),(528,1108,11610),(640,1099,11610)],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,264,1088],[(513,159,40770),(20,162,40770),(528,163,44790)],.direct 5 [0,1,2,2,4,3,3,2,1,4,0],.direct 5 [0,1,2,2,4,3,3,2,1,4,0]⟩ (.node ⟨4,[336,644,1064],[(3,205,44790)],.direct 5 [0,0,1,2,3,3,1,2,2,3,1],.direct 4 [0,0,1,2,3,3,1,2,2,3,1]⟩ (.node ⟨5,[132,264,1088],[(2049,433,44790),(4097,399,29600),(34,445,29600),(514,471,44790),(4098,473,44790),(528,453,44790),(4112,475,44790),(544,446,44790),(2080,476,44790)],.direct 6 [0,3,1,2,1,2,3,2,3,1,0,5,4],.direct 6 [0,3,1,2,4,2,3,2,3,1,0,5,4]⟩ (.node ⟨5,[132,258,528,1032,4097],[(2080,634,44790)],.direct 6 [0,1,2,3,3,5,4,4,3,2,0,5,1],.direct 6 [0,1,2,3,3,5,4,4,3,2,0,5,1]⟩ (.node ⟨6,[130,1028,2056,4112,8224,16448],[],.direct 6 [4,0,1,2,3,2,3,1,0,5,3,1,0,4,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,520,6144],[(8193,1008,44790)],.direct 6 [3,2,0,4,1,1,2,0,4,5,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,5,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,1088],[(2049,566,44790),(4097,540,44790),(514,586,44790),(4098,587,44790)],.direct 6 [0,5,1,2,4,2,1,1,3,5,0,3,4],.direct 6 [0,5,1,2,4,2,1,1,3,5,0,3,4]⟩ (.node ⟨6,[1104,16420,130,2049],[(264,824,44790),(520,825,44790),(8200,813,44790),(768,826,25800),(4352,827,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4098,8224,16896],[(72,1095,22185),(264,1082,22185),(80,1113,38125),(144,1107,24490)],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,322,532],[(1025,332,44790),(2049,332,30750),(4097,332,36150)],.direct 6 [0,1,2,3,3,1,2,2,3,1,0,4,5],.direct 6 [0,1,2,3,3,1,2,2,3,4,4,0,5]⟩ (.node ⟨5,[168,272,1088,2052],[(4097,510,44790),(514,521,44790),(4098,522,44790)],.direct 6 [0,2,3,1,1,2,3,3,4,2,0,4,5],.direct 6 [0,2,3,1,1,2,3,3,4,2,0,4,5]⟩ (.node ⟨5,[132,258,528,1032,2080,4097],[],.direct 6 [0,4,2,3,1,3,5,3,5,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,768,2056,16388],[(4097,1046,27145),(8193,1056,32540),(4128,1056,44790),(8224,1054,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,272,514,1025,2052],[],.direct 6 [0,2,4,1,4,2,5,3,5,4,1,0,3],.direct 6 [0,2,4,1,4,2,5,3,5,4,1,0,3]⟩ (.node ⟨6,[1025,2056,4098,16388],[(48,932,41835),(80,954,35180),(144,956,42920),(528,957,30390),(8224,958,44790),(640,959,21570),(8320,924,44790),(768,960,4475)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,4352,8224,16385],[],.direct 6 [2,1,3,5,0,0,1,4,3,5,2,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub27 : BTree Row := .node ⟨1,[24,130,288],[(68,32,44790)],.direct 5 [1,0,2,4,3,4,2,3,1],.direct 5 [1,0,2,4,3,4,2,3,1]⟩ (.node ⟨2,[12,144,288],[(513,46,44790),(66,49,44610)],.direct 5 [0,4,1,2,3,3,4,1,2,0],.direct 5 [0,4,1,2,3,3,4,1,2,0]⟩ (.node ⟨3,[160,1032],[(513,108,40740),(258,108,44790),(20,118,43710),(68,114,44760),(80,120,44760),(272,123,44790),(528,123,40740)],.direct 5 [0,1,3,2,3,1,3,4,2,4,0],.direct 5 [0,1,3,2,3,1,3,4,2,4,0]⟩ (.node ⟨3,[34,80,136,1025],[],.direct 6 [0,1,4,3,4,2,2,5,1,0,3],.direct 6 [0,1,4,3,4,2,2,5,1,0,3]⟩ (.node ⟨5,[168,20,2304],[(1025,349,44790),(4097,360,44790),(66,364,38305),(514,368,44790),(4098,371,44790),(1088,373,44790),(1536,374,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[20,136,258,544,1025],[],.direct 6 [0,2,3,4,4,2,3,3,4,1,1,0,5],.direct 6 [0,2,3,4,4,2,3,3,4,1,1,0,5]⟩ (.node ⟨6,[1104,130,2052,4352,8200,16896],[],.direct 6 [4,1,2,3,0,5,1,0,2,0,2,3,5,4,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4352,16386],[(40,985,5735),(72,941,5735),(520,960,5735),(8200,942,44790),(48,960,31445),(80,941,31445),(144,942,37890),(528,985,31445),(8224,973,44790),(640,973,37890),(8320,981,44790)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,4,3,1,2,0,2,3,4,5,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,1025,2080],[(24,545,44720),(528,545,44790),(4112,546,44790)],.direct 6 [0,2,3,4,5,2,1,4,5,2,1,3,0],.direct 6 [0,2,3,4,5,2,1,4,5,2,1,3,0]⟩ (.node ⟨6,[1104,16420,2056],[(513,691,21565),(4097,692,23965),(8193,693,44790),(130,694,44790),(258,695,37820),(4098,695,44790),(8194,694,37820),(640,693,23965),(8320,696,6855),(768,692,4805),(4352,697,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.hitDisj [(1,6,[0,1,0,4,2,4,1,3,5,2,0,3,5,4,1]),(2,6,[4,0,1,3,2,3,0,2,1,4,1,5,5,3,0]),(128,6,[3,5,0,4,1,1,2,0,4,4,3,0,5,3,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[130,1028,4352,8200,16416],[(513,1063,28580),(2049,1063,44790),(80,1063,21065),(528,1063,5815),(2112,1063,14055)],.direct 5 [3,0,1,2,4,4,0,1,2,2,3,1,4,3,0],.direct 5 [3,0,1,2,4,4,0,1,2,2,3,1,4,3,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,320,1032],[(3,217,44790),(48,221,43680),(528,221,44790),(544,221,29665)],.direct 5 [0,0,1,2,3,3,1,2,2,3,1],.direct 4 [0,0,1,2,3,3,1,2,2,3,1]⟩ (.node ⟨5,[1032,2080,4224],[(66,483,38270),(258,483,43710),(514,479,30750),(20,483,44760),(68,479,29640),(516,483,36080),(272,479,43705),(528,483,30745),(320,483,29605)],.direct 6 [0,2,3,1,5,1,4,1,4,5,0,3,2],.direct 6 [0,2,3,1,5,1,4,1,4,5,0,3,2]⟩ (.node ⟨5,[20,160,264,1088,4098],[(2049,630,44790)],.direct 6 [0,1,2,3,4,1,2,2,4,1,3,5,0],.direct 6 [0,1,2,3,4,1,2,2,4,1,3,5,0]⟩ (.node ⟨6,[130,1028,2112,4352,8224,16896],[],.direct 5 [3,0,1,2,4,4,0,1,2,2,3,1,4,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,4352,16416],[(513,1029,43680),(8193,1024,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,320,514],[(1025,537,44790),(2049,544,44790),(4097,537,29600),(2080,596,44790)],.direct 6 [0,1,2,3,3,5,2,2,3,4,4,0,1],.direct 6 [0,1,2,3,3,5,2,2,3,4,4,0,1]⟩ (.node ⟨6,[1104,130,2049,16416],[(260,862,44790),(264,869,44790),(520,864,22690),(8200,870,44790),(768,857,14715),(4352,835,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8194,16416],[(72,1122,44605),(520,1093,13685),(80,1093,16695),(144,1117,37890),(528,1123,3825),(640,1117,19615)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,264,1025],[(20,155,40770),(68,146,41820),(80,157,41820),(528,159,41820)],.direct 5 [0,1,3,3,4,1,2,3,4,0,2],.direct 5 [0,1,3,3,4,1,2,3,4,0,2]⟩ (.node ⟨3,[34,136,272,513,1088],[],.direct 6 [0,1,4,4,3,2,2,5,1,3,0],.direct 6 [0,1,4,4,3,2,2,5,1,3,0]⟩ (.node ⟨5,[132,272,1032],[(2049,416,44790),(4097,418,44790),(34,438,43710),(66,443,43670),(514,444,30750),(4098,449,44790),(544,445,29665),(2080,448,44790)],.direct 6 [0,3,1,2,1,2,5,2,4,1,0,4,3],.direct 6 [0,3,1,2,1,2,5,2,4,1,0,4,3]⟩ (.node ⟨5,[132,320,1536,2080,4097],[(24,629,38310)],.direct 6 [0,3,2,5,5,3,2,1,4,3,0,4,1],.direct 6 [0,3,2,5,5,3,2,1,4,3,0,4,1]⟩ (.node ⟨6,[130,1025,2052,4128,8200,16896],[],.direct 6 [0,1,2,3,4,5,4,2,3,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,513,2056,8320],[(258,1004,44790),(4098,1004,25800),(4352,1006,6855)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1088,2049],[(258,572,43710),(4098,581,44790),(24,556,38310),(264,563,44790),(272,569,29665),(4112,579,29665)],.direct 6 [0,2,1,4,5,4,2,4,2,3,3,1,0],.direct 6 [0,2,1,4,5,4,2,4,2,3,3,1,0]⟩ (.node ⟨6,[1040,2056,16386],[(513,794,43350),(4097,794,44610),(8193,794,38130),(36,794,43140),(132,794,44400),(260,794,37920),(4128,794,44505),(8224,794,38025),(640,794,39465),(8320,794,31725),(768,794,7065),(4352,794,5805)],.direct 6 [3,0,4,1,2,1,5,2,0,2,3,4,0,1,5],.hitDisj [(1,6,[0,3,0,4,5,4,5,3,0,2,0,1,1,3,2]),(4,6,[0,3,0,4,5,2,4,1,3,5,0,1,3,0,2]),(32,6,[4,3,2,0,1,0,5,3,0,0,4,5,1,3,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4128,8200,16386],[(513,1095,11825),(144,1107,26075),(528,1071,8840),(640,1085,8840),(768,1067,4835)],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,1088],[(2049,257,38305),(4097,260,36085),(258,268,43680),(514,270,38305),(4098,272,36085),(20,266,44790),(516,267,36085),(2052,273,44790),(272,271,44790),(528,264,30710),(4112,274,44790),(2304,272,44790)],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0],.hitDisj [(1,5,[0,4,3,0,3,1,4,2,4,3,0,1,2]),(2,5,[1,0,3,2,2,0,3,3,2,4,4,0,1]),(4,6,[1,4,0,2,2,3,0,0,5,3,1,5,4]),(16,5,[1,2,3,0,0,2,3,3,4,2,0,4,1])]⟩ (.node ⟨5,[168,1025,2304,4112],[(66,500,38305),(514,510,30710),(68,510,29600),(516,500,36085)],.direct 6 [0,2,5,1,4,2,5,3,4,2,1,0,3],.direct 6 [0,2,5,1,4,2,5,3,4,2,1,0,3]⟩ (.node ⟨5,[20,136,258,544,1088,2049],[],.direct 6 [0,2,4,3,3,1,4,4,3,2,0,1,5],.direct 0 []⟩ (.node ⟨6,[130,1280,2049,4112,8200,16388],[],.direct 6 [0,1,2,3,4,3,4,2,1,5,0,2,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4352,16896],[(36,1036,8415),(40,1032,8415),(8200,1036,44790),(8224,1021,8415)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,322,1025,2052,4112],[],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5]⟩ (.node ⟨6,[1104,260,2056,4128],[(513,898,43680),(8193,905,40740),(16385,898,33590),(130,898,44790),(8194,898,37820),(16386,905,41850),(640,905,23965),(8320,898,8835),(16896,898,13065)],.direct 6 [4,1,2,3,0,0,1,5,3,3,2,4,4,5,1],.direct 6 [4,1,2,3,0,0,1,5,3,3,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,4354,16420,513,2056,8320],[],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[140,1088],[(513,81,41850),(34,82,43680),(258,80,44790),(272,83,44790),(528,84,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨3,[160,258,1025],[(12,132,44790),(20,134,40770),(68,136,41820),(80,141,41820),(528,143,41820)],.direct 5 [0,1,4,4,2,1,3,4,2,0,3],.direct 5 [0,1,4,4,2,1,3,4,2,0,3]⟩ (.node ⟨3,[12,34,528,1088],[],.direct 5 [1,0,3,4,3,2,3,2,0,1,4],.direct 5 [1,0,3,4,3,2,3,2,0,1,4]⟩ (.node ⟨5,[132,272,2049],[(34,413,44760),(66,389,43670),(514,400,30750),(4098,414,44790),(40,415,44760),(1032,416,44790),(544,417,29665),(1088,418,43705),(1536,419,44790)],.direct 6 [0,4,1,3,2,3,4,3,4,5,0,1,2],.direct 6 [0,4,1,3,2,3,4,3,4,5,0,1,2]⟩ (.node ⟨5,[20,136,258,544,4097],[(1088,624,44790)],.direct 6 [0,1,2,3,3,4,5,4,3,2,5,0,1],.direct 6 [0,1,2,3,3,4,5,4,3,2,5,0,1]⟩ (.node ⟨6,[1104,130,260,520,6144,8193],[],.direct 6 [2,4,3,1,0,3,1,0,4,0,2,1,4,5,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8194,16448],[(40,995,20925),(264,970,25730),(520,920,20925),(48,920,1865),(144,977,34095),(528,997,42265),(4112,920,44790),(4128,970,44790),(640,977,42265),(768,920,25730),(4352,995,44790)],.direct 6 [0,1,2,3,4,3,4,5,2,5,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,4,5,2,5,2,0,0,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1032,4097],[(34,540,44785),(514,541,30750),(528,551,36145),(544,545,36145),(2080,558,44790)],.direct 6 [0,5,2,3,3,4,2,1,3,5,0,4,1],.direct 6 [0,5,2,3,3,4,2,1,3,5,0,4,1]⟩ (.node ⟨6,[1104,2056,16386],[(513,722,43680),(4097,722,41160),(8193,746,38240),(36,722,43260),(132,722,40740),(260,746,37820),(4128,746,44790),(8224,722,15135),(640,746,42270),(8320,722,8835),(768,722,14715),(4352,722,8415)],.direct 6 [4,1,2,3,0,3,1,0,2,5,2,4,4,3,5],.hitDisj [(1,6,[0,4,0,5,1,1,2,4,5,3,0,2,1,4,3]),(4,6,[0,4,0,5,1,3,2,1,4,1,0,2,4,5,3]),(32,6,[3,4,2,1,0,0,4,5,2,3,2,5,0,1,3])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8194,16896],[(40,1091,27150),(72,1093,44605),(48,1084,20670),(80,1088,4940),(144,1065,37890)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,264,528,1088],[(3,224,44790)],.direct 5 [0,0,1,2,3,4,3,2,3,1,4],.direct 5 [0,0,1,2,3,4,3,2,3,1,4]⟩ (.node ⟨5,[168,20,1025,4098],[(320,503,44790),(2304,504,44790)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[132,320,1032,2080,4112],[(514,636,30750)],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3],.direct 6 [0,3,1,2,2,5,4,4,2,5,0,1,3]⟩ (.node ⟨6,[130,1040,2056,4352,8193,16896],[],.direct 5 [0,1,4,2,3,2,1,3,4,3,4,0,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,260,4097,16416],[(520,1037,27145),(2056,1038,44790),(8200,1016,16990)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1088,4112],[(2049,583,44790),(34,590,29600),(514,607,36150),(544,590,44790),(2080,610,44790)],.direct 6 [0,3,1,2,1,4,3,4,3,1,2,5,0],.direct 6 [0,3,1,2,1,4,3,4,3,1,2,5,0]⟩ (.node ⟨6,[1104,130,260,2056],[(513,844,27145),(4097,861,27145),(8193,881,44790),(16385,842,16390),(4128,898,44790),(8224,885,15135),(16416,893,3395),(16896,899,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 6 [4,1,2,3,0,5,1,0,3,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8194,16416],[(72,1093,29630),(264,1114,29630),(520,1089,42130),(640,1125,23705),(768,1086,33065)],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,272,1032],[(513,160,40740),(68,161,44760)],.direct 5 [0,1,3,2,3,1,3,4,2,4,0],.direct 5 [0,1,3,2,3,1,3,4,2,4,0]⟩ (.node ⟨4,[336,1064,3],[(132,206,44790),(516,206,38280),(640,206,43640)],.direct 5 [0,1,4,2,3,3,4,2,2,3,4],.direct 5 [0,1,4,2,3,3,4,2,2,3,4]⟩ (.node ⟨5,[132,264,2080],[(1025,401,44790),(4097,401,29600),(66,452,29600),(514,471,30750),(4098,474,29600),(528,452,44790),(4112,476,29600),(1088,476,44790),(1536,474,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨5,[132,258,528,2080,4097],[(1032,634,44790),(1088,635,44790)],.direct 6 [0,3,2,4,4,3,5,1,4,3,0,2,1],.direct 6 [0,3,2,4,4,3,5,1,4,3,0,2,1]⟩ (.node ⟨6,[130,1040,2049,4352,8224,16896],[],.direct 5 [0,1,3,4,2,2,1,3,4,4,0,3,2,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,2049,4352],[(520,1013,44790),(8200,1009,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,264,1536],[(2049,567,44790),(4097,533,44790),(66,585,44750),(4098,588,44790)],.direct 6 [0,5,1,2,4,2,1,1,3,5,0,3,4],.direct 6 [0,5,1,2,4,2,1,1,3,5,0,3,4]⟩ (.node ⟨6,[1104,16420,258,2049],[(520,828,23965),(8200,823,39430),(640,823,23965),(8320,828,10545)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8194,16896],[(72,1114,44605),(264,1108,29630),(80,1115,20490),(144,1079,22195)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,322,1025],[(20,333,44790),(516,334,36085),(2052,335,44790),(528,334,38240),(4112,335,43705)],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5],.direct 6 [0,1,3,2,2,1,3,3,2,4,4,0,5]⟩ (.node ⟨5,[168,272,1088,4098],[(2049,509,44790),(516,517,36085),(2052,522,44790)],.direct 6 [0,2,5,1,1,2,4,3,4,2,0,5,3],.direct 6 [0,2,5,1,1,2,4,3,4,2,0,5,3]⟩ (.node ⟨5,[132,258,528,1088,2080,4097],[],.direct 6 [0,3,2,5,1,3,4,5,4,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,6144,8193,16896],[(36,1044,30685),(260,1049,44790),(40,1057,40740),(264,1044,31940)],.direct 6 [2,3,4,1,0,4,1,0,5,0,2,1,5,3,4],.direct 6 [2,3,4,1,0,4,1,0,5,0,2,1,5,3,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,272,514,1088,4097],[(2052,616,44790)],.direct 6 [0,4,5,1,1,2,4,3,4,2,0,5,3],.direct 6 [0,4,5,1,1,2,4,3,4,2,0,5,3]⟩ (.node ⟨6,[1025,2056,4112,16386],[(36,917,15970),(132,918,7210),(260,961,7030),(8224,962,44790),(640,961,28745),(8320,917,44790),(768,963,7065)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.direct 6 [0,1,4,2,3,4,3,1,2,2,3,0,0,5,4]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,768,2049,8224,16388],[],.direct 6 [2,1,3,4,0,0,1,3,4,5,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub28 : BTree Row := .node ⟨1,[68,144,288],[],.direct 5 [1,2,0,3,4,4,3,2,1],.direct 5 [1,2,0,3,4,4,3,2,1]⟩ (.node ⟨2,[12,144,258],[(513,47,44790)],.direct 5 [0,1,2,3,1,4,3,2,4,0],.direct 5 [0,1,2,3,1,4,3,2,4,0]⟩ (.node ⟨3,[160,264],[(513,107,43680),(1025,107,44790),(20,115,40770),(68,115,41820),(80,121,40770),(528,122,43680),(1088,122,44790)],.direct 5 [0,1,2,2,3,1,4,2,3,0,4],.direct 5 [0,1,2,2,3,1,4,2,3,0,4]⟩ (.node ⟨3,[136,258,528,1025],[(68,168,44760),(96,171,43680)],.direct 6 [0,1,4,3,2,1,5,4,2,0,3],.direct 6 [0,1,4,3,2,1,5,4,2,0,3]⟩ (.node ⟨5,[168,20,1536],[(2049,344,44790),(4097,358,44790),(66,364,44790),(258,365,43680),(4098,372,44790),(320,369,44790),(2304,374,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,5,4],.direct 6 [0,2,3,1,1,2,3,3,5,2,0,5,4]⟩ (.node ⟨5,[20,160,264,514,1025],[],.direct 6 [0,2,3,1,4,2,3,3,5,4,1,5,0],.direct 6 [0,2,3,1,4,2,3,3,5,4,1,5,0]⟩ (.node ⟨6,[1104,130,2049,4352,8200,16896],[],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,8200,16896],[(66,927,29960),(130,975,22185),(258,964,22185),(4098,931,44790),(48,939,37665),(80,958,37700),(144,914,37665),(4112,988,27150),(4128,916,44790),(4352,960,44790)],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1],.direct 6 [0,3,1,2,4,4,5,3,1,2,1,0,0,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,514,1025],[(4112,547,43640),(2080,547,44790)],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4]⟩ (.node ⟨6,[1104,16420,2049],[(130,698,44790),(258,699,44790),(4098,700,44790),(8194,698,12560),(264,698,21565),(520,701,21565),(8200,696,44790),(640,696,21565),(8320,701,44790),(768,698,4805),(4352,700,21565)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.hitDisj [(2,6,[3,0,1,5,2,2,0,1,4,5,3,1,4,3,0]),(8,6,[3,5,2,0,0,0,1,4,2,3,2,1,5,4,3]),(128,6,[3,2,0,4,1,1,2,0,5,5,0,4,1,3,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4352,8200,16416],[(513,1064,13625),(66,1065,14055),(80,1066,34815),(528,1067,21395)],.direct 6 [2,4,0,1,3,3,4,0,1,1,2,5,3,2,4],.direct 6 [2,4,0,1,3,3,4,0,1,1,2,5,3,2,4]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,272,1056],[(3,218,44790)],.direct 5 [0,0,1,3,2,2,1,3,3,2,1],.direct 4 [0,0,1,3,2,2,1,3,3,2,1]⟩ (.node ⟨5,[168,322,532,1025],[],.direct 6 [0,1,2,3,3,1,2,2,3,1,4,0,5],.direct 6 [0,1,2,3,3,1,2,2,3,1,4,0,5]⟩ (.node ⟨5,[20,160,264,1536,4098],[(2049,631,44790)],.direct 6 [0,1,2,3,4,1,2,2,4,1,3,5,0],.direct 6 [0,1,2,3,4,1,2,2,4,1,3,5,0]⟩ (.node ⟨6,[130,260,1040,6144,8200,16896],[],.direct 5 [4,0,1,2,3,3,0,1,2,2,4,1,3,4,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,260,4128,16385],[(520,1024,28615),(2056,1027,44790),(8200,1024,16990)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,136,544,1088],[(2049,538,38280),(4097,557,44790),(258,585,44790),(4098,597,44790),(2304,601,44790)],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3],.direct 6 [0,3,1,2,2,4,1,1,2,5,0,4,3]⟩ (.node ⟨6,[1104,130,264,16388],[(513,836,44790),(2049,864,44790),(4097,857,44790),(8193,871,18040),(4128,859,18040),(8224,872,18040),(6144,865,44790)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,2,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4098,8320,16385],[(40,1108,1865),(264,1091,29010),(520,1123,20925),(48,1121,38305),(528,1108,34095),(768,1091,42355)],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,258,1032],[(513,142,44790),(20,149,43710),(68,153,41820),(80,158,41820),(528,160,44790)],.direct 5 [1,0,4,2,4,0,4,3,2,3,1],.direct 5 [1,0,4,2,4,0,4,3,2,3,1]⟩ (.node ⟨3,[12,160,258,528,1088],[],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[132,272,1536],[(2049,419,44790),(4097,419,43705),(34,438,43645),(66,442,43670),(4098,450,43705),(40,442,44760),(2080,450,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨5,[20,136,320,1025,2080],[(514,622,44790),(4098,628,44790)],.direct 6 [0,5,2,3,3,4,1,4,3,5,1,2,0],.direct 6 [0,5,2,3,3,4,1,4,3,5,1,2,0]⟩ (.node ⟨6,[130,1028,2049,4128,8200,16448],[],.direct 5 [0,1,2,3,4,2,3,4,1,4,0,3,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,2056,4097],[(768,1007,25800)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,2049,4098],[(24,532,38310),(40,567,29600),(1032,580,44790),(528,531,36145),(544,572,36145),(1536,575,44790)],.direct 6 [0,2,1,4,4,5,2,3,4,5,0,1,3],.direct 6 [0,2,1,4,4,5,2,3,4,5,0,1,3]⟩ (.node ⟨6,[1025,2052,8320],[(66,783,25730),(258,789,37890),(4098,789,44790),(16386,783,44790),(40,798,22410),(72,757,25730),(264,755,19830),(520,767,42270),(48,767,22410),(80,757,12560),(528,798,42270),(4112,755,27150),(4128,755,14710),(16416,757,44790),(16448,795,42265),(768,755,40840),(4352,796,27145),(16896,757,37890)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.hitDisj [(2,6,[1,0,4,5,2,4,2,0,3,5,2,0,3,1,4]),(8,6,[3,5,2,0,4,4,0,2,5,3,1,0,4,1,3]),(16,6,[2,4,3,5,0,3,1,0,4,2,1,0,4,5,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4128,8200,16448],[(130,1064,44790),(258,1105,38310),(144,1068,20935),(528,1108,44355),(640,1086,20935),(768,1104,39625)],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1],.direct 5 [0,3,1,2,4,1,4,3,2,2,4,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,1025],[(34,275,43640),(66,276,43640),(258,277,44790),(514,278,43640),(4098,279,43640),(24,280,43640),(40,281,29630),(264,278,44790),(272,275,44790),(528,281,30745),(4112,282,43640),(544,280,44790),(2080,282,44790),(320,276,44790),(2304,279,44790)],.direct 6 [0,4,2,1,2,5,4,3,4,2,1,0,3],.hitDisj [(2,5,[0,0,2,3,2,3,1,3,4,2,1,4,0]),(8,6,[0,4,3,0,5,2,1,2,4,5,1,3,0]),(16,5,[0,4,1,3,0,3,4,3,4,2,2,1,0]),(32,5,[0,3,4,2,4,0,3,1,3,4,2,0,1])]⟩ (.node ⟨5,[168,20,66,1536],[(2049,493,38305),(4097,514,44790),(2304,516,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,4,5],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,4,5]⟩ (.node ⟨5,[20,160,264,514,1088,2049],[],.direct 6 [0,2,1,3,5,4,2,3,2,4,0,1,5],.direct 0 []⟩ (.node ⟨6,[130,1025,2112,4112,8224,16388],[],.direct 6 [0,1,2,4,3,4,3,2,1,5,3,2,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,8200,16896],[(36,1036,2975),(260,1040,44790),(4128,1048,44790),(4352,1036,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,322,1536,2052,4112],[],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5]⟩ (.node ⟨6,[1025,2056,8224,16896],[(66,907,11610),(130,908,29965),(258,909,41850),(4098,910,44790),(132,911,28705),(260,912,35185),(80,913,11610),(144,914,28920),(4112,915,27150),(4352,916,27145)],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4],.direct 6 [0,3,5,1,4,1,3,4,5,4,2,0,0,2,3]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,258,513,2056,8320],[],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[258,1025],[(12,85,44790),(20,86,43710),(68,86,41820),(132,87,43680),(136,88,44790),(80,89,43710),(528,90,41820),(96,90,43710),(160,91,44790),(640,91,41850)],.direct 5 [0,1,4,4,2,1,3,4,2,0,3],.direct 5 [0,1,4,4,2,1,3,4,2,0,3]⟩ (.node ⟨3,[12,80,1025],[(34,133,44790),(258,130,44790),(160,144,44790),(640,145,41850)],.direct 6 [0,1,3,2,3,4,4,5,1,0,2],.direct 6 [0,1,3,2,3,4,4,5,1,0,2]⟩ (.node ⟨3,[12,160,272,513],[(1088,173,44790)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨5,[132,258,2049],[(24,392,44720),(40,420,43640),(1032,421,44790),(528,392,44790),(4112,422,44790),(544,420,43710),(1088,423,44790),(1536,421,44720)],.direct 6 [0,2,1,4,4,2,5,3,4,2,0,1,3],.direct 6 [0,2,1,4,4,2,5,3,4,2,0,1,3]⟩ (.node ⟨5,[20,160,264,1088,4097],[(514,620,43640)],.direct 6 [0,5,2,3,1,3,2,2,4,5,0,4,1],.direct 6 [0,5,2,3,1,3,2,2,4,5,0,4,1]⟩ (.node ⟨6,[1104,130,260,2056,4128,8193],[],.direct 6 [2,4,3,5,0,3,1,0,4,0,2,1,4,5,3],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4352,8194],[(40,995,17055),(72,971,25730),(520,923,5735),(48,923,17055),(80,923,25730),(144,981,39580),(528,997,27145),(16416,971,44790),(16448,995,44790),(640,981,27145),(16896,923,44790)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 6 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1025,2080,4112],[(66,543,43640),(258,546,44790),(514,553,43640),(264,553,44790),(320,543,44790)],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0],.direct 6 [0,4,2,3,5,3,1,3,4,5,1,2,0]⟩ (.node ⟨6,[1025,2056,16896],[(66,748,30100),(130,749,20985),(258,750,20985),(4098,751,44790),(8194,752,44790),(36,753,43140),(132,754,44400),(260,755,7460),(48,756,20975),(80,757,20795),(144,752,33935),(4112,758,27150),(4128,759,44790),(8224,748,44790),(8320,760,44790),(4352,761,27145)],.direct 5 [0,3,4,1,2,4,2,3,1,1,2,0,0,3,4],.hitDisj [(2,6,[0,0,3,1,2,5,1,2,3,2,3,4,4,5,0]),(4,6,[2,5,0,3,4,4,5,1,3,3,0,1,4,0,2]),(16,6,[0,4,3,2,0,2,1,3,5,0,1,3,5,2,4])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4098,8320,16388],[(48,1094,2950),(80,1095,39610),(528,1096,39610),(768,1097,28760)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,264,528,1056],[(3,225,44790)],.direct 5 [0,0,1,2,3,4,1,2,3,4,1],.direct 5 [0,0,1,2,3,4,1,2,3,4,1]⟩ (.node ⟨5,[168,20,320,1025],[(514,501,44790),(4098,503,44790)],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0]⟩ (.node ⟨5,[132,320,1536,2080,4112],[],.direct 6 [0,4,1,2,5,2,1,2,3,5,0,3,4],.direct 6 [0,4,1,2,5,2,1,2,3,5,0,3,4]⟩ (.node ⟨6,[130,1028,2056,4112,8224,16385],[],.direct 6 [0,1,2,3,4,4,1,2,3,3,5,0,0,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,4128,16896],[(8193,1039,44790),(264,1040,31940),(8200,1041,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1088,2080],[(4097,553,29600),(514,607,44790),(4098,609,44790),(528,595,44790),(4112,610,44790)],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4],.direct 6 [0,4,1,2,1,2,5,2,3,1,0,3,4]⟩ (.node ⟨6,[1104,130,2052,4128],[(513,833,27145),(8193,885,44790),(16385,846,44790),(264,863,31940),(520,843,27145),(8200,886,44790),(768,845,27145),(16896,860,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 6 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4112,8194,16896],[(40,1124,27150),(72,1089,26970),(264,1099,29630)],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1],.direct 5 [0,1,2,4,3,4,1,3,2,3,2,0,0,4,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[140,34,80,1025],[],.direct 6 [0,1,2,3,2,4,5,4,1,0,3],.direct 6 [0,1,2,3,2,4,5,4,1,0,3]⟩ (.node ⟨4,[336,1064,132],[(3,206,44790)],.direct 5 [0,0,3,1,2,2,3,1,1,2,3],.direct 4 [0,0,3,1,2,2,3,1,1,2,3]⟩ (.node ⟨5,[132,2304,4098],[(1025,402,44790),(24,477,30710),(40,467,29630),(1032,478,44790),(528,467,30745),(544,477,29665),(1088,479,44790),(1536,478,43640)],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨5,[132,258,528,1088,4097],[(40,622,36150),(2080,635,44790)],.direct 6 [0,1,2,3,3,4,5,5,3,2,0,4,1],.direct 6 [0,1,2,3,3,4,5,5,3,2,0,4,1]⟩ (.node ⟨6,[130,1040,2056,4097,8224,16896],[],.direct 5 [0,1,4,2,3,3,1,4,2,2,0,4,3,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2049,4352,8320],[(520,1014,6855)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,544,4098],[(1025,549,44790),(2049,569,44790),(1088,589,44790)],.direct 6 [0,1,2,3,5,3,1,3,1,4,4,2,0],.direct 6 [0,1,2,3,5,3,1,3,1,4,4,2,0]⟩ (.node ⟨6,[1104,16420,2049,4098],[(264,827,21565),(520,828,21565),(8200,822,44790),(640,822,12560),(8320,829,44790),(768,827,4805)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,1,5,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4128,8194,16896],[(264,1116,42355),(144,1116,22195)],.direct 6 [3,0,1,2,5,1,0,5,2,2,3,4,4,3,0],.direct 6 [3,0,1,2,5,1,0,5,2,2,3,4,4,3,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,322,20],[(1025,333,44790),(2049,334,44790),(4097,334,43705),(1536,336,44790)],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5],.direct 6 [0,1,3,2,2,1,3,3,2,4,4,0,5]⟩ (.node ⟨5,[168,1088,2304,4098],[(20,519,44790),(516,519,36085),(528,519,30710)],.direct 6 [0,2,5,1,5,2,4,3,4,2,1,0,3],.direct 6 [0,2,5,1,5,2,4,3,4,2,1,0,3]⟩ (.node ⟨5,[132,264,528,1088,2080,4098],[],.direct 6 [0,1,2,3,5,1,4,4,5,1,3,2,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,520,16416],[(2049,1037,44790),(4097,1037,27145),(8193,1051,41850),(6144,1058,44790)],.direct 6 [4,1,2,3,0,3,1,0,5,0,2,4,4,3,1],.direct 6 [4,1,2,3,0,3,1,0,5,0,2,4,4,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,514,1088,4097],[(2304,617,44790)],.direct 6 [0,2,4,1,1,2,4,3,1,5,5,0,3],.direct 6 [0,2,4,1,1,2,4,3,1,5,5,0,3]⟩ (.node ⟨6,[1025,2052,4098,8224],[(72,939,8530),(264,953,23720),(520,917,27150),(80,964,1870),(144,965,15970),(528,961,27150),(16448,966,44790),(640,925,27150),(768,922,27150),(16896,954,44790)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,3,4,1,2,5,2,0,0,1,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2049,4352,8224,16388],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub29 : BTree Row := .node ⟨1,[72,144,288],[],.direct 5 [0,1,2,3,3,3,2,1,0],.direct 4 [0,1,2,3,3,3,2,1,0]⟩ (.node ⟨2,[12,18,192,513],[(288,50,44790)],.direct 6 [0,2,3,4,5,5,2,3,4,1],.direct 6 [0,2,3,4,5,5,2,3,4,1]⟩ (.node ⟨3,[140,258,513],[(80,124,43680),(96,125,40740),(1088,125,44790)],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨3,[136,258,513,1088],[(20,165,40770)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨5,[168,272,514],[(1025,350,44790),(2049,350,38305),(4097,352,44790),(68,375,44790),(2052,376,38305),(1088,376,44790)],.direct 6 [0,2,4,1,4,2,5,3,1,4,5,0,3],.direct 6 [0,2,4,1,4,2,5,3,1,4,5,0,3]⟩ (.node ⟨5,[20,160,264,1025,4098],[],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,5,0],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,5,0]⟩ (.node ⟨6,[1104,130,260,520,2049,16416],[],.direct 6 [2,1,3,4,0,3,1,0,4,0,2,5,5,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2056,4112,16388],[(66,955,42920),(130,989,35180),(258,921,14980),(8194,926,44790),(8224,990,44790),(640,974,28745),(8320,961,44790),(768,985,35225)],.direct 5 [0,4,1,2,3,2,4,3,1,3,1,0,0,2,4],.direct 6 [0,4,1,2,3,2,4,3,1,3,1,0,0,5,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,1025,4098],[(528,548,44790),(544,549,44790),(2080,550,44790)],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4],.direct 6 [0,2,3,1,3,5,2,4,2,3,1,0,4]⟩ (.node ⟨6,[1104,16420,130],[(513,694,25800),(2049,698,44790),(4097,702,25800),(8193,692,44790),(264,702,44790),(520,698,25800),(2056,694,44790),(8200,692,25800),(768,703,25800),(4352,704,44790),(6144,703,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.hitDisj [(1,6,[0,1,3,5,2,2,1,4,5,4,0,3,2,0,1]),(8,6,[5,1,2,0,3,0,1,4,2,3,2,4,5,0,1]),(256,6,[4,1,0,3,2,3,1,2,0,5,0,4,4,3,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2176,4352,8200,16386],[(513,1068,28580),(48,1069,34110),(80,1070,31655),(528,1071,44120)],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[336,644,1064,3],[],.direct 5 [0,1,2,3,4,4,2,3,3,4,2],.direct 5 [0,1,2,3,4,4,2,3,3,4,2]⟩ (.node ⟨5,[168,322,20,1025],[],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5],.direct 6 [0,1,3,2,2,1,3,3,2,1,4,0,5]⟩ (.node ⟨5,[132,264,544,1088,4098],[(2049,633,44790)],.direct 6 [0,1,2,3,2,4,1,4,1,2,3,5,0],.direct 6 [0,1,2,3,2,4,1,4,1,2,3,5,0]⟩ (.node ⟨6,[130,1028,2112,4128,8200,16896],[],.direct 6 [3,0,1,2,4,2,5,1,0,4,3,1,0,3,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,4352,16388],[(513,1030,43680),(8193,1028,44790),(8224,1025,15135)],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1],.direct 5 [4,1,2,3,0,3,1,0,2,0,2,4,4,3,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,320,1032,4112],[(2049,582,44790),(34,587,44785),(514,593,30750),(544,602,36145),(2080,603,44790)],.direct 6 [0,3,1,2,5,2,1,2,4,5,0,4,3],.direct 6 [0,3,1,2,5,2,1,2,4,5,0,4,3]⟩ (.node ⟨6,[1104,130,2049,8200],[(36,858,31520),(260,860,31520),(16388,866,44790),(4128,873,44790),(16416,870,44790),(768,874,31520),(4352,875,16990),(16896,876,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8224,16386],[(72,1106,44605),(520,1097,23720),(80,1097,38125),(144,1109,44760),(528,1118,17895),(640,1109,17895)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,272,513],[(12,156,44790),(68,156,44760),(1032,160,40740),(1088,160,40770)],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨3,[12,160,272,513,1088],[],.direct 5 [0,1,3,4,3,1,3,2,4,2,0],.direct 5 [0,1,3,4,3,1,3,2,4,2,0]⟩ (.node ⟨5,[132,264,528],[(1025,398,44790),(2049,390,44790),(4097,386,44790),(34,439,43710),(66,440,30750),(4098,451,44790),(2080,452,44790),(1088,453,44790)],.direct 6 [0,4,1,2,3,2,5,2,3,1,5,0,4],.direct 6 [0,4,1,2,3,2,5,2,3,1,5,0,4]⟩ (.node ⟨5,[20,136,544,1088,4097],[(258,624,44790),(2304,629,44790)],.direct 6 [0,5,2,3,1,3,2,2,4,5,0,4,1],.direct 6 [0,5,2,3,1,3,2,2,4,5,0,4,1]⟩ (.node ⟨6,[130,1040,2049,4128,8200,16896],[],.direct 5 [0,1,4,2,3,4,2,3,1,3,0,2,1,0,4],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,2049,8200],[(768,1008,25800),(4352,1009,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1088,2049,4098],[(24,554,30710),(40,575,29630),(264,578,44790),(272,564,43705),(528,536,30745),(544,581,44790)],.direct 6 [0,2,1,4,4,5,2,3,2,5,0,1,3],.direct 6 [0,2,1,4,4,5,2,3,2,5,0,1,3]⟩ (.node ⟨6,[1025,2052,16448],[(130,795,37890),(258,777,37890),(4098,777,44790),(8194,795,44790),(40,799,22195),(264,768,37890),(520,768,20925),(8200,777,20925),(48,768,34095),(144,777,34095),(528,799,42265),(4112,768,44790),(4128,768,22195),(8224,777,22195),(640,777,42265),(8320,795,42265),(768,768,42265),(4352,799,44790)],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0],.hitDisj [(2,6,[1,0,3,4,5,4,0,2,3,1,0,2,5,4,1]),(8,6,[1,4,2,0,5,2,0,4,3,3,0,1,5,4,2]),(16,6,[1,5,2,4,0,2,0,3,4,3,0,1,1,5,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8200,16416],[(66,1106,16695),(130,1065,44790),(80,1107,16695),(144,1075,31460),(528,1108,14115),(640,1097,13625)],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[132,2049],[(34,283,44750),(66,281,43640),(258,284,44790),(514,278,30750),(4098,285,44790),(24,280,30710),(40,286,29630),(264,287,44790),(1032,288,44790),(272,283,44790),(528,276,30745),(4112,289,44790),(544,290,44790),(320,286,44790),(1088,291,44790),(1536,292,43640)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.hitDisj [(2,5,[0,0,3,4,3,4,2,4,1,3,2,1,0]),(8,5,[0,4,3,0,3,2,4,1,4,3,0,2,1]),(16,5,[0,3,1,2,0,2,3,2,3,4,4,1,0]),(32,6,[0,3,1,2,4,0,5,2,5,3,0,1,4])]⟩ (.node ⟨5,[168,20,258,1088],[(2049,494,44790),(4097,495,44790)],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,4,5],.direct 6 [0,2,3,1,1,2,3,3,1,2,0,4,5]⟩ (.node ⟨5,[132,264,528,1088,2080,4097],[],.direct 6 [0,5,2,3,1,3,5,3,4,2,0,4,1],.direct 0 []⟩ (.node ⟨6,[130,1025,2112,4112,8200,16388],[],.direct 6 [0,1,2,3,4,3,4,2,1,5,4,2,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2056,4097,16388],[(8224,1047,15135),(768,1046,27145)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,66,1025,2304],[],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5]⟩ (.node ⟨6,[1025,4098,8200,16388],[(48,908,22360),(80,917,22150),(144,918,6970),(528,919,29670),(2112,920,22185),(640,921,29665),(2176,922,13625),(768,923,4475)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,3,4,1,2,5,2,0,0,1,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,130,513,2056,4352],[],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[12,1025],[(34,86,41850),(258,85,44790),(80,92,44790),(272,93,41850),(528,94,44790),(96,95,41850),(160,96,44790),(640,97,41850)],.direct 5 [0,1,3,2,3,4,3,4,1,0,2],.direct 5 [0,1,3,2,3,4,3,4,1,0,2]⟩ (.node ⟨3,[12,258,1088],[(513,136,44790),(528,146,44790),(160,147,44790),(640,148,41850)],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨3,[136,258,528,1088],[],.direct 5 [1,0,3,2,3,0,3,4,2,4,1],.direct 5 [1,0,3,2,3,0,3,4,2,4,1]⟩ (.node ⟨5,[132,2049,4098],[(24,407,30710),(40,424,29630),(264,425,29600),(1032,426,44790),(272,414,44790),(528,393,30745),(544,427,29665),(320,428,44790),(1088,429,44790),(1536,430,43640)],.direct 6 [0,2,1,4,4,2,5,3,4,2,0,1,3],.direct 6 [0,2,1,4,4,2,5,3,4,2,0,1,3]⟩ (.node ⟨5,[132,264,528,2049,4098],[(1088,625,44790)],.direct 6 [0,2,1,3,3,4,2,4,2,5,5,1,0],.direct 6 [0,2,1,3,3,4,2,4,2,5,5,1,0]⟩ (.node ⟨6,[1104,130,260,2056,8193,16896],[],.direct 6 [2,1,3,5,0,5,1,0,4,0,2,3,4,5,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1028,2112,4098,8224],[(513,989,8530),(16385,998,44790),(264,999,42355),(520,996,27150),(144,998,13710),(528,989,39610),(640,989,13710),(768,996,20665),(16896,989,44790)],.direct 5 [3,0,1,4,2,1,2,0,4,4,2,3,3,0,1],.direct 6 [3,0,1,4,2,1,2,0,4,4,2,3,3,0,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[20,160,258,2049],[(1032,560,44790),(1088,560,44750),(1536,560,44725)],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4]⟩ (.node ⟨6,[1025,4098,16388],[(40,749,8350),(72,762,8350),(264,759,6380),(520,763,29670),(2056,762,44790),(8200,749,44790),(48,753,8350),(80,764,35180),(144,765,42920),(528,766,29670),(8224,767,44790),(2112,768,22185),(640,766,8410),(2176,764,11475),(8320,753,44790),(768,769,29665)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.hitDisj [(8,6,[0,1,2,0,3,2,3,4,1,5,3,0,0,4,5]),(16,6,[3,2,0,5,0,1,4,2,5,3,0,4,1,2,3]),(32,6,[1,2,0,3,4,0,5,4,0,4,0,5,1,3,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8320,16416],[(66,1077,34095),(258,1071,38310),(260,1083,42130),(768,1098,39625)],.direct 5 [0,3,4,1,2,1,2,4,3,0,2,4,3,1,0],.direct 5 [0,3,4,1,2,1,2,4,3,0,2,4,3,1,0]⟩ (.leaf) (.leaf)))) (.node ⟨4,[132,320,528,1032],[(3,226,44790)],.direct 5 [0,0,1,2,3,4,3,2,2,1,4],.direct 5 [0,0,1,2,3,4,3,2,2,1,4]⟩ (.node ⟨5,[168,20,1025,2304],[(66,493,44790),(514,502,44790),(4098,504,44790)],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0],.direct 6 [0,5,3,1,4,2,3,3,4,5,1,2,0]⟩ (.node ⟨5,[132,258,1032,2080,4112],[],.direct 6 [0,1,2,3,3,5,4,4,3,5,0,2,1],.direct 6 [0,1,2,3,3,5,4,4,3,5,0,2,1]⟩ (.node ⟨6,[130,1025,2052,4352,8200,16896],[],.direct 6 [0,1,2,3,4,5,4,2,3,3,4,0,0,1,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,260,2049,4128],[(520,1038,27145),(8200,1039,31520),(16896,1042,44790)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,544,1088,2304],[(4097,554,29665),(4098,611,44790),(24,612,38310),(4112,613,29665)],.direct 6 [0,3,1,5,1,2,3,4,3,1,0,2,4],.direct 6 [0,3,1,5,1,2,3,4,3,1,0,2,4]⟩ (.node ⟨6,[1104,130,260,16896],[(2049,863,44790),(4097,863,27145),(8193,882,44790),(40,897,13065),(2056,899,44790),(8200,863,2975),(4128,899,27145),(8224,863,13065),(6144,897,44790)],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 6 [4,1,2,3,0,5,1,0,3,0,2,4,4,5,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2112,4098,8224,16896],[(264,1130,42355),(144,1129,41060)],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1],.direct 5 [4,0,1,2,3,1,3,0,2,2,3,4,4,0,1]⟩ (.leaf) (.leaf))))) (.node ⟨3,[140,258,513,1088],[],.direct 5 [0,1,2,3,2,1,2,4,3,4,0],.direct 5 [0,1,2,3,2,1,2,4,3,4,0]⟩ (.node ⟨4,[1064,3,384],[(68,207,29640),(516,208,36085),(80,208,43705),(528,207,44790)],.direct 6 [0,1,4,2,3,3,4,2,5,3,4],.direct 6 [0,1,4,2,3,3,4,2,5,3,4]⟩ (.node ⟨5,[132,544,1088],[(2049,427,44790),(4097,403,29665),(258,456,43710),(4098,480,44790),(24,481,44760),(264,446,44790),(272,444,29665),(4112,482,29665),(2304,477,44790)],.direct 6 [0,3,1,5,1,2,3,4,3,1,0,2,4],.direct 6 [0,3,1,5,1,2,3,4,3,1,0,2,4]⟩ (.node ⟨5,[132,258,1032,2049,4112],[(544,634,43710)],.direct 6 [0,2,1,3,3,5,4,4,3,5,0,1,2],.direct 6 [0,2,1,3,3,5,4,4,3,5,0,1,2]⟩ (.node ⟨6,[130,1040,2049,4352,8200,16388],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,2049,4098,8320],[(264,1013,21565),(520,1014,25800),(768,1013,6855)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,544,4112],[(1025,552,44790),(2049,568,44790),(66,585,36080),(1088,590,44790)],.direct 6 [0,3,1,2,1,2,3,2,3,1,4,5,0],.direct 6 [0,3,1,2,1,2,3,2,3,1,4,5,0]⟩ (.node ⟨6,[1104,16420,2049,8320],[(258,828,10545),(4098,829,44790),(264,825,21565),(520,830,44790),(768,825,6855),(4352,828,44790)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 6 [3,2,0,4,1,1,2,0,4,4,3,0,5,3,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1028,2056,4112,8194,16385],[(640,1096,16390),(768,1096,3790)],.direct 6 [0,1,2,3,4,3,4,2,1,5,0,2,1,0,5],.direct 6 [0,1,2,3,4,3,4,2,1,5,0,2,1,0,5]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,322,1536],[(2049,335,38240),(4097,335,36085),(20,336,44790),(2052,337,44790),(4112,337,43705)],.direct 6 [0,1,3,2,2,1,3,3,2,1,0,4,5],.direct 6 [0,1,3,2,5,1,3,3,2,1,0,4,5]⟩ (.node ⟨5,[168,1088,2052,4098],[(272,522,44790),(528,520,30710)],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4],.direct 6 [0,2,3,1,4,2,3,3,5,2,1,0,4]⟩ (.node ⟨5,[20,136,544,1088,2304,4098],[],.direct 6 [0,1,2,3,4,5,1,5,1,4,3,2,0],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2056,8193,16416],[(260,1050,44790),(768,1038,3395),(4352,1024,44790)],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1],.direct 5 [3,1,2,4,0,4,1,0,2,0,2,3,3,4,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,272,1088,2049,4098],[(516,617,36085)],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3],.direct 6 [0,4,5,1,1,2,4,3,4,5,0,2,3]⟩ (.node ⟨6,[1028,2112,4128,8194],[(513,956,2050),(16385,967,44790),(264,968,42355),(520,918,27150),(144,968,22195),(528,918,20490),(640,918,26965),(768,918,20665),(16896,956,44790)],.direct 5 [4,0,1,3,2,3,2,1,0,4,2,1,0,3,4],.direct 6 [2,0,1,3,4,1,4,5,0,5,2,3,0,2,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2049,4352,8200,16416],[],.direct 5 [2,1,4,3,0,0,1,4,3,3,2,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub30 : BTree Row := .node ⟨1,[56,68,130,257],[],.direct 6 [0,1,2,3,4,5,3,4,5],.direct 6 [0,1,2,3,4,5,3,4,5]⟩ (.node ⟨2,[12,144,288,513],[(66,51,44610)],.direct 6 [0,5,2,3,4,4,5,2,3,1],.direct 6 [0,5,2,3,4,4,5,2,3,1]⟩ (.node ⟨3,[140,258,1025],[(80,126,43680),(528,127,44790),(96,127,41850)],.direct 6 [0,1,2,3,2,1,2,4,3,0,5],.direct 6 [0,1,2,3,2,1,2,4,3,0,5]⟩ (.node ⟨3,[160,258,513,1032],[(20,166,43710),(68,170,44760),(80,171,44760)],.direct 5 [0,1,4,2,4,1,4,3,2,3,0],.direct 5 [0,1,4,2,4,1,4,3,2,3,0]⟩ (.node ⟨5,[168,272,2052],[(1025,357,44790),(4097,351,43680),(66,367,38305),(514,376,38305),(4098,377,44790),(1088,378,44790),(1536,379,43680)],.direct 6 [0,2,3,1,1,2,3,3,4,2,0,4,5],.direct 6 [0,2,3,1,1,2,3,3,4,2,0,4,5]⟩ (.node ⟨5,[132,264,544,1088,4097],[],.direct 6 [0,4,2,3,2,3,4,1,4,2,0,5,1],.direct 6 [0,4,2,3,2,3,4,1,4,2,0,5,1]⟩ (.node ⟨6,[1104,130,260,2056,4097,16416],[],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,2052,4128,16386],[(72,949,8530),(264,969,41850),(520,959,22830),(8200,949,44790),(80,947,8530),(144,944,22410),(528,974,23705),(640,974,22410),(8320,947,44790),(768,991,22830)],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],.direct 6 [0,1,2,3,4,4,3,5,1,0,2,3,1,5,0]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,528,1025],[(34,523,43710),(66,529,38240),(4098,548,44790),(2080,551,44790)],.direct 6 [0,4,2,3,2,3,4,3,4,1,1,0,5],.direct 6 [0,4,2,3,2,3,4,3,4,1,1,0,5]⟩ (.node ⟨6,[1104,16420,258],[(513,695,25800),(2049,699,44790),(4097,704,23965),(8193,695,18040),(520,700,25800),(2056,695,37820),(8200,697,39430),(640,697,23965),(2176,695,6855),(8320,700,6855),(6144,704,10545)],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.hitDisj [(1,6,[0,1,3,5,2,2,1,4,5,4,0,3,2,0,1]),(8,6,[5,1,2,0,3,0,1,4,2,3,2,4,5,0,1]),(128,6,[3,2,0,4,1,1,2,0,0,3,0,5,5,4,2])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4098,8224,16896],[(132,1072,44610),(260,1073,4475),(80,1074,8600),(144,1075,15935)],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4],.direct 5 [0,1,4,2,3,4,3,1,2,2,3,0,0,1,4]⟩ (.leaf) (.leaf)))) (.node ⟨4,[336,1064,3,132],[],.direct 5 [0,1,4,2,3,3,4,2,2,3,4],.direct 5 [0,1,4,2,3,3,4,2,2,3,4]⟩ (.node ⟨5,[168,322,20,2049],[(1536,490,44790)],.direct 6 [0,1,3,2,2,4,3,3,2,5,0,4,1],.direct 6 [0,1,3,2,2,4,3,3,2,5,0,4,1]⟩ (.node ⟨5,[132,264,544,1088,4112],[(2049,632,44790)],.direct 6 [0,3,1,2,1,4,3,4,3,1,2,5,0],.direct 6 [0,3,1,2,1,4,3,4,3,1,2,5,0]⟩ (.node ⟨6,[130,260,1040,6144,8200,16385],[],.direct 5 [0,1,2,3,4,4,1,2,3,3,0,2,4,0,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2052,4128,16385],[(264,1023,22270),(520,1029,33590),(8200,1026,44790),(768,1030,33590)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,258,528,2080],[(1025,545,44790),(4097,571,44790),(1032,602,44790),(1088,598,44790)],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨6,[1104,130,2049,4128],[(260,861,44790),(16388,867,44790),(264,862,31940),(520,871,27145),(8200,873,44790),(768,877,27145),(16896,878,44790)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 6 [2,1,3,4,0,4,1,3,5,5,2,3,0,2,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4352,8320,16388],[(66,1112,5735),(48,1114,27010),(80,1099,27010),(528,1092,27010)],.direct 5 [0,3,1,2,4,2,3,4,1,4,1,0,0,2,3],.direct 5 [0,3,1,2,4,2,3,4,1,4,1,0,0,2,3]⟩ (.leaf) (.leaf))))) (.node ⟨3,[160,258,528],[(1025,143,41820),(12,151,44790),(68,154,41820),(1032,160,44790),(1088,159,44790)],.direct 5 [1,0,3,3,2,0,4,3,2,1,4],.direct 5 [1,0,3,3,2,0,4,3,2,1,4]⟩ (.node ⟨4,[1064],[(644,177,30750),(336,177,44790),(3,178,44790),(68,179,36085),(132,180,44790),(516,180,36085),(80,180,43705),(272,180,29640),(528,179,43705),(320,180,38240),(384,179,44790),(640,180,30710)],.direct 5 [0,0,3,1,2,2,3,1,1,2,3],.direct 4 [0,0,3,1,2,2,3,1,1,2,3]⟩ (.node ⟨5,[132,320,4098],[(1025,387,44790),(2049,428,44790),(24,454,38310),(40,443,29600),(1032,455,44790),(528,453,36145),(544,456,36145),(2080,457,44790),(1536,458,44790)],.direct 6 [0,1,2,5,2,5,4,3,1,2,4,0,3],.direct 6 [0,1,2,5,2,5,4,3,1,2,4,0,3]⟩ (.node ⟨5,[132,320,1032,2080,4097],[(514,625,30750),(528,627,36145)],.direct 6 [0,4,2,3,3,5,4,1,3,5,0,2,1],.direct 6 [0,4,2,3,3,5,4,1,3,5,0,2,1]⟩ (.node ⟨6,[130,1040,2052,4097,8200,16416],[],.direct 6 [0,1,2,3,4,4,3,2,1,5,0,3,1,0,5],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,130,2056,8193],[(768,1010,25800),(4352,1011,44790)],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2304,4097],[(34,565,43640),(66,575,43640),(514,577,30750),(528,576,30745),(544,559,29665)],.direct 6 [0,4,2,3,3,5,4,1,3,5,0,2,1],.direct 6 [0,4,2,3,3,5,4,1,3,5,0,2,1]⟩ (.node ⟨6,[1025,2052,4352],[(66,779,25730),(130,796,37890),(8194,796,44790),(16386,779,44790),(40,799,19615),(72,769,25730),(520,769,27145),(8200,779,6970),(48,769,19615),(80,769,12560),(144,779,39580),(528,799,27145),(8224,779,19615),(16416,769,44790),(16448,799,44790),(640,779,27145),(8320,796,27145),(16896,769,37890)],.direct 5 [0,2,1,3,4,3,2,4,1,4,1,0,0,3,2],.hitDisj [(2,6,[1,0,0,5,3,4,2,3,0,3,0,5,1,4,2]),(8,6,[1,4,2,0,5,2,3,4,0,0,3,1,5,4,2]),(16,6,[1,5,0,3,0,3,4,2,0,2,0,1,1,5,4])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2052,4352,8200,16386],[(48,1075,34110),(80,1075,3730),(144,1102,44760),(528,1100,39610),(640,1109,38070)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0]⟩ (.leaf) (.leaf)))) (.node ⟨5,[1025,2052],[(34,279,44750),(66,292,30720),(258,279,44720),(514,292,30750),(4098,293,44790),(24,288,38280),(40,285,36120),(136,288,38310),(264,285,36150),(272,282,44725),(528,291,38245),(4112,294,44790),(160,282,44785),(544,289,36085),(192,291,38305),(320,289,36145),(4224,294,44760)],.direct 6 [0,3,2,4,2,4,1,4,5,2,1,0,3],.hitDisj [(2,5,[0,0,2,4,4,3,2,2,4,1,1,3,0]),(8,6,[0,5,2,0,4,3,5,2,4,1,1,3,0]),(16,5,[0,4,1,2,0,4,1,1,3,4,2,3,0]),(32,5,[0,2,3,1,3,0,2,4,2,3,1,0,4])]⟩ (.node ⟨5,[168,20,320,514],[(1025,501,44790),(2049,496,44790),(4097,501,29600)],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5],.direct 6 [0,2,3,1,1,2,3,3,1,4,4,0,5]⟩ (.node ⟨5,[20,136,320,514,1025,2080],[],.direct 6 [0,2,3,4,4,2,3,3,4,1,1,0,5],.direct 0 []⟩ (.node ⟨6,[130,768,1025,2112,4112,16388],[],.direct 5 [0,1,2,4,3,4,3,2,1,0,3,2,1,4,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,2049,4128,16896],[(260,1042,44790),(264,1041,2975),(8200,1048,44790)],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3],.direct 5 [2,4,3,1,0,3,1,0,4,0,2,1,4,2,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,20,258,1088,2049],[],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨6,[1025,2052,4098,8200],[(48,909,26110),(80,924,19630),(144,925,14710),(528,926,27150),(16416,927,44790),(16448,928,44790),(640,929,27150),(768,930,15195),(16896,931,44790)],.direct 5 [0,1,2,3,4,4,3,1,2,0,2,3,4,1,0],.direct 6 [0,1,2,3,4,3,4,1,2,5,2,0,0,1,5]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,16420,258,640,2049,8200],[],.direct 5 [3,2,0,4,1,1,2,0,4,4,3,0,1,3,2],.direct 0 []⟩ (.leaf) (.leaf)))))) (.node ⟨3,[12,34],[(513,87,44790),(1025,86,41850),(80,98,44790),(272,99,44790),(528,100,44790),(1088,101,41850),(640,102,41850)],.direct 5 [1,0,3,4,3,2,3,2,0,1,4],.direct 5 [1,0,3,4,3,2,3,2,0,1,4]⟩ (.node ⟨3,[12,528,1025],[(34,134,44790),(258,131,44790),(96,149,41850),(160,150,44790)],.direct 5 [0,1,3,2,3,4,3,4,1,0,2],.direct 5 [0,1,3,2,3,4,3,4,1,0,2]⟩ (.node ⟨3,[136,272,513,1088],[(34,171,44790)],.direct 5 [0,1,4,3,4,1,4,2,3,2,0],.direct 5 [0,1,4,3,4,1,4,2,3,2,0]⟩ (.node ⟨5,[132,320,2049],[(34,415,44785),(514,398,30750),(4098,428,44790),(24,388,38310),(40,415,29600),(1032,431,44790),(528,386,36145),(4112,432,44790),(544,420,36145),(1536,424,44790)],.direct 6 [0,4,1,3,3,4,2,2,3,4,5,1,0],.direct 6 [0,4,1,3,3,4,2,2,3,4,5,1,0]⟩ (.node ⟨5,[132,258,528,1032,2049],[],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4],.direct 6 [0,2,1,3,3,2,5,4,3,2,0,1,4]⟩ (.node ⟨6,[1104,130,768,2056,8224,16388],[],.direct 6 [5,1,2,3,0,0,1,4,2,5,2,4,0,3,1],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1025,4112,8224,16388],[(66,945,25720),(130,999,44790),(258,945,40840),(72,990,24460),(264,990,39580),(520,990,29670),(2056,990,44790),(2112,995,44785),(640,945,29665),(2176,945,44785),(768,995,29665)],.direct 6 [0,3,1,4,2,2,4,3,1,5,1,0,0,3,5],.direct 6 [0,3,1,4,2,2,4,3,1,5,1,0,0,3,5]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,272,2049,4098],[(40,561,44760),(1032,562,44790),(544,563,29665),(1088,564,43705),(1536,565,44790)],.direct 6 [0,2,1,4,3,4,2,4,2,5,0,1,3],.direct 6 [0,2,1,4,3,4,2,4,2,5,0,1,3]⟩ (.node ⟨6,[1025,2052,8200],[(66,770,29960),(130,771,4390),(258,764,25730),(4098,750,44790),(16386,756,44790),(48,753,25720),(80,772,25730),(144,754,24460),(528,773,42270),(4112,774,27150),(4128,775,14710),(16416,776,44790),(16448,777,20925),(640,778,42265),(768,755,25730),(4352,779,6970),(16896,780,44790)],.direct 5 [0,3,1,2,4,4,2,3,1,0,1,2,4,3,0],.hitDisj [(2,6,[3,0,1,2,4,5,2,4,1,4,0,2,3,0,5]),(16,6,[1,3,4,2,0,2,0,3,4,1,0,5,5,3,1]),(32,6,[2,4,0,1,3,0,5,3,0,3,0,1,4,2,5])]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8194,16388],[(640,1099,41835),(768,1100,42130)],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1],.direct 5 [0,1,2,3,4,3,1,4,2,4,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨4,[1064,3,68,384,528],[],.direct 6 [0,1,4,2,5,3,5,2,5,3,4],.direct 6 [0,1,4,2,5,3,5,2,5,3,4]⟩ (.node ⟨5,[168,272,514,1025],[(68,505,44790),(2052,506,44790)],.direct 6 [0,2,4,1,4,2,5,3,5,4,1,0,3],.direct 6 [0,2,4,1,4,2,5,3,5,4,1,0,3]⟩ (.node ⟨5,[132,258,1088,2080,4112],[],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3],.direct 6 [0,1,2,4,4,1,5,3,4,1,0,2,3]⟩ (.node ⟨6,[130,260,1040,6144,8224,16896],[],.direct 5 [3,0,1,4,2,2,0,1,4,4,3,1,2,3,0],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,130,260,2049,16416],[(520,1037,44790),(8200,1041,31520)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,1032,2304,4098],[(528,604,30745),(544,613,44790)],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4],.direct 6 [0,1,2,3,4,3,1,3,1,5,0,2,4]⟩ (.node ⟨6,[1104,130,260,6144],[(513,846,30265),(8193,883,44790),(16385,846,16390),(40,897,10545),(520,894,44790),(8200,846,31520),(8224,846,15135),(16416,894,27145),(16896,897,44790)],.direct 5 [2,1,3,4,0,0,1,3,4,4,2,3,0,2,1],.direct 6 [4,1,3,5,0,0,1,3,2,5,2,3,0,4,1]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4112,8224,16388],[(66,1079,15970),(130,1130,44790),(258,1066,15970),(640,1112,21150),(768,1127,35225)],.direct 6 [0,4,1,2,3,3,4,5,1,5,1,0,0,2,4],.direct 6 [0,4,1,2,3,3,4,5,1,5,1,0,0,2,4]⟩ (.leaf) (.leaf))))) (.node ⟨3,[140,34,80,513],[],.direct 6 [0,1,2,3,5,4,2,4,1,5,0],.direct 6 [0,1,2,3,5,4,2,4,1,5,0]⟩ (.node ⟨4,[1064,3,132],[(80,209,1905),(272,209,44790),(528,208,44790),(320,210,44790)],.direct 5 [0,1,4,2,3,3,4,2,2,3,4],.direct 5 [0,1,4,2,3,3,4,2,2,3,4]⟩ (.node ⟨5,[132,1032,2304],[(4097,430,44790),(34,450,44750),(66,458,43640),(514,472,30750),(4098,478,44790),(528,466,30745),(4112,483,44790),(544,484,44790)],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4],.direct 6 [0,3,1,2,4,2,3,2,3,5,0,1,4]⟩ (.node ⟨5,[132,258,1088,2049,4112],[(40,635,43640),(544,635,43710)],.direct 6 [0,2,1,3,3,5,4,4,3,5,0,1,2],.direct 6 [0,2,1,3,3,5,4,4,3,5,0,1,2]⟩ (.node ⟨6,[130,1028,2049,4112,8200,16448],[],.direct 5 [0,1,2,3,4,2,3,4,1,4,0,3,1,0,2],.direct 0 []⟩ (.leaf) (.leaf)) (.leaf)) (.node ⟨6,[1104,16420,520,2049,8320],[(258,1014,44790),(4098,1014,25800),(4352,1014,6855)],.direct 6 [3,4,0,2,1,1,2,4,0,3,0,2,1,5,3],.direct 6 [3,4,0,2,1,1,2,4,0,3,0,2,1,5,3]⟩ (.leaf) (.leaf))) (.node ⟨5,[132,264,544,1088],[(2049,563,44790),(4097,526,44790),(4098,589,44790),(4112,590,44790)],.direct 6 [0,3,1,2,1,2,3,2,3,1,0,5,4],.direct 6 [0,3,1,2,1,2,3,2,3,1,0,5,4]⟩ (.node ⟨6,[1104,16420,130,264],[(513,812,25800),(2049,824,44790),(4097,831,44790),(8193,812,18040),(6144,832,44790)],.direct 5 [3,2,0,4,1,4,2,1,0,1,0,3,3,4,2],.direct 6 [3,2,0,4,1,1,2,0,5,4,3,0,1,3,2]⟩ (.leaf) (.leaf)) (.node ⟨6,[1025,2056,4098,8224,16388],[(80,1082,39610),(144,1116,39610),(528,1096,27010),(640,1113,2950),(768,1117,4475)],.direct 6 [0,1,2,3,4,4,1,5,2,5,2,0,0,3,1],.direct 6 [0,1,2,3,4,4,1,5,2,5,2,0,0,3,1]⟩ (.leaf) (.leaf)))) (.node ⟨5,[168,20,2049],[(66,338,38305),(258,339,44790),(514,340,44790),(4098,341,44790),(320,342,44790),(1088,343,44790),(1536,344,44790)],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4],.direct 6 [0,4,3,1,1,2,3,3,1,5,0,2,4]⟩ (.node ⟨5,[20,160,258,1025],[],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5],.direct 6 [0,2,3,1,4,2,3,3,4,2,1,0,5]⟩ (.node ⟨5,[132,264,514,1088,2080,4112],[],.direct 6 [0,1,2,3,4,3,5,3,5,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,260,520,6144],[(8193,1051,44790),(16385,1026,16390),(8224,1026,15135),(16416,1058,44790)],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4],.direct 5 [2,3,4,1,0,4,1,0,3,0,2,1,3,2,4]⟩ (.leaf) (.leaf))) (.node ⟨5,[168,272,1088,2052,4097],[(514,616,44790)],.direct 6 [0,2,4,1,1,2,4,3,5,2,0,5,3],.direct 6 [0,2,4,1,1,2,4,3,5,2,0,5,3]⟩ (.node ⟨6,[1025,2052,4112,16386],[(40,921,17050),(72,937,44180),(264,959,7030),(520,957,22830),(8200,919,44790),(8224,946,44790),(640,964,5120),(8320,935,44790),(768,969,22830)],.direct 5 [0,1,2,4,3,2,3,1,4,4,3,0,0,1,2],.direct 6 [0,1,2,4,3,3,4,5,1,0,2,4,1,5,0]⟩ (.leaf) (.leaf)) (.node ⟨6,[1104,130,2052,4097,8200,16416],[],.direct 6 [2,1,3,4,0,0,1,3,5,5,2,4,0,2,1],.direct 0 []⟩ (.leaf) (.leaf))))))
private def sub7 : BTree Row := .node ⟨0,[132],[(24,8,44790),(72,9,44610),(96,8,44400)],.direct 5 [0,1,2,4,3,2,4,3],.direct 5 [0,1,2,4,3,2,4,3]⟩ sub15 sub23
private def sub11 : BTree Row := .node ⟨1,[56],[(257,15,41850),(130,15,44790),(68,15,38305)],.direct 6 [0,1,2,3,4,5,2,1,0],.split 0 (.hitDisj [(1,5,[0,0,1,2,3,4,1,0,4])]) (.direct 6 [0,1,2,3,4,5,2,1,0])⟩ sub19 sub27
private def sub9 : BTree Row := .node ⟨0,[24,36],[],.direct 6 [0,1,2,3,4,5,3,2],.direct 6 [0,1,2,3,4,5,3,2]⟩ sub17 sub25
private def sub13 : BTree Row := .node ⟨1,[24],[(257,18,44790),(130,17,44790),(68,17,38305),(288,20,44790)],.direct 5 [0,1,2,3,4,3,2,1,0],.direct 5 [0,1,2,3,4,3,2,1,0]⟩ sub21 sub29
private def sub8 : BTree Row := .node ⟨0,[24,132],[(96,10,44790)],.direct 5 [0,1,2,3,4,2,3,4],.direct 5 [0,1,2,3,4,2,3,4]⟩ sub16 sub24
private def sub12 : BTree Row := .node ⟨1,[130],[(257,16,44790),(68,16,33895),(24,17,44790),(40,18,41850),(72,19,20925),(48,17,20925),(288,19,44790)],.direct 5 [1,0,2,4,3,4,2,3,1],.direct 5 [1,0,2,4,3,4,2,3,1]⟩ sub20 sub28
private def sub10 : BTree Row := .node ⟨0,[24,96,132],[],.direct 5 [0,1,2,3,4,2,3,4],.direct 5 [0,1,2,3,4,2,3,4]⟩ sub18 sub26
private def sub14 : BTree Row := .node ⟨1,[144],[(257,19,41850),(68,19,33895),(40,20,41850),(72,21,33895),(288,21,44790)],.direct 5 [0,1,2,3,3,3,2,1,0],.direct 4 [0,1,2,3,3,3,2,1,0]⟩ sub22 sub30
private def sub3 : BTree Row := .node ⟨3,[],[(140,52,44790),(84,52,43710),(513,53,43710),(1025,53,44790),(34,53,40740),(258,53,41850),(12,54,44790),(20,54,43710),(68,54,44760),(132,54,43680),(136,55,44790),(264,56,41850),(1032,56,44790),(80,55,43710),(272,56,40770),(528,56,43710),(96,56,41820),(160,56,40740),(1088,56,44760),(640,56,43680)],.direct 5 [0,1,2,2,3,1,4,2,3,0,4],.hitDisj [(1,5,[0,0,3,3,4,0,2,1,4,1,2]),(2,5,[0,0,3,3,2,1,4,1,2,0,4]),(4,5,[0,1,0,2,3,1,3,4,2,4,0]),(8,5,[0,1,2,0,2,3,3,4,1,4,0]),(16,5,[0,1,2,2,0,3,4,3,1,0,4]),(32,5,[1,0,4,3,4,0,2,3,0,1,2])]⟩ sub7 sub11
private def sub5 : BTree Row := .node ⟨5,[],[(546,227,29670),(322,227,36150),(532,227,30750),(196,227,38310),(280,227,43710),(168,227,44790),(1025,228,44790),(2049,228,38310),(4097,228,29670),(34,229,43680),(66,229,30720),(258,229,43710),(514,229,30750),(4098,230,29670),(20,229,44760),(68,229,29640),(132,229,44790),(516,229,29670),(2052,230,38310),(24,229,38280),(40,229,36120),(136,229,38310),(264,229,36150),(1032,230,44790),(272,229,43705),(528,229,30745),(4112,230,29665),(160,229,44785),(544,229,29665),(2080,230,38305),(192,229,38305),(320,229,36145),(1088,230,44785),(4224,230,29605),(2304,230,38245),(1536,230,44725)],.hitDisj [(1,5,[0,2,4,3,3,1,4,4,3,0,0,1,2]),(2,5,[0,0,3,1,3,1,2,1,4,3,2,4,0]),(4,5,[0,3,0,1,1,3,2,4,1,3,2,0,4]),(8,5,[0,3,1,0,1,2,3,4,3,1,0,2,4]),(16,5,[0,3,1,2,0,3,1,1,4,3,2,4,0]),(32,5,[0,1,3,2,3,0,1,4,1,3,2,0,4]),(64,5,[0,1,2,3,3,1,0,4,3,1,0,2,4])],.split 0 (.hitDisj [(546,5,[0,0,1,2,3,0,4,4,3,0,2,1,0])]) (.hitDisj [(1025,5,[0,1,4,2,2,0,3,3,2,4,0,0,1]),(34,5,[0,0,3,2,4,0,3,3,2,1,1,0,4]),(68,5,[0,2,0,3,3,4,0,1,3,2,0,4,1]),(24,5,[0,1,2,0,0,3,1,4,1,2,0,3,4]),(4224,5,[0,1,2,3,2,3,1,0,4,2,0,4,0]),(2304,5,[0,1,2,3,2,3,1,4,0,2,0,0,4])])⟩ sub9 sub13
private def sub4 : BTree Row := .node ⟨4,[],[(1092,174,43710),(644,174,30750),(1064,174,44790),(392,174,29670),(560,174,38310),(336,174,36150),(3,175,44790),(68,176,38280),(132,176,44760),(516,176,38310),(1028,176,44790),(40,176,36120),(136,176,43680),(264,176,36150),(1032,176,43710),(48,176,29640),(80,176,30720),(272,176,29670),(528,176,30750),(544,176,38305),(1056,176,44785),(320,176,36145),(1088,176,43705),(384,176,29665),(640,176,30745)],.direct 5 [0,0,1,2,3,2,3,1,3,1,2],.direct 4 [0,0,1,2,3,2,3,1,3,1,2]⟩ sub8 sub12
private def sub6 : BTree Row := .node ⟨6,[],[(16897,640,12630),(9217,640,13710),(6145,640,33150),(16450,640,21570),(8322,640,20490),(4354,640,26970),(16420,640,21930),(2180,640,36150),(1284,640,29670),(8232,640,38130),(2120,640,38310),(776,640,30750),(4144,640,44610),(1104,640,44790),(656,640,43710),(513,641,43710),(1025,641,44790),(2049,641,38310),(4097,641,44610),(8193,641,38130),(16385,641,21930),(66,641,43680),(130,641,44760),(258,641,38280),(4098,641,44550),(8194,641,38070),(16386,641,21870),(36,641,43140),(132,641,44400),(260,641,37920),(1028,641,44370),(2052,641,37890),(16388,641,21150),(40,641,40980),(72,641,41160),(264,641,33600),(520,641,41130),(2056,641,33570),(8200,641,17910),(48,641,15060),(80,641,15240),(144,641,14160),(528,641,15210),(1040,641,14130),(4112,641,11430),(4128,641,44505),(8224,641,38025),(16416,641,21825),(1088,641,44145),(2112,641,37665),(16448,641,20925),(640,641,39825),(2176,641,32265),(8320,641,16605),(768,641,7425),(1280,641,6345),(4352,641,3645),(16896,641,8745),(9216,641,13065),(6144,641,32505)],.direct 5 [0,1,2,3,4,2,4,1,3,3,4,0,0,1,2],.split 0 (.hitDisj [(16897,4,[0,0,1,2,3,3,2,0,1,0,1,2,3,0,0])]) (.split 1 (.hitDisj [(16897,4,[0,0,1,2,3,3,2,0,1,0,1,2,3,0,0]),(8322,4,[0,0,1,2,3,3,2,0,1,0,1,2,3,0,0])]) (.split 2 (.hitDisj [(16897,4,[0,0,1,2,3,3,2,0,1,0,1,2,3,0,0]),(8322,4,[0,0,1,2,3,3,2,0,1,0,1,2,3,0,0]),(1284,4,[0,1,0,2,3,2,1,3,0,3,0,0,0,2,1])]) (.hitDisj [(1,6,[0,3,1,5,0,4,3,0,5,0,1,2,2,4,3]),(2,6,[3,0,1,5,0,4,0,1,2,3,0,5,2,4,3]),(4,6,[3,1,0,5,0,0,4,1,2,3,2,4,0,5,3]),(8,6,[3,1,5,0,0,0,1,4,2,2,3,4,0,3,5]),(16,6,[3,1,5,0,0,0,1,2,4,2,4,3,3,0,5]),(32,6,[3,4,0,1,2,0,1,5,0,3,0,5,2,4,3])])))⟩ sub10 sub14
private def sub1 : BTree Row := .node ⟨1,[],[(56,11,44790),(257,12,41850),(130,12,44790),(68,12,38305),(24,13,44790),(40,13,41850),(72,14,38305),(48,13,20925),(144,14,44790),(288,14,41850)],.direct 5 [0,1,2,3,3,3,2,1,0],.direct 4 [0,1,2,3,3,3,2,1,0]⟩ sub3 sub5
private def sub2 : BTree Row := .node ⟨2,[],[(513,33,44790),(18,34,38310),(66,34,38280),(258,34,37920),(12,34,44790),(36,34,44760),(132,34,44400),(72,34,44720),(264,34,44180),(48,34,38240),(144,34,37700),(288,34,37820),(192,34,44300)],.direct 5 [0,1,2,2,4,3,1,4,3,0],.hitDisj [(1,5,[0,1,2,2,4,3,1,4,3,0]),(512,5,[0,1,2,2,4,3,1,4,3,0]),(18,4,[0,0,3,3,0,1,2,2,1,0]),(12,4,[0,3,0,0,3,1,2,2,1,0]),(288,4,[0,1,2,2,1,0,3,3,0,0]),(192,4,[0,1,2,2,1,3,0,0,3,0])]⟩ sub4 sub6
private def fullTree : BTree Row := .node ⟨0,[],[(36,7,44610),(132,7,44790),(24,7,38130),(72,7,38310),(144,7,44760),(96,7,38280)],.direct 5 [0,1,2,3,3,4,4,2],.direct 5 [0,1,2,3,3,4,4,2]⟩ sub1 sub2

private def bL {α : Type} : BTree α → BTree α | .node _ l _ => l | .leaf => .leaf
private def bR {α : Type} : BTree α → BTree α | .node _ _ r => r | .leaf => .leaf
private def bV {α : Type} (p : α → Bool) : BTree α → Bool | .node v _ _ => p v | .leaf => true

private theorem BTree.all_of_split4 {α : Type} {p : α → Bool} {t : BTree α}
    (htop : (bV p t && bV p (bL t) && bV p (bR t)) = true)
    (hll : (bL (bL t)).all p = true) (hlr : (bR (bL t)).all p = true)
    (hrl : (bL (bR t)).all p = true) (hrr : (bR (bR t)).all p = true) : t.all p = true := by
  cases t with
  | leaf => rfl
  | node v l r =>
    cases l with
    | leaf =>
      cases r with
      | leaf => simp_all [BTree.all, bV, bL, bR]
      | node vr rl rr => simp_all [BTree.all, bV, bL, bR]
    | node vl ll lr =>
      cases r with
      | leaf => simp_all [BTree.all, bV, bL, bR]
      | node vr rl rr => simp_all [BTree.all, bV, bL, bR]

set_option maxHeartbeats 128000000 in
private def allCheckedWrap : PLift (fullTree.all (checkRow fullTree) = true) := PLift.up (by
  have c15_top : (bV (checkRow fullTree) sub15 && bV (checkRow fullTree) (bL sub15) && bV (checkRow fullTree) (bR sub15)) = true := by decide +kernel
  have c15_ll : (bL (bL sub15)).all (checkRow fullTree) = true := by decide +kernel
  have c15_lr : (bR (bL sub15)).all (checkRow fullTree) = true := by decide +kernel
  have c15_rl : (bL (bR sub15)).all (checkRow fullTree) = true := by decide +kernel
  have c15_rr : (bR (bR sub15)).all (checkRow fullTree) = true := by decide +kernel
  have chk15 : sub15.all (checkRow fullTree) = true := BTree.all_of_split4 c15_top c15_ll c15_lr c15_rl c15_rr
  have c16_top : (bV (checkRow fullTree) sub16 && bV (checkRow fullTree) (bL sub16) && bV (checkRow fullTree) (bR sub16)) = true := by decide +kernel
  have c16_ll : (bL (bL sub16)).all (checkRow fullTree) = true := by decide +kernel
  have c16_lr : (bR (bL sub16)).all (checkRow fullTree) = true := by decide +kernel
  have c16_rl : (bL (bR sub16)).all (checkRow fullTree) = true := by decide +kernel
  have c16_rr : (bR (bR sub16)).all (checkRow fullTree) = true := by decide +kernel
  have chk16 : sub16.all (checkRow fullTree) = true := BTree.all_of_split4 c16_top c16_ll c16_lr c16_rl c16_rr
  have c17_top : (bV (checkRow fullTree) sub17 && bV (checkRow fullTree) (bL sub17) && bV (checkRow fullTree) (bR sub17)) = true := by decide +kernel
  have c17_ll : (bL (bL sub17)).all (checkRow fullTree) = true := by decide +kernel
  have c17_lr : (bR (bL sub17)).all (checkRow fullTree) = true := by decide +kernel
  have c17_rl : (bL (bR sub17)).all (checkRow fullTree) = true := by decide +kernel
  have c17_rr : (bR (bR sub17)).all (checkRow fullTree) = true := by decide +kernel
  have chk17 : sub17.all (checkRow fullTree) = true := BTree.all_of_split4 c17_top c17_ll c17_lr c17_rl c17_rr
  have c18_top : (bV (checkRow fullTree) sub18 && bV (checkRow fullTree) (bL sub18) && bV (checkRow fullTree) (bR sub18)) = true := by decide +kernel
  have c18_ll : (bL (bL sub18)).all (checkRow fullTree) = true := by decide +kernel
  have c18_lr : (bR (bL sub18)).all (checkRow fullTree) = true := by decide +kernel
  have c18_rl : (bL (bR sub18)).all (checkRow fullTree) = true := by decide +kernel
  have c18_rr : (bR (bR sub18)).all (checkRow fullTree) = true := by decide +kernel
  have chk18 : sub18.all (checkRow fullTree) = true := BTree.all_of_split4 c18_top c18_ll c18_lr c18_rl c18_rr
  have c19_top : (bV (checkRow fullTree) sub19 && bV (checkRow fullTree) (bL sub19) && bV (checkRow fullTree) (bR sub19)) = true := by decide +kernel
  have c19_ll : (bL (bL sub19)).all (checkRow fullTree) = true := by decide +kernel
  have c19_lr : (bR (bL sub19)).all (checkRow fullTree) = true := by decide +kernel
  have c19_rl : (bL (bR sub19)).all (checkRow fullTree) = true := by decide +kernel
  have c19_rr : (bR (bR sub19)).all (checkRow fullTree) = true := by decide +kernel
  have chk19 : sub19.all (checkRow fullTree) = true := BTree.all_of_split4 c19_top c19_ll c19_lr c19_rl c19_rr
  have c20_top : (bV (checkRow fullTree) sub20 && bV (checkRow fullTree) (bL sub20) && bV (checkRow fullTree) (bR sub20)) = true := by decide +kernel
  have c20_ll : (bL (bL sub20)).all (checkRow fullTree) = true := by decide +kernel
  have c20_lr : (bR (bL sub20)).all (checkRow fullTree) = true := by decide +kernel
  have c20_rl : (bL (bR sub20)).all (checkRow fullTree) = true := by decide +kernel
  have c20_rr : (bR (bR sub20)).all (checkRow fullTree) = true := by decide +kernel
  have chk20 : sub20.all (checkRow fullTree) = true := BTree.all_of_split4 c20_top c20_ll c20_lr c20_rl c20_rr
  have c21_top : (bV (checkRow fullTree) sub21 && bV (checkRow fullTree) (bL sub21) && bV (checkRow fullTree) (bR sub21)) = true := by decide +kernel
  have c21_ll : (bL (bL sub21)).all (checkRow fullTree) = true := by decide +kernel
  have c21_lr : (bR (bL sub21)).all (checkRow fullTree) = true := by decide +kernel
  have c21_rl : (bL (bR sub21)).all (checkRow fullTree) = true := by decide +kernel
  have c21_rr : (bR (bR sub21)).all (checkRow fullTree) = true := by decide +kernel
  have chk21 : sub21.all (checkRow fullTree) = true := BTree.all_of_split4 c21_top c21_ll c21_lr c21_rl c21_rr
  have c22_top : (bV (checkRow fullTree) sub22 && bV (checkRow fullTree) (bL sub22) && bV (checkRow fullTree) (bR sub22)) = true := by decide +kernel
  have c22_ll : (bL (bL sub22)).all (checkRow fullTree) = true := by decide +kernel
  have c22_lr : (bR (bL sub22)).all (checkRow fullTree) = true := by decide +kernel
  have c22_rl : (bL (bR sub22)).all (checkRow fullTree) = true := by decide +kernel
  have c22_rr : (bR (bR sub22)).all (checkRow fullTree) = true := by decide +kernel
  have chk22 : sub22.all (checkRow fullTree) = true := BTree.all_of_split4 c22_top c22_ll c22_lr c22_rl c22_rr
  have c23_top : (bV (checkRow fullTree) sub23 && bV (checkRow fullTree) (bL sub23) && bV (checkRow fullTree) (bR sub23)) = true := by decide +kernel
  have c23_ll : (bL (bL sub23)).all (checkRow fullTree) = true := by decide +kernel
  have c23_lr : (bR (bL sub23)).all (checkRow fullTree) = true := by decide +kernel
  have c23_rl : (bL (bR sub23)).all (checkRow fullTree) = true := by decide +kernel
  have c23_rr : (bR (bR sub23)).all (checkRow fullTree) = true := by decide +kernel
  have chk23 : sub23.all (checkRow fullTree) = true := BTree.all_of_split4 c23_top c23_ll c23_lr c23_rl c23_rr
  have c24_top : (bV (checkRow fullTree) sub24 && bV (checkRow fullTree) (bL sub24) && bV (checkRow fullTree) (bR sub24)) = true := by decide +kernel
  have c24_ll : (bL (bL sub24)).all (checkRow fullTree) = true := by decide +kernel
  have c24_lr : (bR (bL sub24)).all (checkRow fullTree) = true := by decide +kernel
  have c24_rl : (bL (bR sub24)).all (checkRow fullTree) = true := by decide +kernel
  have c24_rr : (bR (bR sub24)).all (checkRow fullTree) = true := by decide +kernel
  have chk24 : sub24.all (checkRow fullTree) = true := BTree.all_of_split4 c24_top c24_ll c24_lr c24_rl c24_rr
  have c25_top : (bV (checkRow fullTree) sub25 && bV (checkRow fullTree) (bL sub25) && bV (checkRow fullTree) (bR sub25)) = true := by decide +kernel
  have c25_ll : (bL (bL sub25)).all (checkRow fullTree) = true := by decide +kernel
  have c25_lr : (bR (bL sub25)).all (checkRow fullTree) = true := by decide +kernel
  have c25_rl : (bL (bR sub25)).all (checkRow fullTree) = true := by decide +kernel
  have c25_rr : (bR (bR sub25)).all (checkRow fullTree) = true := by decide +kernel
  have chk25 : sub25.all (checkRow fullTree) = true := BTree.all_of_split4 c25_top c25_ll c25_lr c25_rl c25_rr
  have c26_top : (bV (checkRow fullTree) sub26 && bV (checkRow fullTree) (bL sub26) && bV (checkRow fullTree) (bR sub26)) = true := by decide +kernel
  have c26_ll : (bL (bL sub26)).all (checkRow fullTree) = true := by decide +kernel
  have c26_lr : (bR (bL sub26)).all (checkRow fullTree) = true := by decide +kernel
  have c26_rl : (bL (bR sub26)).all (checkRow fullTree) = true := by decide +kernel
  have c26_rr : (bR (bR sub26)).all (checkRow fullTree) = true := by decide +kernel
  have chk26 : sub26.all (checkRow fullTree) = true := BTree.all_of_split4 c26_top c26_ll c26_lr c26_rl c26_rr
  have c27_top : (bV (checkRow fullTree) sub27 && bV (checkRow fullTree) (bL sub27) && bV (checkRow fullTree) (bR sub27)) = true := by decide +kernel
  have c27_ll : (bL (bL sub27)).all (checkRow fullTree) = true := by decide +kernel
  have c27_lr : (bR (bL sub27)).all (checkRow fullTree) = true := by decide +kernel
  have c27_rl : (bL (bR sub27)).all (checkRow fullTree) = true := by decide +kernel
  have c27_rr : (bR (bR sub27)).all (checkRow fullTree) = true := by decide +kernel
  have chk27 : sub27.all (checkRow fullTree) = true := BTree.all_of_split4 c27_top c27_ll c27_lr c27_rl c27_rr
  have c28_top : (bV (checkRow fullTree) sub28 && bV (checkRow fullTree) (bL sub28) && bV (checkRow fullTree) (bR sub28)) = true := by decide +kernel
  have c28_ll : (bL (bL sub28)).all (checkRow fullTree) = true := by decide +kernel
  have c28_lr : (bR (bL sub28)).all (checkRow fullTree) = true := by decide +kernel
  have c28_rl : (bL (bR sub28)).all (checkRow fullTree) = true := by decide +kernel
  have c28_rr : (bR (bR sub28)).all (checkRow fullTree) = true := by decide +kernel
  have chk28 : sub28.all (checkRow fullTree) = true := BTree.all_of_split4 c28_top c28_ll c28_lr c28_rl c28_rr
  have c29_top : (bV (checkRow fullTree) sub29 && bV (checkRow fullTree) (bL sub29) && bV (checkRow fullTree) (bR sub29)) = true := by decide +kernel
  have c29_ll : (bL (bL sub29)).all (checkRow fullTree) = true := by decide +kernel
  have c29_lr : (bR (bL sub29)).all (checkRow fullTree) = true := by decide +kernel
  have c29_rl : (bL (bR sub29)).all (checkRow fullTree) = true := by decide +kernel
  have c29_rr : (bR (bR sub29)).all (checkRow fullTree) = true := by decide +kernel
  have chk29 : sub29.all (checkRow fullTree) = true := BTree.all_of_split4 c29_top c29_ll c29_lr c29_rl c29_rr
  have c30_top : (bV (checkRow fullTree) sub30 && bV (checkRow fullTree) (bL sub30) && bV (checkRow fullTree) (bR sub30)) = true := by decide +kernel
  have c30_ll : (bL (bL sub30)).all (checkRow fullTree) = true := by decide +kernel
  have c30_lr : (bR (bL sub30)).all (checkRow fullTree) = true := by decide +kernel
  have c30_rl : (bL (bR sub30)).all (checkRow fullTree) = true := by decide +kernel
  have c30_rr : (bR (bR sub30)).all (checkRow fullTree) = true := by decide +kernel
  have chk30 : sub30.all (checkRow fullTree) = true := BTree.all_of_split4 c30_top c30_ll c30_lr c30_rl c30_rr
  have ht0 : (match fullTree.get? 0 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht1 : (match fullTree.get? 1 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht2 : (match fullTree.get? 2 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht3 : (match fullTree.get? 3 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht4 : (match fullTree.get? 4 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht5 : (match fullTree.get? 5 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht6 : (match fullTree.get? 6 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht7 : (match fullTree.get? 7 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht8 : (match fullTree.get? 8 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht9 : (match fullTree.get? 9 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht10 : (match fullTree.get? 10 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht11 : (match fullTree.get? 11 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht12 : (match fullTree.get? 12 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht13 : (match fullTree.get? 13 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  have ht14 : (match fullTree.get? 14 with | some r => checkRow fullTree r | none => false) = true := by decide +kernel
  exact BTree.all_node ht0
    (BTree.all_node ht1
      (BTree.all_node ht3 (BTree.all_node ht7 chk15 chk23) (BTree.all_node ht11 chk19 chk27))
      (BTree.all_node ht5 (BTree.all_node ht9 chk17 chk25) (BTree.all_node ht13 chk21 chk29)))
    (BTree.all_node ht2
      (BTree.all_node ht4 (BTree.all_node ht8 chk16 chk24) (BTree.all_node ht12 chk20 chk28))
      (BTree.all_node ht6 (BTree.all_node ht10 chk18 chk26) (BTree.all_node ht14 chk22 chk30)))
)
private theorem allChecked : fullTree.all (checkRow fullTree) = true := allCheckedWrap.down

private theorem getRoot0 : ∃ r, fullTree.get? 0 = some r ∧ r.sp = 0 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩
private theorem getRoot1 : ∃ r, fullTree.get? 1 = some r ∧ r.sp = 1 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩
private theorem getRoot2 : ∃ r, fullTree.get? 2 = some r ∧ r.sp = 2 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩
private theorem getRoot3 : ∃ r, fullTree.get? 3 = some r ∧ r.sp = 3 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩
private theorem getRoot4 : ∃ r, fullTree.get? 4 = some r ∧ r.sp = 4 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩
private theorem getRoot5 : ∃ r, fullTree.get? 5 = some r ∧ r.sp = 5 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩
private theorem getRoot6 : ∃ r, fullTree.get? 6 = some r ∧ r.sp = 6 ∧ r.cliques = [] := ⟨_, rfl, rfl, rfl⟩


def bigBlocks : Nat → List Nat
  | 0 => [15, 49]
  | 1 => [7, 25, 42]
  | 2 => [15]
  | 3 => [7, 25]
  | 4 => [7, 56]
  | 5 => [7]
  | _ => []

private theorem spaceBlocks_characterization : ∀ sp < 7,
    (∀ m ∈ spaceBlocks sp, 2 ≤ pop6 m ∧ m < 64) ∧
    (∀ m ∈ spaceBlocks sp, 3 ≤ pop6 m ↔ m ∈ bigBlocks sp) ∧
    (∀ m ∈ bigBlocks sp, m ∈ spaceBlocks sp) ∧
    (∀ i j : Fin 6, i < j →
      ((2 ^ i.val ||| 2 ^ j.val) ∈ spaceBlocks sp ↔
        ∀ bm ∈ bigBlocks sp, ¬ (bm.testBit i.val = true ∧ bm.testBit j.val = true))) := by
  have h1 : (List.range 7).all (fun sp =>
      (spaceBlocks sp).all (fun m => decide (2 ≤ pop6 m) && decide (m < 64)) &&
      (spaceBlocks sp).all (fun m => decide (3 ≤ pop6 m) == (bigBlocks sp).contains m) &&
      (bigBlocks sp).all (fun m => (spaceBlocks sp).contains m) &&
      (List.finRange 6).all (fun i => (List.finRange 6).all (fun j =>
        !decide (i < j) ||
        ((spaceBlocks sp).contains (2 ^ i.val ||| 2 ^ j.val) ==
          (bigBlocks sp).all (fun bm => !(bm.testBit i.val && bm.testBit j.val)))))) = true := by decide
  intro sp hsp
  have hs := List.all_eq_true.mp h1 sp (List.mem_range.mpr hsp)
  simp only [Bool.and_eq_true] at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    have h := List.all_eq_true.mp hs.1.1.1 m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  · intro m hm
    have h := List.all_eq_true.mp hs.1.1.2 m hm
    rw [beq_iff_eq] at h
    rw [← decide_eq_true_eq (p := 3 ≤ pop6 m), h, List.contains_iff_mem]
  · intro m hm
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hs.1.2 m hm)
  · intro i j hij
    have h := List.all_eq_true.mp (List.all_eq_true.mp hs.2 i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have h2 := beq_iff_eq.mp (h.resolve_left (not_not.mpr hij))
    rw [← List.contains_iff_mem, h2, List.all_eq_true]
    constructor
    · intro hall bm hbm ⟨hi, hj⟩
      have := hall bm hbm; simp [hi, hj] at this
    · intro hall bm hbm
      by_cases hboth : bm.testBit i.val = true ∧ bm.testBit j.val = true
      · exact (hall bm hbm hboth).elim
      · cases hi : bm.testBit i.val <;> cases hj : bm.testBit j.val <;> simp_all

private def mColBase : Nat → Nat → Option (Fin 8)
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 => some 1
  | 0, 0 | 1, 3 | 2, 5 | 3, 2 => some 2
  | 0, 4 | 1, 5 | 2, 0 | 3, 1 => some 3
  | 4, 3 => some 4
  | 4, 1 => some 5
  | _, _ => none

private theorem mColBase_inj : ∀ a₁ a₂ : Fin 5, ∀ b₁ b₂ : Fin 6, ∀ r : Fin 8,
    mColBase a₁.val b₁.val = some r → mColBase a₂.val b₂.val = some r →
    (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → a₁ ≠ a₂ ∧ b₁ ≠ b₂ := by decide

private theorem fin6_4tri_hit : ∀ i j k : Fin 6, i ≠ j → k ≠ i → k ≠ j →
    (∀ t ∈ [([0,1,2] : List (Fin 6)), [0,3,4], [1,3,5], [2,4,5]], ¬ (i ∈ t ∧ j ∈ t)) →
    ∃ t ∈ [([0,1,2] : List (Fin 6)), [0,3,4], [1,3,5], [2,4,5]],
      (i ∈ t ∧ k ∈ t) ∨ (j ∈ t ∧ k ∈ t) := by decide

section Classify

open scoped Classical

private theorem color_of_matched_space {n sp : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb56 : b.card = 5 ∨ b.card = 6)
    (hsp : sp < 7)
    (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (lineOf : Fin (spaceBlocks sp).length → Finset (Fin n))
    (hm : MatchesSpace L b sp eU lineOf) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let bMulti : Finset (Fin n) := b.filter (fun x => 2 ≤ ((LU L b).filter (fun a => x ∈ a)).card)
  let L3 : Finset (Fin n) := bMulti.filter (fun x => 3 ≤ ((LU L b).filter (fun a => x ∈ a)).card)
  let L2 : Finset (Fin n) := bMulti.filter (fun x => ((LU L b).filter (fun a => x ∈ a)).card = 2)
  let rem : List (Fin n) := L3.toList ++ L2.toList
  have hroot : ∃ r, fullTree.get? sp = some r ∧ r.sp = sp ∧ r.cliques = [] := by
    interval_cases sp
    · exact getRoot0
    · exact getRoot1
    · exact getRoot2
    · exact getRoot3
    · exact getRoot4
    · exact getRoot5
    · exact getRoot6
  obtain ⟨r0, hget0, hr0sp, hr0c⟩ := hroot
  refine reaches_and_colors fullTree allChecked L b hb hsize hlin hcov hu6 hb56 hsp
    bMulti (Finset.filter_subset _ _) (fun x hxb => by simp [bMulti, hxb]) rem
    [] sp r0 eU lineOf hm hget0 hr0sp ?_ ?_ (fun _ h => nomatch h) ?_ (by simp [hr0c]) (by simp [hr0c])
  · simp only [List.nil_append, rem, List.nodup_append]
    refine ⟨L3.nodup_toList, L2.nodup_toList, fun x hx3 y hy2 hxy => ?_⟩
    subst hxy
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx3)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hy2)).2
    omega
  · intro x
    simp only [List.nil_append, rem, List.mem_append, Finset.mem_toList, L3, L2, Finset.mem_filter]
    constructor
    · rintro (⟨hxM, _⟩ | ⟨hxM, _⟩) <;> exact hxM
    · intro hxM
      have hge2 := (Finset.mem_filter.mp hxM).2
      by_cases h3 : 3 ≤ ((LU L b).filter (fun a => x ∈ a)).card
      · exact Or.inl ⟨hxM, h3⟩
      · exact Or.inr ⟨hxM, by omega⟩
  · simp only [rem, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp L3.nodup_toList)
      intro x y hx hy _
      have hx3 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      -- Every x ∈ b has deg ≤ 3, so both have deg = 3!
      have hyb : y ∈ b := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).1).1
      have hle3 : ((LU L b).filter (fun a => y ∈ a)).card ≤ 3 := by
        let Sy := (LU L b).filter (fun a => y ∈ a)
        have hdisj : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ (Finset.univ \ b)) := by
          intro a₁ h₁ a₂ h₂ hne
          refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
          obtain ⟨ha1LU, hya1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
          obtain ⟨ha2LU, hya2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
          have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).2).2 (h ▸ hyb)
          have hsub : ({y, z} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hya1, hya2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (Finset.mem_inter.mp hz2).1⟩
          have h2 := (Finset.card_pair hyz).symm ▸ Finset.card_le_card hsub
          have := hlin a₁ (Finset.mem_erase.mp (Finset.mem_filter.mp ha1LU).1).2
            a₂ (Finset.mem_erase.mp (Finset.mem_filter.mp ha2LU).1).2 hne; omega
        have hcard_le : (Sy.biUnion (fun a => a ∩ (Finset.univ \ b))).card ≤ 6 :=
          (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)).trans (le_of_eq hu6)
        rw [Finset.card_biUnion hdisj] at hcard_le
        have h2s : 2 * Sy.card ≤ ∑ a ∈ Sy, (a ∩ (Finset.univ \ b)).card := by
          rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        change Sy.card ≤ 3
        omega
      omega
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp L2.nodup_toList)
      intro x y hx hy _
      rw [(Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2, (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2]
    · intro x hx y hy
      have hx3 := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
      omega

private def trace {n : Nat} {b : Finset (Fin n)} (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (a : Finset (Fin n)) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => (eU i).1 ∈ a)

private theorem trace_card {n : Nat} {b : Finset (Fin n)} (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (a : Finset (Fin n)) : (trace eU a).card = (a ∩ (Finset.univ \ b)).card := by
  refine Finset.card_bij (fun i _ => (eU i).1) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (eU i).2⟩
  · intro i₁ _ i₂ _ h; exact eU.injective (Subtype.ext h)
  · intro z hz
    obtain ⟨hza, hzU⟩ := Finset.mem_inter.mp hz
    refine ⟨eU.symm ⟨z, hzU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa using hza
    · simp

private theorem encode6_decode6 {mask : Nat} (hm : mask < 64) : encode6 (decode6 mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hfold : ∀ (S : Finset (Fin 6)),
      (S.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 6 => 2 ^ i.val)).testBit k = true ↔ ∃ i ∈ S, i.val = k := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
      simp only [Finset.mem_insert]
      constructor
      · rintro (h | ⟨i, his, hi⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨i, Or.inr his, hi⟩
      · rintro ⟨i, rfl | his, hi⟩
        · exact Or.inl hi
        · exact Or.inr ⟨i, his, hi⟩
  rw [Bool.eq_iff_iff, encode6, hfold]
  simp only [decode6, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hk
    by_cases hk6 : k < 6
    · exact ⟨⟨k, hk6⟩, hk, rfl⟩
    · have hf := Nat.testBit_lt_two_pow (i := k) (lt_of_lt_of_le (b := 2 ^ 6) hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [hf] at hk; cases hk

private theorem decode6_encode6 (s : Finset (Fin 6)) : decode6 (encode6 s) = s := by
  ext j
  simp only [decode6, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfold : ∀ (S : Finset (Fin 6)),
      (S.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 6 => 2 ^ i.val)).testBit j.val = true ↔ j ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
      simp only [Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro (h | h); exact Or.inl h.symm; exact Or.inr h
      · rintro (h | h); exact Or.inl h.symm; exact Or.inr h
  exact hfold s

private theorem matches_of_bigBlocks {n sp : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsp : sp < 7)
    (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (hbig_mem : ∀ bm ∈ bigBlocks sp, ∃ a ∈ LU L b, trace eU a = decode6 bm)
    (hbig_cov : ∀ a ∈ LU L b, 3 ≤ (trace eU a).card → encode6 (trace eU a) ∈ bigBlocks sp) :
    ∃ lineOf : Fin (spaceBlocks sp).length → Finset (Fin n), MatchesSpace L b sp eU lineOf := by
  let B := spaceBlocks sp
  let m := B.length
  obtain ⟨hnod, hlt64, _⟩ := spaceBlocks_props sp hsp
  obtain ⟨hchar1, hchar2, hchar3, hchar4⟩ := spaceBlocks_characterization sp hsp
  have htrace_inj : ∀ a₁ ∈ LU L b, ∀ a₂ ∈ LU L b, trace eU a₁ = trace eU a₂ → a₁ = a₂ := by
    intro a₁ h₁ a₂ h₂ heq
    by_contra hne
    have h2 : 2 ≤ (trace eU a₁).card := by rw [trace_card]; exact (Finset.mem_filter.mp h₁).2
    have hsub : (trace eU a₁).image (fun i => (eU i).1) ⊆ a₁ ∩ a₂ := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hi2 : i ∈ trace eU a₂ := heq ▸ hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hi2).2⟩
    have hcard : (trace eU a₁).card ≤ (a₁ ∩ a₂).card := by
      have hinj : Function.Injective (fun i : Fin 6 => (eU i).1) := fun i j h => eU.injective (Subtype.ext h)
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card hsub
    have := hlin a₁ (Finset.mem_erase.mp (Finset.mem_filter.mp h₁).1).2
      a₂ (Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).2 hne
    omega
  have hcov_U : ∀ i j : Fin 6, i ≠ j → ∃ a ∈ LU L b, i ∈ trace eU a ∧ j ∈ trace eU a := by
    intro i j hij
    have hne : (eU i).1 ≠ (eU j).1 := fun h => hij (eU.injective (Subtype.ext h))
    obtain ⟨e, heL, hi, hj⟩ := hcov (eU i).1 (eU j).1 hne
    have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp (eU i).2).2 (h ▸ hi)
    have h2 : 2 ≤ (e ∩ (Finset.univ \ b)).card := by
      have hsub : ({(eU i).1, (eU j).1} : Finset (Fin n)) ⊆ e ∩ (Finset.univ \ b) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hi, (eU i).2⟩
        · exact Finset.mem_inter.mpr ⟨hj, (eU j).2⟩
      exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, h2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hex_mask : ∀ i : Fin m, ∃ a ∈ LU L b, trace eU a = decode6 (B.getD i.val 0) := by
    intro i
    have hmemB : B.getD i.val 0 ∈ B := by rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt
    obtain ⟨hge2, h64⟩ := hchar1 _ hmemB
    by_cases h3 : 3 ≤ pop6 (B.getD i.val 0)
    · have hbm : B.getD i.val 0 ∈ bigBlocks sp := (hchar2 _ hmemB).mp h3
      exact hbig_mem _ hbm
    · have h2 : (decode6 (B.getD i.val 0)).card = 2 := by rw [← pop6_eq]; omega
      obtain ⟨u, v, huv, hdecEq⟩ := Finset.card_eq_two.mp h2
      have hord : ∃ p q : Fin 6, p < q ∧ decode6 (B.getD i.val 0) = {p, q} := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact ⟨u, v, hlt, hdecEq⟩
        · exact ⟨v, u, hgt, by rw [hdecEq, Finset.pair_comm]⟩
      obtain ⟨p, q, hpq, hdecPQ⟩ := hord
      have hmask_eq : B.getD i.val 0 = 2 ^ p.val ||| 2 ^ q.val := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
          decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · intro hk
          by_cases hk6 : k < 6
          · have hmem : (⟨k, hk6⟩ : Fin 6) ∈ decode6 (B.getD i.val 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
            rw [hdecPQ, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1
            · exact Or.inl (congrArg Fin.val h1.symm)
            · exact Or.inr (congrArg Fin.val h1.symm)
          · have hf := Nat.testBit_lt_two_pow (i := k) (lt_of_lt_of_le (b := 2 ^ 6) h64 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
            rw [hf] at hk; cases hk
        · rintro (rfl | rfl)
          · have hpM : p ∈ decode6 (B.getD i.val 0) := hdecPQ.symm ▸ Finset.mem_insert_self p {q}
            exact (Finset.mem_filter.mp hpM).2
          · have hqM : q ∈ decode6 (B.getD i.val 0) := hdecPQ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
            exact (Finset.mem_filter.mp hqM).2
      have hnoBig := (hchar4 p q hpq).mp (hmask_eq ▸ hmemB)
      obtain ⟨a, haLU, hpA, hqA⟩ := hcov_U p q hpq.ne
      have hcard2 : (trace eU a).card = 2 := by
        have hge2a : 2 ≤ (trace eU a).card := by rw [trace_card]; exact (Finset.mem_filter.mp haLU).2
        by_contra hne2
        have hge3a : 3 ≤ (trace eU a).card := by omega
        have hbm : encode6 (trace eU a) ∈ bigBlocks sp := hbig_cov a haLU hge3a
        have hpD : p ∈ decode6 (encode6 (trace eU a)) := (decode6_encode6 (trace eU a)).symm ▸ hpA
        have hqD : q ∈ decode6 (encode6 (trace eU a)) := (decode6_encode6 (trace eU a)).symm ▸ hqA
        exact hnoBig _ hbm ⟨(Finset.mem_filter.mp hpD).2, (Finset.mem_filter.mp hqD).2⟩
      have hsub : ({p, q} : Finset (Fin 6)) ⊆ trace eU a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have htrEq : trace eU a = {p, q} := (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq.ne, hcard2])).symm
      exact ⟨a, haLU, htrEq.trans hdecPQ.symm⟩
  let lineOf : Fin m → Finset (Fin n) := fun i => (hex_mask i).choose
  have hlineOf_LU : ∀ i, lineOf i ∈ LU L b := fun i => (hex_mask i).choose_spec.1
  have hlineOf_tr : ∀ i, trace eU (lineOf i) = decode6 (B.getD i.val 0) := fun i => (hex_mask i).choose_spec.2
  refine ⟨lineOf, hlineOf_LU, ?_, ?_, ?_⟩
  · intro a haLU
    have hge2 : 2 ≤ (trace eU a).card := by rw [trace_card]; exact (Finset.mem_filter.mp haLU).2
    have hmemB : encode6 (trace eU a) ∈ B := by
      by_cases h3 : 3 ≤ (trace eU a).card
      · exact hchar3 _ (hbig_cov a haLU h3)
      · have h2 : (trace eU a).card = 2 := by omega
        obtain ⟨u, v, huv, hEq⟩ := Finset.card_eq_two.mp h2
        have hord : ∃ p q : Fin 6, p < q ∧ trace eU a = {p, q} := by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · exact ⟨u, v, hlt, hEq⟩
          · exact ⟨v, u, hgt, by rw [hEq, Finset.pair_comm]⟩
        obtain ⟨p, q, hpq, htrPQ⟩ := hord
        have henc : encode6 (trace eU a) = 2 ^ p.val ||| 2 ^ q.val := by
          rw [htrPQ]; apply Nat.eq_of_testBit_eq; intro k
          have hdec := decode6_encode6 ({p, q} : Finset (Fin 6))
          have h64 : encode6 ({p, q} : Finset (Fin 6)) < 64 := by
            unfold encode6; rw [Finset.fold_insert (by simp [hpq.ne]), Finset.fold_singleton, Nat.or_zero]
            have h1 : 2 ^ p.val < 2 ^ 6 := Nat.pow_lt_pow_right (by decide : 1 < 2) p.isLt
            have h2 : 2 ^ q.val < 2 ^ 6 := Nat.pow_lt_pow_right (by decide : 1 < 2) q.isLt
            exact Nat.or_lt_two_pow h1 h2
          rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
            decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · intro hk
            by_cases hk6 : k < 6
            · have hm : (⟨k, hk6⟩ : Fin 6) ∈ decode6 (encode6 ({p, q} : Finset (Fin 6))) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
              rw [hdec, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1
              · exact Or.inl (congrArg Fin.val h1.symm)
              · exact Or.inr (congrArg Fin.val h1.symm)
            · have hf := Nat.testBit_lt_two_pow (i := k) (lt_of_lt_of_le (b := 2 ^ 6) h64 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
              rw [hf] at hk; cases hk
          · rintro (rfl | rfl)
            · have hpD : p ∈ decode6 (encode6 ({p, q} : Finset (Fin 6))) := hdec.symm ▸ Finset.mem_insert_self p {q}
              exact (Finset.mem_filter.mp hpD).2
            · have hqD : q ∈ decode6 (encode6 ({p, q} : Finset (Fin 6))) := hdec.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
              exact (Finset.mem_filter.mp hqD).2
        rw [henc, hchar4 p q hpq]
        intro bm hbm ⟨hp, hq⟩
        obtain ⟨a', ha'LU, ha'Eq⟩ := hbig_mem bm hbm
        have ha'3 : 3 ≤ (trace eU a').card := by rw [ha'Eq, ← pop6_eq]; exact (hchar2 bm (hchar3 bm hbm)).mpr hbm
        have hne_aa' : a ≠ a' := fun h => by subst h; omega
        have hpM' : p ∈ trace eU a' := ha'Eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        have hqM' : q ∈ trace eU a' := ha'Eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        have hpA' : p ∈ trace eU a := htrPQ.symm ▸ Finset.mem_insert_self p {q}
        have hqA' : q ∈ trace eU a := htrPQ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
        have hp' : (eU p).1 ∈ a' := (Finset.mem_filter.mp hpM').2
        have hq' : (eU q).1 ∈ a' := (Finset.mem_filter.mp hqM').2
        have hpA : (eU p).1 ∈ a := (Finset.mem_filter.mp hpA').2
        have hqA : (eU q).1 ∈ a := (Finset.mem_filter.mp hqA').2
        have hne_pq : (eU p).1 ≠ (eU q).1 := fun h => hpq.ne (eU.injective (Subtype.ext h))
        have hsub : ({(eU p).1, (eU q).1} : Finset (Fin n)) ⊆ a ∩ a' := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hpA, hp'⟩
          · exact Finset.mem_inter.mpr ⟨hqA, hq'⟩
        have h2le := (Finset.card_pair hne_pq).symm ▸ Finset.card_le_card hsub
        have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
          a' (Finset.mem_erase.mp (Finset.mem_filter.mp ha'LU).1).2 hne_aa'; omega
    let idx := B.idxOf (encode6 (trace eU a))
    have hidxLt : idx < m := List.idxOf_lt_length_iff.mpr hmemB
    refine ⟨⟨idx, hidxLt⟩, htrace_inj _ (hlineOf_LU _) a haLU ?_⟩
    rw [hlineOf_tr, List.getD_eq_getElem _ _ hidxLt, List.getElem_idxOf hidxLt, decode6_encode6]
  · intro i j heq
    have hdec : decode6 (B.getD i.val 0) = decode6 (B.getD j.val 0) := by
      rw [← hlineOf_tr i, ← hlineOf_tr j, heq]
    have hi64 : B.getD i.val 0 < 64 := decide_eq_true_eq.mp (List.all_eq_true.mp hlt64 _
      (by rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt))
    have hj64 : B.getD j.val 0 < 64 := decide_eq_true_eq.mp (List.all_eq_true.mp hlt64 _
      (by rw [List.getD_eq_getElem _ _ j.isLt]; exact List.getElem_mem j.isLt))
    have hval := decode6_inj hi64 hj64 hdec
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hval)
  · intro i j
    have hmem : j ∈ trace eU (lineOf i) ↔ j ∈ decode6 (B.getD i.val 0) := by rw [hlineOf_tr i]
    simpa only [trace, decode6, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

end Classify

section AnalyticCases

open scoped Classical

private theorem color_u6_M6 {n : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb5 : 5 ≤ b.card)
    (hex6 : ∃ a ∈ LU L b, (a ∩ (Finset.univ \ b)).card = 6) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨a₀, ha₀, ha₀6⟩ := hex6
  have hsum := E19SmallOutside.lu_offDiag_sum L b hb hlin hcov
  rw [hu6] at hsum
  have hsplit := Finset.add_sum_erase (LU L b) (fun a => (a ∩ (Finset.univ \ b)).card * ((a ∩ (Finset.univ \ b)).card - 1)) ha₀
  rw [ha₀6] at hsplit
  have hrest0 : ∑ a ∈ (LU L b).erase a₀, (a ∩ (Finset.univ \ b)).card * ((a ∩ (Finset.univ \ b)).card - 1) = 0 := by
    change ∑ a ∈ LU L b, (a ∩ (Finset.univ \ b)).card * ((a ∩ (Finset.univ \ b)).card - 1) = 6 * (6 - 1) at hsum
    omega
  have her_empty : (LU L b).erase a₀ = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hx2 : 2 ≤ (x ∩ (Finset.univ \ b)).card := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have hpos : 2 ≤ (x ∩ (Finset.univ \ b)).card * ((x ∩ (Finset.univ \ b)).card - 1) :=
      Nat.mul_le_mul hx2 (by omega : 1 ≤ (x ∩ (Finset.univ \ b)).card - 1)
    have hle := Finset.single_le_sum (f := fun y => (y ∩ (Finset.univ \ b)).card * ((y ∩ (Finset.univ \ b)).card - 1))
      (fun _ _ => Nat.zero_le _) hx
    omega
  have hLU_eq : LU L b = {a₀} := by
    ext x; constructor
    · intro hx; by_contra hne
      have : x ∈ (LU L b).erase a₀ := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hx⟩
      rw [her_empty] at this; exact Finset.notMem_empty _ this
    · intro hx; rw [Finset.mem_singleton.mp hx]; exact ha₀
  refine E19NearBlock.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
    (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
    (k := 1) ⟨fun _ => 0, fun A B hne _ _ => ?_⟩ (by omega)
  have hA : A.1 = a₀ := Finset.mem_singleton.mp (hLU_eq ▸ (Finset.mem_sdiff.mp A.2).1)
  have hB : B.1 = a₀ := Finset.mem_singleton.mp (hLU_eq ▸ (Finset.mem_sdiff.mp B.2).1)
  exact hne (Subtype.ext (hA.trans hB.symm))

private theorem color_u6_M5 {n : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hmax : ∀ a ∈ L, a.card ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb56 : b.card = 5 ∨ b.card = 6)
    (hex5 : ∃ a ∈ LU L b, (a ∩ (Finset.univ \ b)).card = 5) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  obtain ⟨a₀, ha₀, ha₀5⟩ := hex5
  have hsum := E19SmallOutside.lu_offDiag_sum L b hb hlin hcov
  change ∑ a ∈ LU L b, (a ∩ U).card * ((a ∩ U).card - 1) = U.card * (U.card - 1) at hsum
  rw [hu6] at hsum
  have hsplit := Finset.add_sum_erase (LU L b) (fun a => (a ∩ U).card * ((a ∩ U).card - 1)) ha₀
  rw [ha₀5] at hsplit
  have hrest10 : ∑ a ∈ (LU L b).erase a₀, (a ∩ U).card * ((a ∩ U).card - 1) = 10 := by omega
  -- Every a ∈ (LU L b).erase a₀ meets a₀ ∩ U in ≤ 1 point and U \ (a₀ ∩ U) (size 1) in ≤ 1 point, so |a ∩ U| = 2!
  have hrest_card2 : ∀ a ∈ (LU L b).erase a₀, (a ∩ U).card = 2 := by
    intro a ha
    have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have haLU : a ∈ LU L b := (Finset.mem_erase.mp ha).2
    have hge2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have ha₀L : a₀ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₀).1).2
    have hle1_inter : ((a ∩ U) ∩ (a₀ ∩ U)).card ≤ 1 :=
      (Finset.card_le_card (fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)).trans (hlin a haL a₀ ha₀L hne)
    have hle1_diff : ((a ∩ U) \ (a₀ ∩ U)).card ≤ 1 := by
      have hsub : (a ∩ U) \ (a₀ ∩ U) ⊆ U \ (a₀ ∩ U) := fun z hz =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2, (Finset.mem_sdiff.mp hz).2⟩
      have hUdiff : (U \ (a₀ ∩ U)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hu6, ha₀5]
      exact (Finset.card_le_card hsub).trans (le_of_eq hUdiff)
    have hpart := Finset.card_sdiff_add_card_inter (a ∩ U) (a₀ ∩ U)
    omega
  have her_card5 : ((LU L b).erase a₀).card = 5 := by
    have hsum2 : ∑ a ∈ (LU L b).erase a₀, (a ∩ U).card * ((a ∩ U).card - 1) = 2 * ((LU L b).erase a₀).card := by
      rw [Finset.sum_congr rfl (g := fun _ => 2) (fun a ha => by rw [hrest_card2 a ha]),
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hLU_card6 : (LU L b).card = 6 := by
    have := Finset.card_erase_of_mem ha₀; omega
  rcases hb56 with hb5 | hb6
  · -- n = 11, b.card = 5: a₀.card ≤ 5 and |a₀ ∩ U| = 5 => Disjoint a₀ b! Use I₀ = {a₀}, k = 5!
    have ha₀_disj_b : Disjoint a₀ b := by
      have ha₀L : a₀ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp ha₀).1).2
      have hle5 : a₀.card ≤ 5 := (hmax a₀ ha₀L).trans (le_of_eq hb5)
      have heqU : a₀ ∩ U = a₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by change a₀.card ≤ (a₀ ∩ (Finset.univ \ b)).card; omega)
      refine Finset.disjoint_left.mpr fun z hza hzb => ?_
      have hzU : z ∈ U := (Finset.mem_inter.mp (heqU.symm ▸ hza)).2
      exact (Finset.mem_sdiff.mp hzU).2 hzb
    have hsd_eq : LU L b \ {a₀} = (LU L b).erase a₀ := by ext x; simp [and_comm]
    let e : ↑(LU L b \ {a₀}) ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsd_eq, her_card5])
    refine E19SmallOutside.color_of_small_outside_eq L b hb hsize hlin hcov {a₀}
      (Finset.singleton_subset_iff.mpr ha₀) (fun a ha => (Finset.mem_singleton.mp ha) ▸ ha₀_disj_b)
      (fun a₁ h₁ a₂ h₂ hne => absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hne)
      e (fun A B hne _ heq => hne (e.injective heq)) hb5.symm (by omega) ?_
    have hall : Finset.univ.filter (fun c : Fin 5 =>
        ((((LU L b \ {a₀}).attach.filter (fun A => e A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card) =
        Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hUeq : ((((LU L b \ {a₀}).attach.filter (fun A => e A = c)).image Subtype.val).biUnion (fun a => a ∩ U)) =
          (e.symm c).1 ∩ U := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨B, hB, rfl⟩, hz⟩
          have hBA : B = e.symm c := e.injective (by simp [hB])
          exact hBA ▸ hz
        · intro hz; exact ⟨(e.symm c).1, ⟨e.symm c, by simp, rfl⟩, hz⟩
      rw [hUeq, hrest_card2 _ (hsd_eq ▸ (e.symm c).2), hu6]; decide
    change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin 5 =>
      ((((LU L b \ {a₀}).attach.filter (fun A => e A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card
    rw [hall, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hb5)
  · -- n = 12, b.card = 6: I₀ = ∅, injective 6-coloring, all 6 classes have |Ucov| ≤ 5 < 6!
    let e : ↑(LU L b \ ∅) ≃ Fin 6 := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hLU_card6])
    refine E19SmallOutside.color_of_small_outside_eq L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
      e (fun A B hne _ heq => hne (e.injective heq)) hb6.symm (by omega) ?_
    have hall : Finset.univ.filter (fun c : Fin 6 =>
        ((((LU L b \ ∅).attach.filter (fun A => e A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card) =
        Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hUeq : ((((LU L b \ ∅).attach.filter (fun A => e A = c)).image Subtype.val).biUnion (fun a => a ∩ U)) =
          (e.symm c).1 ∩ U := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨B, hB, rfl⟩, hz⟩
          have hBA : B = e.symm c := e.injective (by simp [hB])
          exact hBA ▸ hz
        · intro hz; exact ⟨(e.symm c).1, ⟨e.symm c, by simp, rfl⟩, hz⟩
      rw [hUeq, hu6]
      have hA : (e.symm c).1 ∈ LU L b := (Finset.mem_sdiff.mp (e.symm c).2).1
      by_cases heq0 : (e.symm c).1 = a₀
      · rw [heq0, ha₀5]; decide
      · rw [hrest_card2 _ (Finset.mem_erase.mpr ⟨heq0, hA⟩)]; decide
    change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin 6 =>
      ((((LU L b \ ∅).attach.filter (fun A => e A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card
    rw [hall, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hb6)

end AnalyticCases

section FourTriK4

open scoped Classical

set_option maxHeartbeats 800000 in
private theorem color_u6_4triK4 {n : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb56 : b.card = 5 ∨ b.card = 6)
    (eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b })
    (T0 T1 T2 T3 : Finset (Fin n))
    (hT0 : T0 ∈ LU L b ∧ trace eU T0 = {0, 1, 2})
    (hT1 : T1 ∈ LU L b ∧ trace eU T1 = {0, 3, 4})
    (hT2 : T2 ∈ LU L b ∧ trace eU T2 = {1, 3, 5})
    (hT3 : T3 ∈ LU L b ∧ trace eU T3 = {2, 4, 5}) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  have hbu : b.card + 6 = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin, hu6] at this
    omega
  have hcov_pair : ∀ (i j : Fin 6), i ≠ j →
      (∀ t ∈ ({({0,1,2} : Finset (Fin 6)), {0,3,4}, {1,3,5}, {2,4,5}} : Finset (Finset (Fin 6))), ¬ (i ∈ t ∧ j ∈ t)) →
      ∃ P ∈ LU L b, trace eU P = {i, j} := by
    intro i j hij hnotT
    have hne : (eU i).1 ≠ (eU j).1 := fun h => hij (eU.injective (Subtype.ext h))
    obtain ⟨e, heL, hi, hj⟩ := hcov (eU i).1 (eU j).1 hne
    have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp (eU i).2).2 (h ▸ hi)
    have hsub : ({i, j} : Finset (Fin 6)) ⊆ trace eU e := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hge2 : 2 ≤ (e ∩ U).card := by
      rw [← trace_card eU]; exact (Finset.card_pair hij).symm ▸ Finset.card_le_card hsub
    have heLU : e ∈ LU L b := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heb, heL⟩, hge2⟩
    have hcard2 : (trace eU e).card = 2 := by
      have hge2_tr : 2 ≤ (trace eU e).card := by rw [trace_card eU]; exact hge2
      by_contra hne2
      have hge3 : 3 ≤ (trace eU e).card := by omega
      -- Every element of Fin 6 lies in 2 of the 4 triples; any 3rd element k ∈ trace eU e shares a triple with i or j!
      obtain ⟨k, hkTr, hki, hkj⟩ : ∃ k ∈ trace eU e, k ≠ i ∧ k ≠ j := by
        have hpos : 0 < (trace eU e \ {i, j}).card := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hij]; omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk2
        exact ⟨k, hk1, hk2.1, hk2.2⟩
      have hne_pair : ∀ (T : Finset (Fin n)), T ∈ LU L b → ∀ u v : Fin 6, u ≠ v →
          u ∈ trace eU T → v ∈ trace eU T → u ∈ trace eU e → v ∈ trace eU e → T = e := by
        intro T hTLU u v huv huT hvT huE hvE
        by_contra hTe
        have hTL : T ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hTLU).1).2
        have huv' : (eU u).1 ≠ (eU v).1 := fun h => huv (eU.injective (Subtype.ext h))
        have hs : ({(eU u).1, (eU v).1} : Finset (Fin n)) ⊆ T ∩ e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp huT).2, (Finset.mem_filter.mp huE).2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hvT).2, (Finset.mem_filter.mp hvE).2⟩
        have h2 := (Finset.card_pair huv').symm ▸ Finset.card_le_card hs
        have := hlin T hTL e heL hTe; omega
      have hhit : ∃ T ∈ ({T0, T1, T2, T3} : Finset (Finset (Fin n))),
          (i ∈ trace eU T ∧ k ∈ trace eU T) ∨ (j ∈ trace eU T ∧ k ∈ trace eU T) := by
        obtain ⟨t, htMem, htPair⟩ := fin6_4tri_hit i j k hij hki hkj (fun t ht ⟨hi, hj⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact hnotT {0,1,2} (by simp) ⟨by simpa using hi, by simpa using hj⟩
          · exact hnotT {0,3,4} (by simp) ⟨by simpa using hi, by simpa using hj⟩
          · exact hnotT {1,3,5} (by simp) ⟨by simpa using hi, by simpa using hj⟩
          · exact hnotT {2,4,5} (by simp) ⟨by simpa using hi, by simpa using hj⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htMem
        rcases htMem with rfl | rfl | rfl | rfl
        · exact ⟨T0, by simp, by rw [hT0.2]; simpa using htPair⟩
        · exact ⟨T1, by simp, by rw [hT1.2]; simpa using htPair⟩
        · exact ⟨T2, by simp, by rw [hT2.2]; simpa using htPair⟩
        · exact ⟨T3, by simp, by rw [hT3.2]; simpa using htPair⟩
      obtain ⟨T, hTmem, hpair⟩ := hhit
      have hTLU : T ∈ LU L b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hTmem
        rcases hTmem with rfl | rfl | rfl | rfl
        · exact hT0.1
        · exact hT1.1
        · exact hT2.1
        · exact hT3.1
      have hTeq : T = e := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_pair T hTLU i k hki.symm h1 h2 (hsub (by simp)) hkTr
        · exact hne_pair T hTLU j k hkj.symm h1 h2 (hsub (by simp)) hkTr
      subst hTeq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hTmem
      rcases hTmem with rfl | rfl | rfl | rfl
      · exact hnotT {0,1,2} (by simp) ⟨hT0.2 ▸ hsub (by simp), hT0.2 ▸ hsub (by simp)⟩
      · exact hnotT {0,3,4} (by simp) ⟨hT1.2 ▸ hsub (by simp), hT1.2 ▸ hsub (by simp)⟩
      · exact hnotT {1,3,5} (by simp) ⟨hT2.2 ▸ hsub (by simp), hT2.2 ▸ hsub (by simp)⟩
      · exact hnotT {2,4,5} (by simp) ⟨hT3.2 ▸ hsub (by simp), hT3.2 ▸ hsub (by simp)⟩
    exact ⟨e, heLU, (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hcard2])).symm⟩
  obtain ⟨P0, hP0LU, hP0tr⟩ := hcov_pair 0 5 (by decide) (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨P1, hP1LU, hP1tr⟩ := hcov_pair 1 4 (by decide) (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨P2, hP2LU, hP2tr⟩ := hcov_pair 2 3 (by decide) (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide)
  have hne_tr : ∀ a c : Finset (Fin n), trace eU a ≠ trace eU c → a ≠ c := fun _ _ h heq => h (heq ▸ rfl)
  -- Show LU L b = {T0, T1, T2, T3, P0, P1, P2} via lu_offDiag_sum = 30
  let S7 : Finset (Finset (Fin n)) := {T0, T1, T2, T3, P0, P1, P2}
  have hS7_sub : S7 ⊆ LU L b := by
    intro a ha; simp only [S7, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hT0.1
    · exact hT1.1
    · exact hT2.1
    · exact hT3.1
    · exact hP0LU
    · exact hP1LU
    · exact hP2LU
  have hT_U : (T0 ∩ U).card = 3 ∧ (T1 ∩ U).card = 3 ∧ (T2 ∩ U).card = 3 ∧ (T3 ∩ U).card = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← trace_card eU]
    · rw [hT0.2]; decide
    · rw [hT1.2]; decide
    · rw [hT2.2]; decide
    · rw [hT3.2]; decide
  have hP_U : (P0 ∩ U).card = 2 ∧ (P1 ∩ U).card = 2 ∧ (P2 ∩ U).card = 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [← trace_card eU]
    · rw [hP0tr]; decide
    · rw [hP1tr]; decide
    · rw [hP2tr]; decide
  have hS7_sum : ∑ a ∈ S7, (a ∩ U).card * ((a ∩ U).card - 1) = 30 := by
    have hnot : T0 ∉ ({T1, T2, T3, P0, P1, P2} : Finset _) ∧
        T1 ∉ ({T2, T3, P0, P1, P2} : Finset _) ∧
        T2 ∉ ({T3, P0, P1, P2} : Finset _) ∧
        T3 ∉ ({P0, P1, P2} : Finset _) ∧
        P0 ∉ ({P1, P2} : Finset _) ∧ P1 ≠ P2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      · exact ⟨hne_tr _ _ (by rw [hT0.2, hT1.2]; decide), hne_tr _ _ (by rw [hT0.2, hT2.2]; decide),
          hne_tr _ _ (by rw [hT0.2, hT3.2]; decide), hne_tr _ _ (by rw [hT0.2, hP0tr]; decide),
          hne_tr _ _ (by rw [hT0.2, hP1tr]; decide), hne_tr _ _ (by rw [hT0.2, hP2tr]; decide)⟩
      · exact ⟨hne_tr _ _ (by rw [hT1.2, hT2.2]; decide), hne_tr _ _ (by rw [hT1.2, hT3.2]; decide),
          hne_tr _ _ (by rw [hT1.2, hP0tr]; decide), hne_tr _ _ (by rw [hT1.2, hP1tr]; decide),
          hne_tr _ _ (by rw [hT1.2, hP2tr]; decide)⟩
      · exact ⟨hne_tr _ _ (by rw [hT2.2, hT3.2]; decide), hne_tr _ _ (by rw [hT2.2, hP0tr]; decide),
          hne_tr _ _ (by rw [hT2.2, hP1tr]; decide), hne_tr _ _ (by rw [hT2.2, hP2tr]; decide)⟩
      · exact ⟨hne_tr _ _ (by rw [hT3.2, hP0tr]; decide), hne_tr _ _ (by rw [hT3.2, hP1tr]; decide),
          hne_tr _ _ (by rw [hT3.2, hP2tr]; decide)⟩
      · exact ⟨hne_tr _ _ (by rw [hP0tr, hP1tr]; decide), hne_tr _ _ (by rw [hP0tr, hP2tr]; decide)⟩
      · exact hne_tr _ _ (by rw [hP1tr, hP2tr]; decide)
    dsimp only [S7]
    rw [Finset.sum_insert hnot.1, Finset.sum_insert hnot.2.1, Finset.sum_insert hnot.2.2.1,
      Finset.sum_insert hnot.2.2.2.1, Finset.sum_insert hnot.2.2.2.2.1, Finset.sum_pair hnot.2.2.2.2.2]
    rw [hT_U.1, hT_U.2.1, hT_U.2.2.1, hT_U.2.2.2, hP_U.1, hP_U.2.1, hP_U.2.2]; rfl
  have hLU_eq : LU L b = S7 := by
    have hsum := E19SmallOutside.lu_offDiag_sum L b hb hlin hcov
    change ∑ a ∈ LU L b, (a ∩ U).card * ((a ∩ U).card - 1) = U.card * (U.card - 1) at hsum
    rw [hu6, ← Finset.sum_sdiff hS7_sub, hS7_sum] at hsum
    have hsdiff0 : LU L b \ S7 = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have ha2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
      have hpos : 2 ≤ (a ∩ U).card * ((a ∩ U).card - 1) :=
        Nat.mul_le_mul ha2 (by omega : 1 ≤ (a ∩ U).card - 1)
      have hle := Finset.single_le_sum (f := fun y => (y ∩ U).card * ((y ∩ U).card - 1))
        (fun _ _ => Nat.zero_le _) ha
      omega
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff0) hS7_sub
  -- Helper: two of {P0, P1, P2} are disjoint iff they share no b-point
  have hP_disjU : Disjoint (P0 ∩ U) (P1 ∩ U) ∧ Disjoint (P0 ∩ U) (P2 ∩ U) ∧ Disjoint (P1 ∩ U) (P2 ∩ U) := by
    have mk : ∀ A B : Finset (Fin n), Disjoint (trace eU A) (trace eU B) → Disjoint (A ∩ U) (B ∩ U) := by
      intro A B hd
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨hzA, hzU⟩ := Finset.mem_inter.mp h1
      obtain ⟨hzB, _⟩ := Finset.mem_inter.mp h2
      let u := eU.symm ⟨z, hzU⟩
      have hu : (eU u).1 = z := congrArg Subtype.val (eU.apply_symm_apply ⟨z, hzU⟩)
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm ▸ hzA⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm ▸ hzB⟩)
    exact ⟨mk P0 P1 (by rw [hP0tr, hP1tr]; decide),
      mk P0 P2 (by rw [hP0tr, hP2tr]; decide),
      mk P1 P2 (by rw [hP1tr, hP2tr]; decide)⟩
  -- Case 1: P0, P1, P2 are pairwise disjoint in Fin n
  by_cases hcase1 : Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P1 P2
  · by_cases hsub1b : b.card = 5 ∧ (bZero L b).card = 5
    · -- All b is in bZero -> P0, P1, P2 all disjoint from b! Take I₀ = {P0, P1, P2}, k = 4!
      have hb0_all : bZero L b = b := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hdisj_b : ∀ a ∈ LU L b, Disjoint a b := fun a ha => Finset.disjoint_left.mpr fun z hza hzb => by
        have hz0 : z ∈ bZero L b := hb0_all.symm ▸ hzb
        exact (Finset.mem_filter.mp hz0).2 a ha hza
      let I₀ : Finset (Finset (Fin n)) := {P0, P1, P2}
      have hI₀_sub : I₀ ⊆ LU L b := by
        intro a ha; simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      let cU : ↑(LU L b \ I₀) → Fin 4 := fun A =>
        if A.1 = T0 then 0 else if A.1 = T1 then 1 else if A.1 = T2 then 2 else 3
      refine E19NearBlock.color_of_small_outside L b hb hsize hlin hcov I₀ hI₀_sub
        (fun a ha => hdisj_b a (hI₀_sub ha)) (fun a₁ h₁ a₂ h₂ hne => by
          simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
          all_goals first | exact (hne rfl).elim | exact hcase1.1 | exact hcase1.1.symm | exact hcase1.2.1 | exact hcase1.2.1.symm | exact hcase1.2.2 | exact hcase1.2.2.symm)
        ⟨cU, fun A B hne _ heq => by
          have hmemT : ∀ (X : ↑(LU L b \ I₀)), X.1 ∈ ({T0, T1, T2, T3} : Finset _) := by
            intro X
            have hm := Finset.mem_sdiff.mp X.2
            have hm1 : X.1 ∈ S7 := hLU_eq ▸ (hm.1 : X.1 ∈ LU L b)
            have hm2 : X.1 ∉ I₀ := hm.2
            simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hm1
            simp only [I₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hm2
            rcases hm1 with h | h | h | h | h | h | h
            · simp [h]
            · simp [h]
            · simp [h]
            · simp [h]
            · exact (hm2.1 h).elim
            · exact (hm2.2.1 h).elim
            · exact (hm2.2.2 h).elim
          have hA : A.1 ∈ ({T0, T1, T2, T3} : Finset _) := hmemT A
          have hB : B.1 ∈ ({T0, T1, T2, T3} : Finset _) := hmemT B
          have hval : ∀ (X : ↑(LU L b \ I₀)), X.1 ∈ ({T0, T1, T2, T3} : Finset _) →
              (cU X = 0 → X.1 = T0) ∧ (cU X = 1 → X.1 = T1) ∧ (cU X = 2 → X.1 = T2) ∧ (cU X = 3 → X.1 = T3) := by
            intro X hX; dsimp only [cU]
            by_cases h0 : X.1 = T0
            · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            · rw [if_neg h0]
              by_cases h1 : X.1 = T1
              · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
              · rw [if_neg h1]
                by_cases h2 : X.1 = T2
                · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide)⟩
                · rw [if_neg h2]
                  have h3 : X.1 = T3 := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
                    rcases hX with h | h | h | h
                    · exact (h0 h).elim
                    · exact (h1 h).elim
                    · exact (h2 h).elim
                    · exact h
                  exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3⟩
          have hA' := hval A hA; have hB' := hval B hB
          have hneV : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
          match hca : cU A with
          | 0 => exact hneV ((hA'.1 hca).trans (hB'.1 (heq.symm.trans hca)).symm)
          | 1 => exact hneV ((hA'.2.1 hca).trans (hB'.2.1 (heq.symm.trans hca)).symm)
          | 2 => exact hneV ((hA'.2.2.1 hca).trans (hB'.2.2.1 (heq.symm.trans hca)).symm)
          | 3 => exact hneV ((hA'.2.2.2 hca).trans (hB'.2.2.2 (heq.symm.trans hca)).symm)⟩
        (by omega)
    · -- 5-color LU with I₀ = ∅: T0..T3 ↦ 0..3, {P0,P1,P2} ↦ 4!
      let cU : ↑(LU L b \ ∅) → Fin 5 := fun A =>
        if A.1 = T0 then 0 else if A.1 = T1 then 1 else if A.1 = T2 then 2 else if A.1 = T3 then 3 else 4
      have hcU_val : ∀ (X : ↑(LU L b \ ∅)),
          (cU X = 0 → X.1 = T0) ∧ (cU X = 1 → X.1 = T1) ∧ (cU X = 2 → X.1 = T2) ∧ (cU X = 3 → X.1 = T3) ∧
          (cU X = 4 → X.1 = P0 ∨ X.1 = P1 ∨ X.1 = P2) := by
        intro X
        have hX : X.1 ∈ S7 := hLU_eq ▸ (Finset.mem_sdiff.mp X.2).1
        dsimp only [cU]
        by_cases h0 : X.1 = T0
        · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · rw [if_neg h0]
          by_cases h1 : X.1 = T1
          · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · rw [if_neg h1]
            by_cases h2 : X.1 = T2
            · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            · rw [if_neg h2]
              by_cases h3 : X.1 = T3
              · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide)⟩
              · rw [if_neg h3]
                have hP : X.1 = P0 ∨ X.1 = P1 ∨ X.1 = P2 := by
                  simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hX
                  rcases hX with h | h | h | h | h | h | h
                  · exact (h0 h).elim
                  · exact (h1 h).elim
                  · exact (h2 h).elim
                  · exact (h3 h).elim
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr h)
                exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hP⟩
      have hcU_prop : ∀ A B : ↑(LU L b \ ∅), A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
        intro A B hne hmeet heq
        have hA' := hcU_val A; have hB' := hcU_val B
        have hne_val : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
        match hca : cU A with
        | 0 => exact hne_val ((hA'.1 hca).trans (hB'.1 (heq.symm.trans hca)).symm)
        | 1 => exact hne_val ((hA'.2.1 hca).trans (hB'.2.1 (heq.symm.trans hca)).symm)
        | 2 => exact hne_val ((hA'.2.2.1 hca).trans (hB'.2.2.1 (heq.symm.trans hca)).symm)
        | 3 => exact hne_val ((hA'.2.2.2.1 hca).trans (hB'.2.2.2.1 (heq.symm.trans hca)).symm)
        | 4 =>
          have hAP := hA'.2.2.2.2 hca
          have hBP := hB'.2.2.2.2 (heq.symm.trans hca)
          rcases hAP with hAP | hAP | hAP <;> rcases hBP with hBP | hBP | hBP
          all_goals rw [hAP, hBP] at hmeet hne_val
          all_goals first
            | exact hne_val rfl
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hcase1.1
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hcase1.1.symm
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hcase1.2.1
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hcase1.2.1.symm
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hcase1.2.2
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hcase1.2.2.symm
      rcases hb56 with hb5 | hb6
      · have hb0_le4 : (bZero L b).card ≤ 4 := by
          have := Finset.card_le_card (Finset.filter_subset (fun x => ∀ a ∈ LU L b, x ∉ a) b)
          change (bZero L b).card ≤ b.card at this
          omega
        refine E19SmallOutside.color_of_small_outside_eq L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
          (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
          cU hcU_prop hb5.symm (by omega) ?_
        have hsub4 : ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun c : Fin 5 =>
            ((((LU L b \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hle3 : ((((LU L b \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ 3 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (le_of_eq hT_U.1)
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
              rw [(hcU_val A).1 (Finset.mem_filter.mp hA).2]
            · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (le_of_eq hT_U.2.1)
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
              rw [(hcU_val A).2.1 (Finset.mem_filter.mp hA).2]
            · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (le_of_eq hT_U.2.2.1)
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
              rw [(hcU_val A).2.2.1 (Finset.mem_filter.mp hA).2]
            · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (le_of_eq hT_U.2.2.2)
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
              rw [(hcU_val A).2.2.2.1 (Finset.mem_filter.mp hA).2]
          rw [hu6]; omega
        have h4 : (4 : Nat) ≤ (Finset.univ.filter (fun c : Fin 5 =>
            ((((LU L b \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card :=
          (by decide : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4) ▸ Finset.card_le_card hsub4
        change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin 5 =>
            ((((LU L b \ ∅).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card
        omega
      · exact E19NearBlock.color_of_small_outside L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
          (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
          ⟨cU, hcU_prop⟩ (by omega)
  -- Case 2: All three P0, P1, P2 share a common point x ∈ b! Explicit 3-matching + König!
  by_cases hcase2 : ∃ x ∈ b, x ∈ P0 ∧ x ∈ P1 ∧ x ∈ P2
  · obtain ⟨x, hxb, hxP0, hxP1, hxP2⟩ := hcase2
    let b' := b.erase x
    have hb'_card : b'.card = b.card - 1 := Finset.card_erase_of_mem hxb
    let F := n - 8
    have hF_eq : F = b.card - 2 := by omega
    have hb'4 : 4 ≤ b'.card := by omega
    let eB : Fin b'.card ≃ { z : Fin n // z ∈ b' } := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])).symm
    let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
    have hG_no_x : ∀ y : Fin n, (x, y) ∉ G := by
      intro y hy
      obtain ⟨hxyMem, hpairL⟩ := Finset.mem_filter.mp hy
      have hyU : y ∈ U := (Finset.mem_product.mp hxyMem).2
      obtain ⟨u, hu⟩ : ∃ u : Fin 6, (eU u).1 = y :=
        ⟨eU.symm ⟨y, hyU⟩, congrArg Subtype.val (eU.apply_symm_apply ⟨y, hyU⟩)⟩
      have hexP : ∃ P ∈ ({P0, P1, P2} : Finset _), x ∈ P ∧ y ∈ P ∧ P ∈ L ∧ 3 ≤ P.card := by
        have hP0L : P0 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hP0LU).1).2
        have hP1L : P1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hP1LU).1).2
        have hP2L : P2 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hP2LU).1).2
        have hcard3 : ∀ P : Finset (Fin n), x ∈ P → (P ∩ U).card = 2 → 3 ≤ P.card := by
          intro P hxP h2
          have hxNotU : x ∉ P ∩ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hxb
          have hsub : insert x (P ∩ U) ⊆ P := Finset.insert_subset hxP Finset.inter_subset_left
          have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hxNotU, h2] at this; exact this
        have hmem_tr : ∀ (P : Finset (Fin n)) (k : Fin 6), k ∈ trace eU P → (eU k).1 ∈ P :=
          fun P k hk => (Finset.mem_filter.mp hk).2
        fin_cases u
        · exact ⟨P0, by simp, hxP0, hu ▸ hmem_tr P0 0 (by rw [hP0tr]; decide), hP0L, hcard3 P0 hxP0 hP_U.1⟩
        · exact ⟨P1, by simp, hxP1, hu ▸ hmem_tr P1 1 (by rw [hP1tr]; decide), hP1L, hcard3 P1 hxP1 hP_U.2.1⟩
        · exact ⟨P2, by simp, hxP2, hu ▸ hmem_tr P2 2 (by rw [hP2tr]; decide), hP2L, hcard3 P2 hxP2 hP_U.2.2⟩
        · exact ⟨P2, by simp, hxP2, hu ▸ hmem_tr P2 3 (by rw [hP2tr]; decide), hP2L, hcard3 P2 hxP2 hP_U.2.2⟩
        · exact ⟨P1, by simp, hxP1, hu ▸ hmem_tr P1 4 (by rw [hP1tr]; decide), hP1L, hcard3 P1 hxP1 hP_U.2.1⟩
        · exact ⟨P0, by simp, hxP0, hu ▸ hmem_tr P0 5 (by rw [hP0tr]; decide), hP0L, hcard3 P0 hxP0 hP_U.1⟩
      obtain ⟨P, _, hxP, hyP, hPL, hP3⟩ := hexP
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ hxb)
      have hneP : ({x, y} : Finset (Fin n)) ≠ P := fun h => by have := Finset.card_pair hxy; rw [h] at this; omega
      have hsub : ({x, y} : Finset (Fin n)) ⊆ {x, y} ∩ P := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp, hxP⟩
        · exact Finset.mem_inter.mpr ⟨by simp, hyP⟩
      have h2 := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
      have hpairL' : ({x, y} : Finset (Fin n)) ∈ L := hpairL
      have := hlin ({x, y} : Finset (Fin n)) hpairL' P hPL hneP; omega
    -- Explicit matching assignment on Fin b'.card × Fin 6 -> Option (Fin 8)
    let mCol : Nat × Nat → Option (Fin 8) := fun ju =>
      match ju with
      | (0, 1) | (1, 2) | (2, 3) | (3, 4) => some 1
      | (0, 0) | (1, 3) | (2, 5) | (3, 2) => some 2
      | (0, 4) | (1, 5) | (2, 0) | (3, 1) => some 3
      | (4, 3) => if h : 4 < b'.card then (if (eB ⟨4, h⟩).1 ∉ T0 then some 4 else none) else none
      | (4, 1) => if h : 4 < b'.card then (if (eB ⟨4, h⟩).1 ∉ T1 then some 5 else none) else none
      | _ => none
    let edgeCol : Fin n × Fin n → Option (Fin 8) := fun p =>
      if h1 : p.1 ∈ b' then
        if h2 : p.2 ∈ U then mCol ((eB.symm ⟨p.1, h1⟩).val, (eU.symm ⟨p.2, h2⟩).val) else none
      else none
    let G' : Finset (Fin n × Fin n) := G.filter (fun p => edgeCol p = none)
    have hdegL : ∀ z : Fin n, (G'.filter (fun p => p.1 = z)).card ≤ F := by
      intro z
      by_cases hz : z ∈ b'
      · let j := eB.symm ⟨z, hz⟩
        have hjz : (eB j).1 = z := congrArg Subtype.val (eB.apply_symm_apply ⟨z, hz⟩)
        have hproj : (G'.filter (fun p => p.1 = z)).card = ((G'.filter (fun p => p.1 = z)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
        rw [hproj]
        by_cases hj4 : j.val < 4
        · let miss : Finset (Fin 6) := match j.val with | 0 => {1, 0, 4} | 1 => {2, 3, 5} | 2 => {3, 5, 0} | _ => {4, 2, 1}
          have hmiss3 : miss.card = 3 := by
            dsimp only [miss]; interval_cases j.val <;> decide
          have hsub : (G'.filter (fun p => p.1 = z)).image Prod.snd ⊆ U \ (miss.image (fun u => (eU u).1)) := by
            intro y hy
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨hpG', hpz⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpG, hnone⟩ := Finset.mem_filter.mp hpG'
            have hyU : p.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hmem => ?_⟩
            obtain ⟨u, huM, huEq⟩ := Finset.mem_image.mp hmem
            have hp1 : p.1 ∈ b' := hpz ▸ hz
            have hec : edgeCol p = mCol (j.val, u.val) := by
              dsimp only [edgeCol]; rw [dif_pos hp1, dif_pos hyU]
              have hje : eB.symm ⟨p.1, hp1⟩ = j := by subst hpz; rfl
              have hue : eU.symm ⟨p.2, hyU⟩ = u := eU.injective (Subtype.ext (by simp [huEq]))
              rw [hje, hue]
            rw [hec] at hnone
            have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
            rcases this with hjv | hjv | hjv | hjv <;>
              (dsimp only [miss] at huM; rw [hjv] at huM hnone; fin_cases u <;>
                simp only [Finset.mem_insert, Finset.mem_singleton] at huM <;>
                first | (simp [mCol] at hnone; done) | exact absurd huM (by decide))
          have hmi_sub : miss.image (fun u => (eU u).1) ⊆ U := fun y hy => by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact (eU u).2
          have hmi_card : (miss.image (fun u => (eU u).1)).card = 3 := by
            rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => eU.injective (Subtype.ext h)), hmiss3]
          calc ((G'.filter (fun p => p.1 = z)).image Prod.snd).card
              ≤ (U \ miss.image (fun u => (eU u).1)).card := Finset.card_le_card hsub
            _ = 3 := by rw [Finset.card_sdiff_of_subset hmi_sub, hu6, hmi_card]
            _ ≤ F := by omega
        · have hj4eq : j.val = 4 := by have := j.isLt; omega
          have hb6 : b.card = 6 := by have := j.isLt; omega
          have hF4 : F = 4 := by omega
          by_cases hzT : z ∈ T0 ∨ z ∈ T1
          · -- z hits a triple T ∈ {T0, T1}: z has ≤ 6 - 3 = 3 neighbors in G!
            have hhit : ∃ T ∈ ({T0, T1} : Finset _), z ∈ T ∧ (T ∩ U).card = 3 ∧ T ∈ L := by
              rcases hzT with h0 | h1
              · exact ⟨T0, by simp, h0, hT_U.1, (Finset.mem_erase.mp (Finset.mem_filter.mp hT0.1).1).2⟩
              · exact ⟨T1, by simp, h1, hT_U.2.1, (Finset.mem_erase.mp (Finset.mem_filter.mp hT1.1).1).2⟩
            obtain ⟨T, _, hzT', hTU3, hTL⟩ := hhit
            have hsub : (G'.filter (fun p => p.1 = z)).image Prod.snd ⊆ U \ (T ∩ U) := by
              intro y hy
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨hpG', hpz⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpG, _⟩ := Finset.mem_filter.mp hpG'
              obtain ⟨hpBU, hpairL⟩ := Finset.mem_filter.mp hpG
              have hyU : p.2 ∈ U := (Finset.mem_product.mp hpBU).2
              refine Finset.mem_sdiff.mpr ⟨hyU, fun hyTU => ?_⟩
              have hyT : p.2 ∈ T := (Finset.mem_inter.mp hyTU).1
              have hzy : z ≠ p.2 := fun h => (Finset.mem_sdiff.mp hyU).2 (h ▸ (Finset.mem_erase.mp hz).2)
              have hTge3 : 3 ≤ T.card := hTU3 ▸ Finset.card_le_card Finset.inter_subset_left
              have hneT : ({p.1, p.2} : Finset (Fin n)) ≠ T := fun h => by
                have := Finset.card_pair (hpz.symm ▸ hzy); rw [h] at this; omega
              have hs : ({p.1, p.2} : Finset (Fin n)) ⊆ {p.1, p.2} ∩ T := fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨by simp, hpz ▸ hzT'⟩
                · exact Finset.mem_inter.mpr ⟨by simp, hyT⟩
              have h2 := (Finset.card_pair (hpz.symm ▸ hzy)).symm ▸ Finset.card_le_card hs
              have := hlin _ hpairL _ hTL hneT; omega
            calc ((G'.filter (fun p => p.1 = z)).image Prod.snd).card
                ≤ (U \ (T ∩ U)).card := Finset.card_le_card hsub
              _ = 3 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hu6, hTU3]
              _ ≤ F := by omega
          · push Not at hzT
            have hsub : (G'.filter (fun p => p.1 = z)).image Prod.snd ⊆ U \ {(eU 3).1, (eU 1).1} := by
              intro y hy
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨hpG', hpz⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpG, hnone⟩ := Finset.mem_filter.mp hpG'
              have hyU : p.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2
              refine Finset.mem_sdiff.mpr ⟨hyU, fun hmem => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              have hp1 : p.1 ∈ b' := hpz ▸ hz
              have hje : eB.symm ⟨p.1, hp1⟩ = j := by subst hpz; rfl
              have hlt4 : 4 < b'.card := hj4eq ▸ j.isLt
              have heB4 : (eB ⟨4, hlt4⟩).1 = z := by
                have : (⟨4, hlt4⟩ : Fin b'.card) = j := Fin.ext hj4eq.symm
                rw [this]; exact hjz
              rcases hmem with hy3 | hy1
              · have hue : eU.symm ⟨p.2, hyU⟩ = 3 :=
                  eU.injective (Subtype.ext (by rw [eU.apply_symm_apply]; exact hy3))
                dsimp only [edgeCol] at hnone; rw [dif_pos hp1, dif_pos hyU, hje, hj4eq, hue] at hnone
                simp only [mCol, dif_pos hlt4, heB4, hzT.1, not_false_eq_true, ↓reduceIte] at hnone
                cases hnone
              · have hue : eU.symm ⟨p.2, hyU⟩ = 1 :=
                  eU.injective (Subtype.ext (by rw [eU.apply_symm_apply]; exact hy1))
                dsimp only [edgeCol] at hnone; rw [dif_pos hp1, dif_pos hyU, hje, hj4eq, hue] at hnone
                simp only [mCol, dif_pos hlt4, heB4, hzT.2, not_false_eq_true, ↓reduceIte] at hnone
                cases hnone
            have hne31 : (eU 3).1 ≠ (eU 1).1 := fun h => by have := eU.injective (Subtype.ext h); cases this
            have hsub31 : ({(eU 3).1, (eU 1).1} : Finset (Fin n)) ⊆ U := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> exact (eU _).2
            calc ((G'.filter (fun p => p.1 = z)).image Prod.snd).card
                ≤ (U \ {(eU 3).1, (eU 1).1}).card := Finset.card_le_card hsub
              _ = 4 := by rw [Finset.card_sdiff_of_subset hsub31, hu6, Finset.card_pair hne31]
              _ ≤ F := by omega
      · have hem : G'.filter (fun p => p.1 = z) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpG', hpz⟩ := Finset.mem_filter.mp hp
          have hpG := (Finset.mem_filter.mp hpG').1
          have hzb : z ∈ b := hpz ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1
          have hzx : z = x := by by_contra hne; exact hz (Finset.mem_erase.mpr ⟨hne, hzb⟩)
          exact hG_no_x p.2 (by rw [← hzx, ← hpz]; exact hpG)
        rw [hem, Finset.card_empty]; exact Nat.zero_le _
    have hdegR : ∀ y : Fin n, (G'.filter (fun p => p.2 = y)).card ≤ F := by
      intro y
      by_cases hyU : y ∈ U
      · obtain ⟨u, huEq⟩ : ∃ u : Fin 6, eU.symm ⟨y, hyU⟩ = u := ⟨_, rfl⟩
        have hproj : (G'.filter (fun p => p.2 = y)).card = ((G'.filter (fun p => p.2 = y)).image Prod.fst).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        rw [hproj]
        let j1 : Fin b'.card := ⟨match u.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | _ => 1,
          lt_of_lt_of_le (by generalize hv : u.val = v; have : v < 6 := hv ▸ u.isLt; interval_cases v <;> decide) hb'4⟩
        let j2 : Fin b'.card := ⟨match u.val with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 3 | _ => 2,
          lt_of_lt_of_le (by generalize hv : u.val = v; have : v < 6 := hv ▸ u.isLt; interval_cases v <;> decide) hb'4⟩
        have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; fin_cases u <;> simp [j1, j2] at this
        have hsub : (G'.filter (fun p => p.2 = y)).image Prod.fst ⊆ b' \ {(eB j1).1, (eB j2).1} := by
          intro z hz
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hpG', hpy⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpG, hnone⟩ := Finset.mem_filter.mp hpG'
          have hp1b : p.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1
          have hp1ne : p.1 ≠ x := fun h => hG_no_x p.2 (h ▸ hpG)
          have hp1b' : p.1 ∈ b' := Finset.mem_erase.mpr ⟨hp1ne, hp1b⟩
          refine Finset.mem_sdiff.mpr ⟨hp1b', fun hmem => ?_⟩
          have hue : eU.symm ⟨p.2, hpy ▸ hyU⟩ = u := by subst hpy; exact huEq
          dsimp only [edgeCol] at hnone; rw [dif_pos hp1b', dif_pos (hpy ▸ hyU), hue] at hnone
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have hje : eB.symm ⟨p.1, hp1b'⟩ = j1 := eB.injective (Subtype.ext (by simp [h1]))
            rw [hje] at hnone; fin_cases u <;> simp only [j1, mCol] at hnone <;> cases hnone
          · have hje : eB.symm ⟨p.1, hp1b'⟩ = j2 := eB.injective (Subtype.ext (by simp [h2]))
            rw [hje] at hnone; fin_cases u <;> simp only [j2, mCol] at hnone <;> cases hnone
        have hne12 : (eB j1).1 ≠ (eB j2).1 := fun h => hj12 (eB.injective (Subtype.ext h))
        have hsub12 : ({(eB j1).1, (eB j2).1} : Finset (Fin n)) ⊆ b' := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact (eB _).2
        calc ((G'.filter (fun p => p.2 = y)).image Prod.fst).card
            ≤ (b' \ {(eB j1).1, (eB j2).1}).card := Finset.card_le_card hsub
          _ = b'.card - 2 := by rw [Finset.card_sdiff_of_subset hsub12, Finset.card_pair hne12]
          _ ≤ F := by omega
      · have hem : G'.filter (fun p => p.2 = y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have hpG := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          exact hyU ((Finset.mem_filter.mp hp).2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).2)
        rw [hem, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨cK, hcKL, hcKR⟩ := E19NearBlock.bipartite_edge_coloring G' F hdegL hdegR
    -- Classify every a ∈ L \ ({b} ∪ LU L b) as a unique pair in G
    have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU L b → ∃ p ∈ G, a = {p.1, p.2} := by
      intro a ha hab haLU
      have hlt2 : (a ∩ U).card ≤ 1 := by
        have : ¬ 2 ≤ (a ∩ U).card := fun h2 => haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
        omega
      have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
      have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
        have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hzb : z ∈ b <;> simp [hzb]
        have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have ha2 := hsize a ha
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : (a ∩ b).card = 1)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (a ∩ U).card = 1)
      have ha_eq : a = {z, y} := by
        ext w
        have hunion : w ∈ a ↔ w ∈ a ∩ b ∨ w ∈ a ∩ U := by
          simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hwb : w ∈ b <;> simp [hwb]
        rw [hunion, hz, hy]; simp
      refine ⟨(z, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)).2,
         (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2⟩, ha_eq ▸ ha⟩, ha_eq⟩
    have hpair_uniq : ∀ p₁ p₂ : Fin n × Fin n, p₁ ∈ G → p₂ ∈ G → ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2} → p₁ = p₂ := by
      intro p₁ p₂ h1 h2 heq
      have hb1 : p₁.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      have hu1 : p₁.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have hb2 : p₂.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      have hu2 : p₂.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
      have h1in : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2in : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
      refine Prod.ext (h1in.resolve_right fun h => (Finset.mem_sdiff.mp hu2).2 (h ▸ hb1))
        (h2in.resolve_left fun h => (Finset.mem_sdiff.mp hu1).2 (h ▸ hb2))
    let c : L → Fin n := fun A =>
      if A.1 = b then ⟨0, by omega⟩
      else if A.1 = P0 then ⟨1, by omega⟩
      else if A.1 = P1 then ⟨2, by omega⟩
      else if A.1 = P2 then ⟨3, by omega⟩
      else if A.1 = T0 then ⟨4, by omega⟩
      else if A.1 = T1 then ⟨5, by omega⟩
      else if A.1 = T2 then ⟨6, by omega⟩
      else if A.1 = T3 then ⟨7, by omega⟩
      else if h2 : ∃ p ∈ G, A.1 = {p.1, p.2} then
        let p := h2.choose
        match hm : edgeCol p with
        | some r => ⟨r.val, by have := r.isLt; omega⟩
        | none => ⟨8 + (cK ⟨p, Finset.mem_filter.mpr ⟨h2.choose_spec.1, hm⟩⟩).val,
            by have hlt : (cK ⟨p, Finset.mem_filter.mpr ⟨h2.choose_spec.1, hm⟩⟩).val < n - 8 := (cK _).isLt; omega⟩
      else ⟨0, by omega⟩
    have hmCol_prop : ∀ p₁ p₂ : Fin n × Fin n, p₁ ∈ G → p₂ ∈ G → p₁ ≠ p₂ → ∀ r : Fin 8,
        edgeCol p₁ = some r → edgeCol p₂ = some r → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
      intro p₁ p₂ _ _ hne r h1 h2
      dsimp only [edgeCol] at h1 h2
      split_ifs at h1 with hb1 hu1; split_ifs at h2 with hb2 hu2
      let j1 := eB.symm ⟨p₁.1, hb1⟩; let u1 := eU.symm ⟨p₁.2, hu1⟩
      let j2 := eB.symm ⟨p₂.1, hb2⟩; let u2 := eU.symm ⟨p₂.2, hu2⟩
      have hju_ne : j1.val ≠ j2.val ∨ u1.val ≠ u2.val := by
        by_contra h; push Not at h
        have hje : p₁.1 = p₂.1 := congrArg Subtype.val (eB.symm.injective (Fin.ext h.1))
        have hue : p₁.2 = p₂.2 := congrArg Subtype.val (eU.symm.injective (Fin.ext h.2))
        exact hne (Prod.ext hje hue)
      have hj1lt : j1.val < 5 := by have := j1.isLt; omega
      have hj2lt : j2.val < 5 := by have := j2.isLt; omega
      have hne_both : j1.val ≠ j2.val ∧ u1.val ≠ u2.val := by
        change mCol (j1.val, u1.val) = some r at h1
        change mCol (j2.val, u2.val) = some r at h2
        have hmCol_to_base : ∀ a : Fin 5, ∀ b' : Fin 6, mCol (a.val, b'.val) = some r → mColBase a.val b'.val = some r := by
          intro a b' hm
          fin_cases a <;> fin_cases b' <;> dsimp only [mCol, mColBase] at hm ⊢
          all_goals first | exact hm | (split_ifs at hm <;> exact hm)
        have hres := mColBase_inj ⟨j1.val, hj1lt⟩ ⟨j2.val, hj2lt⟩ u1 u2 r
          (hmCol_to_base ⟨j1.val, hj1lt⟩ u1 h1) (hmCol_to_base ⟨j2.val, hj2lt⟩ u2 h2) (by
            rcases hju_ne with h | h
            · exact Or.inl (fun heq => h (congrArg (fun x : Fin 5 => x.val) heq))
            · exact Or.inr (fun heq => h (congrArg (fun x : Fin 6 => x.val) heq)))
        exact ⟨fun h => hres.1 (Fin.ext h), fun h => hres.2 (Fin.ext h)⟩
      exact ⟨fun h => hne_both.1 (congrArg Fin.val (by show eB.symm ⟨p₁.1, hb1⟩ = eB.symm ⟨p₂.1, hb2⟩; simp [h])),
        fun h => hne_both.2 (congrArg Fin.val (by show eU.symm ⟨p₁.2, hu1⟩ = eU.symm ⟨p₂.2, hu2⟩; simp [h]))⟩
    have hmCol_disj_big : ∀ p : Fin n × Fin n, p ∈ G → ∀ r : Fin 8, edgeCol p = some r →
        (r = 1 → Disjoint ({p.1, p.2} : Finset (Fin n)) P0) ∧
        (r = 2 → Disjoint ({p.1, p.2} : Finset (Fin n)) P1) ∧
        (r = 3 → Disjoint ({p.1, p.2} : Finset (Fin n)) P2) ∧
        (r = 4 → Disjoint ({p.1, p.2} : Finset (Fin n)) T0) ∧
        (r = 5 → Disjoint ({p.1, p.2} : Finset (Fin n)) T1) ∧
        r ≠ 0 ∧ r ≠ 6 ∧ r ≠ 7 := by
      intro p hpG r hr
      dsimp only [edgeCol] at hr
      split_ifs at hr with hb1 hu1
      let j := eB.symm ⟨p.1, hb1⟩
      obtain ⟨u, huEq⟩ : ∃ u : Fin 6, eU.symm ⟨p.2, hu1⟩ = u := ⟨_, rfl⟩
      have hjlt : j.val < 5 := by have := j.isLt; omega
      have hjb : p.1 ∈ b ∧ p.1 ≠ x := ⟨(Finset.mem_erase.mp hb1).2, (Finset.mem_erase.mp hb1).1⟩
      have hp1_notP : ∀ P ∈ ({P0, P1, P2} : Finset _), p.1 ∉ P := by
        intro P hP hmem
        have hPL : P ∈ L := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP0LU).1).2
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP1LU).1).2
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP2LU).1).2
        have hPb : P ≠ b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP0LU).1).1
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP1LU).1).1
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP2LU).1).1
        have hxP : x ∈ P := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl | rfl <;> assumption
        have hsub : ({p.1, x} : Finset (Fin n)) ⊆ P ∩ b := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hmem, hjb.1⟩
          · exact Finset.mem_inter.mpr ⟨hxP, hxb⟩
        have h2 := (Finset.card_pair hjb.2).symm ▸ Finset.card_le_card hsub
        have := hlin P hPL b hb hPb; omega
      have hp2_not : ∀ A : Finset (Fin n), u ∉ trace eU A → p.2 ∉ A := fun A huA hp2A => by
        have hue2 : (eU u).1 = p.2 := by rw [← huEq]; exact congrArg Subtype.val (eU.apply_symm_apply ⟨p.2, hu1⟩)
        exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hue2]⟩)
      have mkDisj : ∀ A : Finset (Fin n), p.1 ∉ A → p.2 ∉ A → Disjoint ({p.1, p.2} : Finset (Fin n)) A := by
        intro A h1 h2; refine Finset.disjoint_left.mpr fun w hw hA => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> contradiction
      change mCol (j.val, (eU.symm ⟨p.2, hu1⟩).val) = some r at hr
      rw [huEq] at hr
      obtain ⟨j5, hj5v⟩ : ∃ j5 : Fin 5, j5.val = j.val := ⟨⟨j.val, hjlt⟩, rfl⟩
      rw [← hj5v] at hr
      fin_cases j5 <;> fin_cases u <;> dsimp only at hr <;> dsimp only [mCol] at hr
      all_goals first
        | exact Option.noConfusion hr
        | (cases hr
           refine ⟨fun h => by first | exact absurd h (by decide) | exact mkDisj P0 (hp1_notP P0 (by simp)) (hp2_not P0 (by rw [hP0tr]; decide)),
             fun h => by first | exact absurd h (by decide) | exact mkDisj P1 (hp1_notP P1 (by simp)) (hp2_not P1 (by rw [hP1tr]; decide)),
             fun h => by first | exact absurd h (by decide) | exact mkDisj P2 (hp1_notP P2 (by simp)) (hp2_not P2 (by rw [hP2tr]; decide)),
             fun h => absurd h (by decide), fun h => absurd h (by decide), by decide, by decide, by decide⟩)
        | (split_ifs at hr with hlt4 <;> first
           | exact Option.noConfusion hr
           | (cases hr
              have hp1_not : p.1 ∉ T0 := by
                have heq : (⟨4, hlt4⟩ : Fin b'.card) = j := Fin.ext hj5v
                have h1 : (eB ⟨4, hlt4⟩).1 = p.1 := by rw [heq]; exact congrArg Subtype.val (eB.apply_symm_apply ⟨p.1, hb1⟩)
                rw [← h1]; assumption
              exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                fun _ => mkDisj T0 hp1_not (hp2_not T0 (by rw [hT0.2]; decide)),
                fun h => absurd h (by decide), by decide, by decide, by decide⟩))
        | (split_ifs at hr with hlt4 <;> first
           | exact Option.noConfusion hr
           | (cases hr
              have hp1_not : p.1 ∉ T1 := by
                have heq : (⟨4, hlt4⟩ : Fin b'.card) = j := Fin.ext hj5v
                have h1 : (eB ⟨4, hlt4⟩).1 = p.1 := by rw [heq]; exact congrArg Subtype.val (eB.apply_symm_apply ⟨p.1, hb1⟩)
                rw [← h1]; assumption
              exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
                fun h => absurd h (by decide),
                fun _ => mkDisj T1 hp1_not (hp2_not T1 (by rw [hT1.2]; decide)),
                by decide, by decide, by decide⟩))
    refine ⟨c, fun A B hne hmeet heq => ?_⟩
    have hneV : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hnot_pair : ∀ X : L, X.1 ≠ b → X.1 ≠ P0 → X.1 ≠ P1 → X.1 ≠ P2 → X.1 ≠ T0 → X.1 ≠ T1 → X.1 ≠ T2 → X.1 ≠ T3 →
        ∃ p ∈ G, X.1 = {p.1, p.2} := fun X hxb' h0 h1 h2 h3 h4 h5 h6 =>
      hclass X.1 X.2 hxb' (fun hLU => by
        rw [hLU_eq] at hLU; simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hLU
        rcases hLU with h | h | h | h | h | h | h
        · exact h3 h
        · exact h4 h
        · exact h5 h
        · exact h6 h
        · exact h0 h
        · exact h1 h
        · exact h2 h)
    have hc_cases : ∀ X : L,
        ((c X).val < 8 ∧
          ((c X).val = 0 → X.1 = b) ∧ ((c X).val = 1 → X.1 = P0) ∧ ((c X).val = 2 → X.1 = P1) ∧
          ((c X).val = 3 → X.1 = P2) ∧ ((c X).val = 4 → X.1 = T0) ∧ ((c X).val = 5 → X.1 = T1) ∧
          ((c X).val = 6 → X.1 = T2) ∧ ((c X).val = 7 → X.1 = T3)) ∨
        (∃ (p : Fin n × Fin n), p ∈ G ∧ X.1 = {p.1, p.2} ∧ ∃ r : Fin 8, edgeCol p = some r ∧ (c X).val = r.val) ∨
        (∃ (p : Fin n × Fin n) (hpG : p ∈ G) (hm : edgeCol p = none),
          X.1 = {p.1, p.2} ∧ (c X).val = 8 + (cK ⟨p, Finset.mem_filter.mpr ⟨hpG, hm⟩⟩).val) := by
      intro X
      dsimp only [c]
      by_cases h0 : X.1 = b
      · rw [if_pos h0]; exact Or.inl ⟨by simp, fun _ => h0, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
      · rw [if_neg h0]
        by_cases h1 : X.1 = P0
        · rw [if_pos h1]; exact Or.inl ⟨by simp, fun h => by simp at h, fun _ => h1, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
        · rw [if_neg h1]
          by_cases h2 : X.1 = P1
          · rw [if_pos h2]; exact Or.inl ⟨by simp, fun h => by simp at h, fun h => by simp at h, fun _ => h2, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
          · rw [if_neg h2]
            by_cases h3 : X.1 = P2
            · rw [if_pos h3]; exact Or.inl ⟨by simp, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => h3, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
            · rw [if_neg h3]
              by_cases h4 : X.1 = T0
              · rw [if_pos h4]; exact Or.inl ⟨by simp, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => h4, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
              · rw [if_neg h4]
                by_cases h5 : X.1 = T1
                · rw [if_pos h5]; exact Or.inl ⟨by simp, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => h5, fun h => by simp at h, fun h => by simp at h⟩
                · rw [if_neg h5]
                  by_cases h6 : X.1 = T2
                  · rw [if_pos h6]; exact Or.inl ⟨by simp, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => h6, fun h => by simp at h⟩
                  · rw [if_neg h6]
                    by_cases h7 : X.1 = T3
                    · rw [if_pos h7]; exact Or.inl ⟨by simp, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => h7⟩
                    · rw [if_neg h7]
                      have hG := hnot_pair X h0 h1 h2 h3 h4 h5 h6 h7
                      rw [dif_pos hG]
                      rcases Option.eq_none_or_eq_some (edgeCol hG.choose) with hnone | ⟨r, hsome⟩
                      · refine Or.inr (Or.inr ⟨hG.choose, hG.choose_spec.1, hnone, hG.choose_spec.2, ?_⟩)
                        split
                        · rename_i r' hr'; rw [hnone] at hr'; cases hr'
                        · rfl
                      · refine Or.inr (Or.inl ⟨hG.choose, hG.choose_spec.1, hG.choose_spec.2, r, hsome, ?_⟩)
                        split
                        · rename_i r' hr'; rw [hsome] at hr'; cases hr'; rfl
                        · rename_i hr'; rw [hsome] at hr'; cases hr'
    have hbig_vs_pair : ∀ (X Y : L),
        ((c X).val < 8 ∧
          ((c X).val = 0 → X.1 = b) ∧ ((c X).val = 1 → X.1 = P0) ∧ ((c X).val = 2 → X.1 = P1) ∧
          ((c X).val = 3 → X.1 = P2) ∧ ((c X).val = 4 → X.1 = T0) ∧ ((c X).val = 5 → X.1 = T1) ∧
          ((c X).val = 6 → X.1 = T2) ∧ ((c X).val = 7 → X.1 = T3)) →
        (∃ p ∈ G, Y.1 = {p.1, p.2} ∧ ∃ r : Fin 8, edgeCol p = some r ∧ (c Y).val = r.val) →
        (X.1 ∩ Y.1).Nonempty → (c X).val = (c Y).val → False := by
      rintro X Y ⟨_, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ ⟨p, hpG, hYp, r, hm, hcr⟩ hmt hveq
      have hd := hmCol_disj_big p hpG r hm
      have hdisj : Disjoint Y.1 X.1 := by
        rw [hYp]
        have hrv : (c X).val = r.val := hveq.trans hcr
        fin_cases r
        · exact (hd.2.2.2.2.2.1 rfl).elim
        · rw [hb1 hrv]; exact hd.1 rfl
        · rw [hb2 hrv]; exact hd.2.1 rfl
        · rw [hb3 hrv]; exact hd.2.2.1 rfl
        · rw [hb4 hrv]; exact hd.2.2.2.1 rfl
        · rw [hb5 hrv]; exact hd.2.2.2.2.1 rfl
        · exact (hd.2.2.2.2.2.2.1 rfl).elim
        · exact (hd.2.2.2.2.2.2.2 rfl).elim
      exact Finset.not_disjoint_iff_nonempty_inter.mpr hmt hdisj.symm
    have hmeet_pair : ∀ (pA pB : Fin n × Fin n), pA ∈ G → pB ∈ G →
        A.1 = {pA.1, pA.2} → B.1 = {pB.1, pB.2} → pA.1 = pB.1 ∨ pA.2 = pB.2 := by
      intro pA pB hpAG hpBG hAp hBp
      obtain ⟨w, hw⟩ := hmeet
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
      rw [hAp] at hw1; rw [hBp] at hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      have hbA : pA.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).1
      have huA : pA.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpAG).1).2
      have hbB : pB.1 ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).1
      have huB : pB.2 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hpBG).1).2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact Or.inl h
      · exact absurd (h ▸ hbA) (Finset.mem_sdiff.mp huB).2
      · exact absurd (h.symm ▸ hbB) (Finset.mem_sdiff.mp huA).2
      · exact Or.inr h
    have hval_eq := congrArg Fin.val heq
    rcases hc_cases A with hA | hA | hA <;> rcases hc_cases B with hB | hB | hB
    · have hlt : (c A).val < 8 := hA.1
      have hcases : (c A).val = 0 ∨ (c A).val = 1 ∨ (c A).val = 2 ∨ (c A).val = 3 ∨
          (c A).val = 4 ∨ (c A).val = 5 ∨ (c A).val = 6 ∨ (c A).val = 7 := by omega
      rcases hcases with h | h | h | h | h | h | h | h
      · exact hneV ((hA.2.1 h).trans (hB.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.1 h).trans (hB.2.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.2.1 h).trans (hB.2.2.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.2.2.1 h).trans (hB.2.2.2.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.2.2.1 (hval_eq.symm.trans h)).symm)
      · exact hneV ((hA.2.2.2.2.2.2.2.2 h).trans (hB.2.2.2.2.2.2.2.2 (hval_eq.symm.trans h)).symm)
    · exact hbig_vs_pair A B hA hB hmeet hval_eq
    · obtain ⟨_, _, _, _, hB8⟩ := hB; have := hA.1; omega
    · exact hbig_vs_pair B A hB hA (Finset.inter_comm A.1 B.1 ▸ hmeet) hval_eq.symm
    · obtain ⟨pA, hpAG, hAp, rA, hmA, hcrA⟩ := hA
      obtain ⟨pB, hpBG, hBp, rB, hmB, hcrB⟩ := hB
      have hpA_ne_pB : pA ≠ pB := fun h => hneV (hAp.trans (h ▸ hBp.symm))
      have hrEq : rA = rB := Fin.ext (by omega)
      have hdisj := hmCol_prop pA pB hpAG hpBG hpA_ne_pB rA hmA (hrEq ▸ hmB)
      exact (hmeet_pair pA pB hpAG hpBG hAp hBp).elim hdisj.1 hdisj.2
    · obtain ⟨_, _, _, rA, _, hcrA⟩ := hA
      obtain ⟨_, _, _, _, hB8⟩ := hB
      have := rA.isLt; omega
    · obtain ⟨_, _, _, _, hA8⟩ := hA; have := hB.1; omega
    · obtain ⟨_, _, _, _, hA8⟩ := hA
      obtain ⟨_, _, _, rB, _, hcrB⟩ := hB
      have := rB.isLt; omega
    · obtain ⟨pA, hpAG, hmA, hAp, hA8⟩ := hA
      obtain ⟨pB, hpBG, hmB, hBp, hB8⟩ := hB
      have hpA_ne_pB : pA ≠ pB := fun h => hneV (hAp.trans (h ▸ hBp.symm))
      have hcKeq : cK ⟨pA, Finset.mem_filter.mpr ⟨hpAG, hmA⟩⟩ =
          cK ⟨pB, Finset.mem_filter.mpr ⟨hpBG, hmB⟩⟩ := Fin.ext (by omega)
      have hneG' : (⟨pA, Finset.mem_filter.mpr ⟨hpAG, hmA⟩⟩ : G') ≠
          ⟨pB, Finset.mem_filter.mpr ⟨hpBG, hmB⟩⟩ := fun h => hpA_ne_pB (congrArg Subtype.val h)
      rcases hmeet_pair pA pB hpAG hpBG hAp hBp with h1 | h2
      · exact hcKL _ _ hneG' h1 hcKeq
      · exact hcKR _ _ hneG' h2 hcKeq
  -- Case 3: Exactly two of P0, P1, P2 share a point x ∈ b, and the third is disjoint from both!
  · have hex_split : ∃ (Pa Pb Pc : Finset (Fin n)) (x : Fin n),
        ({Pa, Pb, Pc} : Finset _) = {P0, P1, P2} ∧ Pa ≠ Pb ∧ Pa ≠ Pc ∧ Pb ≠ Pc ∧
        x ∈ b ∧ x ∈ Pa ∧ x ∈ Pb ∧ Disjoint Pa Pc ∧ Disjoint Pb Pc ∧
        (Pa ∩ U).card = 2 ∧ (Pb ∩ U).card = 2 ∧ (Pc ∩ U).card = 2 := by
      have hmeet_b : ∀ (A B : Finset (Fin n)), A ∈ ({P0, P1, P2} : Finset _) → B ∈ ({P0, P1, P2} : Finset _) →
          A ≠ B → ¬ Disjoint A B → ∃ x ∈ b, x ∈ A ∧ x ∈ B := by
        intro A B hA hB hne hnd
        obtain ⟨x, hx⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hnd
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        refine ⟨x, ?_, hxA, hxB⟩
        by_contra hnb
        have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
        all_goals first
          | exact hne rfl
          | exact Finset.disjoint_left.mp hP_disjU.1 (Finset.mem_inter.mpr ⟨hxA, hxU⟩) (Finset.mem_inter.mpr ⟨hxB, hxU⟩)
          | exact Finset.disjoint_left.mp hP_disjU.1.symm (Finset.mem_inter.mpr ⟨hxA, hxU⟩) (Finset.mem_inter.mpr ⟨hxB, hxU⟩)
          | exact Finset.disjoint_left.mp hP_disjU.2.1 (Finset.mem_inter.mpr ⟨hxA, hxU⟩) (Finset.mem_inter.mpr ⟨hxB, hxU⟩)
          | exact Finset.disjoint_left.mp hP_disjU.2.1.symm (Finset.mem_inter.mpr ⟨hxA, hxU⟩) (Finset.mem_inter.mpr ⟨hxB, hxU⟩)
          | exact Finset.disjoint_left.mp hP_disjU.2.2 (Finset.mem_inter.mpr ⟨hxA, hxU⟩) (Finset.mem_inter.mpr ⟨hxB, hxU⟩)
          | exact Finset.disjoint_left.mp hP_disjU.2.2.symm (Finset.mem_inter.mpr ⟨hxA, hxU⟩) (Finset.mem_inter.mpr ⟨hxB, hxU⟩)
      have hdisj_of_not_x : ∀ (A C : Finset (Fin n)) (x : Fin n),
          A ∈ ({P0, P1, P2} : Finset _) → C ∈ ({P0, P1, P2} : Finset _) → A ≠ C →
          x ∈ b → x ∈ A → x ∉ C → Disjoint A C := by
        intro A C x hA hC hne hxb hxA hxC
        by_contra hnd
        obtain ⟨y, hyb, hyA, hyC⟩ := hmeet_b A C hA hC hne hnd
        have hAL : A ∈ L := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP0LU).1).2
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP1LU).1).2
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP2LU).1).2
        have hAb : A ≠ b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP0LU).1).1
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP1LU).1).1
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hP2LU).1).1
        have hxy : x = y := Finset.card_le_one.mp (hlin A hAL b hb hAb)
          x (Finset.mem_inter.mpr ⟨hxA, hxb⟩) y (Finset.mem_inter.mpr ⟨hyA, hyb⟩)
        exact hxC (hxy ▸ hyC)
      have h01 : P0 ≠ P1 := hne_tr _ _ (by rw [hP0tr, hP1tr]; decide)
      have h02 : P0 ≠ P2 := hne_tr _ _ (by rw [hP0tr, hP2tr]; decide)
      have h12 : P1 ≠ P2 := hne_tr _ _ (by rw [hP1tr, hP2tr]; decide)
      by_cases hd01 : ¬ Disjoint P0 P1
      · obtain ⟨x, hxb, hx0, hx1⟩ := hmeet_b P0 P1 (by simp) (by simp) h01 hd01
        have hx2 : x ∉ P2 := fun h => hcase2 ⟨x, hxb, hx0, hx1, h⟩
        exact ⟨P0, P1, P2, x, rfl, h01, h02, h12, hxb, hx0, hx1,
          hdisj_of_not_x P0 P2 x (by simp) (by simp) h02 hxb hx0 hx2,
          hdisj_of_not_x P1 P2 x (by simp) (by simp) h12 hxb hx1 hx2, hP_U.1, hP_U.2.1, hP_U.2.2⟩
      · by_cases hd02 : ¬ Disjoint P0 P2
        · obtain ⟨x, hxb, hx0, hx2⟩ := hmeet_b P0 P2 (by simp) (by simp) h02 hd02
          have hx1 : x ∉ P1 := fun h => hcase2 ⟨x, hxb, hx0, h, hx2⟩
          exact ⟨P0, P2, P1, x, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp), h02, h01, h12.symm, hxb, hx0, hx2,
            hdisj_of_not_x P0 P1 x (by simp) (by simp) h01 hxb hx0 hx1,
            hdisj_of_not_x P2 P1 x (by simp) (by simp) h12.symm hxb hx2 hx1, hP_U.1, hP_U.2.2, hP_U.2.1⟩
        · have hd12 : ¬ Disjoint P1 P2 := fun h => hcase1 ⟨not_not.mp hd01, not_not.mp hd02, h⟩
          obtain ⟨x, hxb, hx1, hx2⟩ := hmeet_b P1 P2 (by simp) (by simp) h12 hd12
          have hx0 : x ∉ P0 := fun h => hcase2 ⟨x, hxb, h, hx1, hx2⟩
          exact ⟨P1, P2, P0, x, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp), h12, h01.symm, h02.symm, hxb, hx1, hx2,
            hdisj_of_not_x P1 P0 x (by simp) (by simp) h01.symm hxb hx1 hx0,
            hdisj_of_not_x P2 P0 x (by simp) (by simp) h02.symm hxb hx2 hx0, hP_U.2.1, hP_U.2.2, hP_U.1⟩
    obtain ⟨Pa, Pb, Pc, x, hPset, hneab, hneac, hnebc, hxb, hxPa, hxPb, hdac, hdbc, hPaU, hPbU, hPcU⟩ := hex_split
    have hPaLU : Pa ∈ LU L b := by
      have hPaMem : Pa ∈ ({P0, P1, P2} : Finset _) := by rw [← hPset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hPaMem
      rcases hPaMem with rfl | rfl | rfl <;> assumption
    have hxNotB0 : x ∉ bZero L b := fun h => (Finset.mem_filter.mp h).2 Pa hPaLU hxPa
    have hb0_le : (bZero L b).card ≤ b.card - 1 := by
      have hsub : bZero L b ⊆ b.erase x := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hxNotB0 (h ▸ hz), (Finset.mem_filter.mp hz).1⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_erase_of_mem hxb))
    have hS7_P : ∀ a ∈ S7, a = T0 ∨ a = T1 ∨ a = T2 ∨ a = T3 ∨ a = Pa ∨ a = Pb ∨ a = Pc := by
      intro a ha
      simp only [S7, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · have hPa3 : a ∈ ({Pa, Pb, Pc} : Finset _) := by rw [hPset, h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hPa3
        rcases hPa3 with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
      · have hPa3 : a ∈ ({Pa, Pb, Pc} : Finset _) := by rw [hPset, h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hPa3
        rcases hPa3 with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
      · have hPa3 : a ∈ ({Pa, Pb, Pc} : Finset _) := by rw [hPset, h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hPa3
        rcases hPa3 with h' | h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
    by_cases hsub3b : b.card = 5 ∧ (bZero L b).card = 4
    · -- bZero = b.erase x, so only x hits LU; T0 meets Pa in U, hence x ∉ T0, hence Disjoint T0 b! Take I₀ = {T0}, k = 5!
      have hb0_eq : bZero L b = b.erase x :=
        Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr ⟨fun h => hxNotB0 (h ▸ hz), (Finset.mem_filter.mp hz).1⟩)
          (by rw [Finset.card_erase_of_mem hxb]; omega)
      have hxNotT0 : x ∉ T0 := by
        intro hxT0
        have hPaL : Pa ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hPaLU).1).2
        have hT0L : T0 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hT0.1).1).2
        have hne_TP : T0 ≠ Pa := fun h => by rw [h, hPaU] at hT_U; omega
        have hexU : ∃ u : Fin 6, u ∈ trace eU T0 ∧ u ∈ trace eU Pa := by
          have hPaMem : Pa ∈ ({P0, P1, P2} : Finset _) := by rw [← hPset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hPaMem
          rcases hPaMem with rfl | rfl | rfl
          · exact ⟨0, by rw [hT0.2]; decide, by rw [hP0tr]; decide⟩
          · exact ⟨1, by rw [hT0.2]; decide, by rw [hP1tr]; decide⟩
          · exact ⟨2, by rw [hT0.2]; decide, by rw [hP2tr]; decide⟩
        obtain ⟨u, huT, huP⟩ := hexU
        have hxu : x ≠ (eU u).1 := fun h => (Finset.mem_sdiff.mp (eU u).2).2 (h ▸ hxb)
        have hs : ({x, (eU u).1} : Finset (Fin n)) ⊆ T0 ∩ Pa := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxT0, hxPa⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp huT).2, (Finset.mem_filter.mp huP).2⟩
        have h2 := (Finset.card_pair hxu).symm ▸ Finset.card_le_card hs
        have := hlin T0 hT0L Pa hPaL hne_TP; omega
      have hT0_disj_b : Disjoint T0 b := Finset.disjoint_left.mpr fun z hzT hzb => by
        by_cases hzx : z = x
        · exact hxNotT0 (hzx ▸ hzT)
        · have hz0 : z ∈ bZero L b := hb0_eq.symm ▸ Finset.mem_erase.mpr ⟨hzx, hzb⟩
          exact (Finset.mem_filter.mp hz0).2 T0 hT0.1 hzT
      let cU : ↑(LU L b \ {T0}) → Fin 5 := fun A =>
        if A.1 = T1 then 0 else if A.1 = T2 then 1 else if A.1 = T3 then 2 else if A.1 = Pb then 3 else 4
      have hcU_val : ∀ X : ↑(LU L b \ {T0}),
          (cU X = 0 → X.1 = T1) ∧ (cU X = 1 → X.1 = T2) ∧ (cU X = 2 → X.1 = T3) ∧ (cU X = 3 → X.1 = Pb) ∧
          (cU X = 4 → X.1 = Pa ∨ X.1 = Pc) := by
        intro X
        have hX := hS7_P X.1 (hLU_eq ▸ (Finset.mem_sdiff.mp X.2).1)
        have hXn0 : X.1 ≠ T0 := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp X.2).2
        dsimp only [cU]
        by_cases h1 : X.1 = T1
        · rw [if_pos h1]; exact ⟨fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · rw [if_neg h1]
          by_cases h2 : X.1 = T2
          · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · rw [if_neg h2]
            by_cases h3 : X.1 = T3
            · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            · rw [if_neg h3]
              by_cases h4 : X.1 = Pb
              · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide)⟩
              · rw [if_neg h4]
                have hP : X.1 = Pa ∨ X.1 = Pc := by
                  rcases hX with h | h | h | h | h | h | h
                  · exact (hXn0 h).elim
                  · exact (h1 h).elim
                  · exact (h2 h).elim
                  · exact (h3 h).elim
                  · exact Or.inl h
                  · exact (h4 h).elim
                  · exact Or.inr h
                exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hP⟩
      have hcU_prop : ∀ A B : ↑(LU L b \ {T0}), A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
        intro A B hne hmeet heq
        have hneV : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
        have hA' := hcU_val A; have hB' := hcU_val B
        match hca : cU A with
        | 0 => exact hneV ((hA'.1 hca).trans (hB'.1 (heq.symm.trans hca)).symm)
        | 1 => exact hneV ((hA'.2.1 hca).trans (hB'.2.1 (heq.symm.trans hca)).symm)
        | 2 => exact hneV ((hA'.2.2.1 hca).trans (hB'.2.2.1 (heq.symm.trans hca)).symm)
        | 3 => exact hneV ((hA'.2.2.2.1 hca).trans (hB'.2.2.2.1 (heq.symm.trans hca)).symm)
        | 4 =>
          have hAP := hA'.2.2.2.2 hca
          have hBP := hB'.2.2.2.2 (heq.symm.trans hca)
          rcases hAP with hAP | hAP <;> rcases hBP with hBP | hBP
          all_goals rw [hAP, hBP] at hmeet hneV
          all_goals first
            | exact hneV rfl
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdac
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdac.symm
      refine E19SmallOutside.color_of_small_outside_eq L b hb hsize hlin hcov {T0}
        (Finset.singleton_subset_iff.mpr hT0.1) (fun a ha => (Finset.mem_singleton.mp ha) ▸ hT0_disj_b)
        (fun a₁ h₁ a₂ h₂ hne => absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hne)
        cU hcU_prop hsub3b.1.symm (by omega) ?_
      have hall : Finset.univ.filter (fun c : Fin 5 =>
          ((((LU L b \ {T0}).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card) =
          Finset.univ := by
        ext col; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hle4 : ((((LU L b \ {T0}).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ 4 := by
          fin_cases col
          · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.2.1]; decide)
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            rw [(hcU_val A).1 (Finset.mem_filter.mp hA).2]
          · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.2.2.1]; decide)
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            rw [(hcU_val A).2.1 (Finset.mem_filter.mp hA).2]
          · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.2.2.2]; decide)
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            rw [(hcU_val A).2.2.1 (Finset.mem_filter.mp hA).2]
          · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hPbU]; decide)
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            rw [(hcU_val A).2.2.2.1 (Finset.mem_filter.mp hA).2]
          · have hsub : ((((LU L b \ {T0}).attach.filter (fun A => cU A = 4)).image Subtype.val).biUnion (fun a => a ∩ U)) ⊆
                (Pa ∩ U) ∪ (Pc ∩ U) := Finset.biUnion_subset.mpr fun a ha => by
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
              rcases (hcU_val A).2.2.2.2 (Finset.mem_filter.mp hA).2 with h | h <;> rw [h]
              · exact Finset.subset_union_left
              · exact Finset.subset_union_right
            exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        rw [hu6]; omega
      change (bZero L b).card ≤ (Finset.univ.filter (fun c : Fin 5 =>
          ((((LU L b \ {T0}).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card
      rw [hall, Finset.card_univ, Fintype.card_fin]; omega
    · -- 6-coloring with I₀ = ∅: T0..T3 ↦ 0..3, Pb ↦ 4, {Pa, Pc} ↦ 5! ALL 6 classes have |Ucov| ≤ 4!
      let cU : ↑(LU L b \ ∅) → Fin 6 := fun A =>
        if A.1 = T0 then 0 else if A.1 = T1 then 1 else if A.1 = T2 then 2 else if A.1 = T3 then 3 else if A.1 = Pb then 4 else 5
      have hcU_val : ∀ X : ↑(LU L b \ ∅),
          (cU X = 0 → X.1 = T0) ∧ (cU X = 1 → X.1 = T1) ∧ (cU X = 2 → X.1 = T2) ∧ (cU X = 3 → X.1 = T3) ∧
          (cU X = 4 → X.1 = Pb) ∧ (cU X = 5 → X.1 = Pa ∨ X.1 = Pc) := by
        intro X
        have hX := hS7_P X.1 (hLU_eq ▸ (Finset.mem_sdiff.mp X.2).1)
        dsimp only [cU]
        by_cases h0 : X.1 = T0
        · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · rw [if_neg h0]
          by_cases h1 : X.1 = T1
          · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · rw [if_neg h1]
            by_cases h2 : X.1 = T2
            · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            · rw [if_neg h2]
              by_cases h3 : X.1 = T3
              · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
              · rw [if_neg h3]
                by_cases h4 : X.1 = Pb
                · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide)⟩
                · rw [if_neg h4]
                  have hP : X.1 = Pa ∨ X.1 = Pc := by
                    rcases hX with h | h | h | h | h | h | h
                    · exact (h0 h).elim
                    · exact (h1 h).elim
                    · exact (h2 h).elim
                    · exact (h3 h).elim
                    · exact Or.inl h
                    · exact (h4 h).elim
                    · exact Or.inr h
                  exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hP⟩
      have hcU_prop : ∀ A B : ↑(LU L b \ ∅), A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B := by
        intro A B hne hmeet heq
        have hneV : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
        have hA' := hcU_val A; have hB' := hcU_val B
        match hca : cU A with
        | 0 => exact hneV ((hA'.1 hca).trans (hB'.1 (heq.symm.trans hca)).symm)
        | 1 => exact hneV ((hA'.2.1 hca).trans (hB'.2.1 (heq.symm.trans hca)).symm)
        | 2 => exact hneV ((hA'.2.2.1 hca).trans (hB'.2.2.1 (heq.symm.trans hca)).symm)
        | 3 => exact hneV ((hA'.2.2.2.1 hca).trans (hB'.2.2.2.1 (heq.symm.trans hca)).symm)
        | 4 => exact hneV ((hA'.2.2.2.2.1 hca).trans (hB'.2.2.2.2.1 (heq.symm.trans hca)).symm)
        | 5 =>
          have hAP := hA'.2.2.2.2.2 hca
          have hBP := hB'.2.2.2.2.2 (heq.symm.trans hca)
          rcases hAP with hAP | hAP <;> rcases hBP with hBP | hBP
          all_goals rw [hAP, hBP] at hmeet hneV
          all_goals first
            | exact hneV rfl
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdac
            | exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdac.symm
      have hall4 : ∀ col : Fin 6,
          ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ 4 := by
        intro col; fin_cases col
        · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.1]; decide)
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
          rw [(hcU_val A).1 (Finset.mem_filter.mp hA).2]
        · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.2.1]; decide)
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
          rw [(hcU_val A).2.1 (Finset.mem_filter.mp hA).2]
        · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.2.2.1]; decide)
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
          rw [(hcU_val A).2.2.1 (Finset.mem_filter.mp hA).2]
        · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hT_U.2.2.2]; decide)
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
          rw [(hcU_val A).2.2.2.1 (Finset.mem_filter.mp hA).2]
        · refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun a ha => ?_)).trans (by rw [hPbU]; decide)
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
          rw [(hcU_val A).2.2.2.2.1 (Finset.mem_filter.mp hA).2]
        · have hsub : ((((LU L b \ ∅).attach.filter (fun A => cU A = 5)).image Subtype.val).biUnion (fun a => a ∩ U)) ⊆
              (Pa ∩ U) ∪ (Pc ∩ U) := Finset.biUnion_subset.mpr fun a ha => by
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            rcases (hcU_val A).2.2.2.2.2 (Finset.mem_filter.mp hA).2 with h | h <;> rw [h]
            · exact Finset.subset_union_left
            · exact Finset.subset_union_right
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      rcases hb56 with hb5 | hb6
      · have hb0_le3 : (bZero L b).card ≤ 3 := by omega
        refine E19SmallOutside.color_of_small_outside_plus1 L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
          (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
          cU hcU_prop (by omega) (by omega) ?_ ?_
        · have h6 : Finset.univ.filter (fun col : Fin 6 =>
              ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ U.card - 1) =
              Finset.univ := by
            ext col; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hU6' : U.card = 6 := hu6; have := hall4 col; omega
          change 2 * (bZero L b).card ≤ (Finset.univ.filter (fun col : Fin 6 =>
              ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ U.card - 1)).card
          rw [h6, Finset.card_univ, Fintype.card_fin]; omega
        · have h6 : Finset.univ.filter (fun col : Fin 6 =>
              ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ U.card - 2) =
              Finset.univ := by
            ext col; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hU6' : U.card = 6 := hu6; have := hall4 col; omega
          change (bZero L b).card ≤ (Finset.univ.filter (fun col : Fin 6 =>
              ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card ≤ U.card - 2)).card
          rw [h6, Finset.card_univ, Fintype.card_fin]; omega
      · refine E19SmallOutside.color_of_small_outside_eq L b hb hsize hlin hcov ∅ (Finset.empty_subset _)
          (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Finset.notMem_empty _ h).elim)
          cU hcU_prop hb6.symm (by omega) ?_
        have h6 : Finset.univ.filter (fun col : Fin 6 =>
            ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card) =
            Finset.univ := by
          ext col; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hU6' : U.card = 6 := hu6; have := hall4 col; omega
        change (bZero L b).card ≤ (Finset.univ.filter (fun col : Fin 6 =>
            ((((LU L b \ ∅).attach.filter (fun A => cU A = col)).image Subtype.val).biUnion (fun a => a ∩ U)).card < U.card)).card
        rw [h6, Finset.card_univ, Fintype.card_fin]; omega

end FourTriK4

section MainClassify

open scoped Classical

private lemma equiv_fin6_of_partition {n : Nat} {U A B : Finset (Fin n)} {a b : Nat}
    (ha : A.card = a) (hb : B.card = b) (hdisj : Disjoint A B) (hunion : A ∪ B = U) (hab : a + b = 6) :
    ∃ eU : Fin 6 ≃ { y : Fin n // y ∈ U },
      (∀ i : Fin 6, i.val < a → (eU i).1 ∈ A) ∧
      (∀ i : Fin 6, a ≤ i.val → (eU i).1 ∈ B) := by
  let eA : Fin a ≃ { y : Fin n // y ∈ A } := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, ha])).symm
  let eB : Fin b ≃ { y : Fin n // y ∈ B } := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hb])).symm
  let f : Fin 6 → { y : Fin n // y ∈ U } := fun i =>
    if h : i.val < a then ⟨(eA ⟨i.val, h⟩).1, hunion ▸ Finset.mem_union_left B (eA ⟨i.val, h⟩).2⟩
    else ⟨(eB ⟨i.val - a, by have := i.isLt; omega⟩).1, hunion ▸ Finset.mem_union_right A (eB _).2⟩
  have hf_inj : Function.Injective f := by
    intro i j heq
    dsimp only [f] at heq
    split_ifs at heq with hi hj
    · have hv : (eA ⟨i.val, hi⟩).1 = (eA ⟨j.val, hj⟩).1 := congrArg (fun x : { y : Fin n // y ∈ U } => x.1) heq
      have h1 := eA.injective (Subtype.ext hv)
      have hval : i.val = j.val := congrArg (fun x : Fin a => x.val) h1
      exact Fin.ext hval
    · exfalso; exact Finset.disjoint_left.mp hdisj (eA _).2 ((congrArg (fun x : { y : Fin n // y ∈ U } => x.1) heq) ▸ (eB _).2)
    · exfalso; exact Finset.disjoint_left.mp hdisj (eA _).2 ((congrArg (fun x : { y : Fin n // y ∈ U } => x.1) heq).symm ▸ (eB _).2)
    · have hv : (eB ⟨i.val - a, by have := i.isLt; omega⟩).1 = (eB ⟨j.val - a, by have := j.isLt; omega⟩).1 :=
        congrArg (fun x : { y : Fin n // y ∈ U } => x.1) heq
      have h1 := eB.injective (Subtype.ext hv)
      have hval : i.val - a = j.val - a := congrArg (fun x : Fin b => x.val) h1
      exact Fin.ext (by omega)
  have hcardU : Fintype.card { y : Fin n // y ∈ U } = 6 := by
    rw [Fintype.card_coe, ← hunion, Finset.card_union_of_disjoint hdisj, ha, hb, hab]
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcardU]⟩ |>.2⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_⟩
  · intro i hi; change (f i).1 ∈ A; dsimp only [f]; rw [dif_pos hi]; exact (eA _).2
  · intro i hi; change (f i).1 ∈ B; dsimp only [f]; rw [dif_neg (by omega)]; exact (eB _).2

private lemma equiv_fin6_of_list {n : Nat} {U : Finset (Fin n)} (v0 v1 v2 v3 v4 v5 : Fin n)
    (hmem : v0 ∈ U ∧ v1 ∈ U ∧ v2 ∈ U ∧ v3 ∈ U ∧ v4 ∈ U ∧ v5 ∈ U)
    (hnod : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup)
    (hU6 : U.card = 6) :
    ∃ eU : Fin 6 ≃ { y : Fin n // y ∈ U },
      (eU 0).1 = v0 ∧ (eU 1).1 = v1 ∧ (eU 2).1 = v2 ∧ (eU 3).1 = v3 ∧ (eU 4).1 = v4 ∧ (eU 5).1 = v5 := by
  let f : Fin 6 → { y : Fin n // y ∈ U } := fun i =>
    match i.val with
    | 0 => ⟨v0, hmem.1⟩
    | 1 => ⟨v1, hmem.2.1⟩
    | 2 => ⟨v2, hmem.2.2.1⟩
    | 3 => ⟨v3, hmem.2.2.2.1⟩
    | 4 => ⟨v4, hmem.2.2.2.2.1⟩
    | _ => ⟨v5, hmem.2.2.2.2.2⟩
  have hf_inj : Function.Injective f := by
    intro i j heq
    have hval := congrArg Subtype.val heq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnod
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hval
    all_goals first | rfl | (exfalso; tauto)
  have hcardU : Fintype.card { y : Fin n // y ∈ U } = 6 := by rw [Fintype.card_coe, hU6]
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcardU]⟩ |>.2⟩
  exact ⟨Equiv.ofBijective f hf_bij, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma exists_eU_of_three_triples {n : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hu6 : (Finset.univ \ b).card = 6)
    (Big : Finset (Finset (Fin n)))
    (hBig_sub : Big ⊆ LU L b)
    (hBig3 : ∀ a ∈ Big, (a ∩ (Finset.univ \ b)).card = 3)
    (hdeg2 : ∀ y ∈ Finset.univ \ b, (Big.filter (fun a => y ∈ a)).card ≤ 2)
    (A B C : Finset (Fin n)) (hA : A ∈ Big) (hB : B ∈ Big) (hC : C ∈ Big)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ eU : Fin 6 ≃ { y : Fin n // y ∈ Finset.univ \ b },
      trace eU A = {0, 1, 2} ∧ trace eU B = {0, 3, 4} ∧ trace eU C = {1, 3, 5} := by
  let U := Finset.univ \ b
  have hpair_inter1 : ∀ X ∈ Big, ∀ Y ∈ Big, X ≠ Y → ((X ∩ U) ∩ (Y ∩ U)).card = 1 := by
    intro X hX Y hY hXY
    have hXL : X ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hBig_sub hX)).1).2
    have hYL : Y ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hBig_sub hY)).1).2
    have hle1 : ((X ∩ U) ∩ (Y ∩ U)).card ≤ 1 :=
      (Finset.card_le_card (fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)).trans (hlin X hXL Y hYL hXY)
    by_contra hne1
    have h0 : ((X ∩ U) ∩ (Y ∩ U)).card = 0 := by omega
    have hdisj : Disjoint (X ∩ U) (Y ∩ U) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hunion : (X ∩ U) ∪ (Y ∩ U) = U :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        (by rw [Finset.card_union_of_disjoint hdisj, hBig3 X hX, hBig3 Y hY, hu6])
    -- Find a 3rd triple Z ∈ {A, B, C} \ {X, Y}: then |Z ∩ U| = |Z∩X∩U| + |Z∩Y∩U| ≤ 1 + 1 = 2 < 3!
    have hexZ : ∃ Z ∈ Big, Z ≠ X ∧ Z ≠ Y := by
      by_cases hAX : A = X
      · subst hAX; by_cases hBY : B = Y
        · subst hBY; exact ⟨C, hC, hAC.symm, hBC.symm⟩
        · exact ⟨B, hB, hAB.symm, hBY⟩
      · by_cases hAY : A = Y
        · subst hAY; by_cases hBX : B = X
          · subst hBX; exact ⟨C, hC, hBC.symm, hAC.symm⟩
          · exact ⟨B, hB, hBX, hAB.symm⟩
        · exact ⟨A, hA, hAX, hAY⟩
    obtain ⟨Z, hZ, hZX, hZY⟩ := hexZ
    have hZL : Z ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hBig_sub hZ)).1).2
    have hleX : ((Z ∩ U) ∩ (X ∩ U)).card ≤ 1 :=
      (Finset.card_le_card (fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)).trans (hlin Z hZL X hXL hZX)
    have hleY : ((Z ∩ U) ∩ (Y ∩ U)).card ≤ 1 :=
      (Finset.card_le_card (fun z hz => by
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)).trans (hlin Z hZL Y hYL hZY)
    have hcovZ : Z ∩ U ⊆ ((Z ∩ U) ∩ (X ∩ U)) ∪ ((Z ∩ U) ∩ (Y ∩ U)) := fun z hz => by
      have hzU : z ∈ (X ∩ U) ∪ (Y ∩ U) := hunion.symm ▸ (Finset.mem_inter.mp hz).2
      rcases Finset.mem_union.mp hzU with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h2⟩)
    have hcardZ := (Finset.card_le_card hcovZ).trans (Finset.card_union_le _ _)
    rw [hBig3 Z hZ] at hcardZ; omega
  obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp (hpair_inter1 A hA B hB hAB)
  obtain ⟨v1, hv1⟩ := Finset.card_eq_one.mp (hpair_inter1 A hA C hC hAC)
  obtain ⟨v3, hv3⟩ := Finset.card_eq_one.mp (hpair_inter1 B hB C hC hBC)
  have hv0_mem : v0 ∈ A ∩ U ∧ v0 ∈ B ∩ U := Finset.mem_inter.mp (hv0 ▸ Finset.mem_singleton_self v0)
  have hv1_mem : v1 ∈ A ∩ U ∧ v1 ∈ C ∩ U := Finset.mem_inter.mp (hv1 ▸ Finset.mem_singleton_self v1)
  have hv3_mem : v3 ∈ B ∩ U ∧ v3 ∈ C ∩ U := Finset.mem_inter.mp (hv3 ▸ Finset.mem_singleton_self v3)
  have hnot_all3 : ∀ y ∈ U, ¬ (y ∈ A ∧ y ∈ B ∧ y ∈ C) := by
    intro y hy ⟨hyA, hyB, hyC⟩
    have hsub : ({A, B, C} : Finset _) ⊆ Big.filter (fun a => y ∈ a) := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have h3 : ({A, B, C} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]), Finset.card_pair hBC]
    have := (Finset.card_le_card hsub).trans (hdeg2 y hy); omega
  have hv0C : v0 ∉ C := fun h => hnot_all3 v0 (Finset.mem_inter.mp hv0_mem.1).2
    ⟨(Finset.mem_inter.mp hv0_mem.1).1, (Finset.mem_inter.mp hv0_mem.2).1, h⟩
  have hv1B : v1 ∉ B := fun h => hnot_all3 v1 (Finset.mem_inter.mp hv1_mem.1).2
    ⟨(Finset.mem_inter.mp hv1_mem.1).1, h, (Finset.mem_inter.mp hv1_mem.2).1⟩
  have hv3A : v3 ∉ A := fun h => hnot_all3 v3 (Finset.mem_inter.mp hv3_mem.1).2
    ⟨h, (Finset.mem_inter.mp hv3_mem.1).1, (Finset.mem_inter.mp hv3_mem.2).1⟩
  have hv01 : v0 ≠ v1 := fun h => hv0C (h ▸ (Finset.mem_inter.mp hv1_mem.2).1)
  have hv03 : v0 ≠ v3 := fun h => hv0C (h ▸ (Finset.mem_inter.mp hv3_mem.2).1)
  have hv13 : v1 ≠ v3 := fun h => hv1B (h ▸ (Finset.mem_inter.mp hv3_mem.1).1)
  -- Remaining 3 points: v2 ∈ A∩U \ {v0, v1}, v4 ∈ B∩U \ {v0, v3}, v5 ∈ C∩U \ {v1, v3}
  have hsubA : ({v0, v1} : Finset (Fin n)) ⊆ A ∩ U := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact hv0_mem.1; exact hv1_mem.1
  have hsubB : ({v0, v3} : Finset (Fin n)) ⊆ B ∩ U := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact hv0_mem.2; exact hv3_mem.1
  have hsubC : ({v1, v3} : Finset (Fin n)) ⊆ C ∩ U := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact hv1_mem.2; exact hv3_mem.2
  obtain ⟨v2, hv2⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsubA, hBig3 A hA, Finset.card_pair hv01] : ((A ∩ U) \ {v0, v1}).card = 1)
  obtain ⟨v4, hv4⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsubB, hBig3 B hB, Finset.card_pair hv03] : ((B ∩ U) \ {v0, v3}).card = 1)
  obtain ⟨v5, hv5⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsubC, hBig3 C hC, Finset.card_pair hv13] : ((C ∩ U) \ {v1, v3}).card = 1)
  have hv2m := Finset.mem_sdiff.mp (hv2 ▸ Finset.mem_singleton_self v2)
  have hv4m := Finset.mem_sdiff.mp (hv4 ▸ Finset.mem_singleton_self v4)
  have hv5m := Finset.mem_sdiff.mp (hv5 ▸ Finset.mem_singleton_self v5)
  have hv2_notB : v2 ∉ B ∩ U := fun h => by
    have : v2 ∈ ({v0} : Finset (Fin n)) := hv0 ▸ Finset.mem_inter.mpr ⟨hv2m.1, h⟩
    exact hv2m.2 (by simp [Finset.mem_singleton.mp this])
  have hv2_notC : v2 ∉ C ∩ U := fun h => by
    have : v2 ∈ ({v1} : Finset (Fin n)) := hv1 ▸ Finset.mem_inter.mpr ⟨hv2m.1, h⟩
    exact hv2m.2 (by simp [Finset.mem_singleton.mp this])
  have hv4_notA : v4 ∉ A ∩ U := fun h => by
    have : v4 ∈ ({v0} : Finset (Fin n)) := hv0 ▸ Finset.mem_inter.mpr ⟨h, hv4m.1⟩
    exact hv4m.2 (by simp [Finset.mem_singleton.mp this])
  have hv4_notC : v4 ∉ C ∩ U := fun h => by
    have : v4 ∈ ({v3} : Finset (Fin n)) := hv3 ▸ Finset.mem_inter.mpr ⟨hv4m.1, h⟩
    exact hv4m.2 (by simp [Finset.mem_singleton.mp this])
  have hv5_notA : v5 ∉ A ∩ U := fun h => by
    have : v5 ∈ ({v1} : Finset (Fin n)) := hv1 ▸ Finset.mem_inter.mpr ⟨h, hv5m.1⟩
    exact hv5m.2 (by simp [Finset.mem_singleton.mp this])
  have hv5_notB : v5 ∉ B ∩ U := fun h => by
    have : v5 ∈ ({v3} : Finset (Fin n)) := hv3 ▸ Finset.mem_inter.mpr ⟨h, hv5m.1⟩
    exact hv5m.2 (by simp [Finset.mem_singleton.mp this])
  have hnod : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hv01, fun h => hv2m.2 (by simp [h]), hv03, fun h => hv4m.2 (by simp [h]), fun h => hv5_notA (h ▸ hv0_mem.1)⟩,
      ⟨fun h => hv2m.2 (by simp [h]), hv13, fun h => hv4_notA (h ▸ hv1_mem.1), fun h => hv5m.2 (by simp [h])⟩,
      ⟨fun h => hv2_notB (h ▸ hv3_mem.1), fun h => hv4_notA (h ▸ hv2m.1), fun h => hv5_notA (h ▸ hv2m.1)⟩,
      ⟨fun h => hv4m.2 (by simp [h]), fun h => hv5m.2 (by simp [h])⟩,
      fun h => hv4_notC (h.symm ▸ hv5m.1)⟩
  obtain ⟨eU, he0, he1, he2, he3, he4, he5⟩ := equiv_fin6_of_list v0 v1 v2 v3 v4 v5
    ⟨(Finset.mem_inter.mp hv0_mem.1).2, (Finset.mem_inter.mp hv1_mem.1).2, (Finset.mem_inter.mp hv2m.1).2,
     (Finset.mem_inter.mp hv3_mem.1).2, (Finset.mem_inter.mp hv4m.1).2, (Finset.mem_inter.mp hv5m.1).2⟩ hnod hu6
  refine ⟨eU, ?_, ?_, ?_⟩
  · ext i; simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · change (eU 0).1 ∈ A ↔ _; rw [he0]; exact iff_of_true (Finset.mem_inter.mp hv0_mem.1).1 (by decide)
    · change (eU 1).1 ∈ A ↔ _; rw [he1]; exact iff_of_true (Finset.mem_inter.mp hv1_mem.1).1 (by decide)
    · change (eU 2).1 ∈ A ↔ _; rw [he2]; exact iff_of_true (Finset.mem_inter.mp hv2m.1).1 (by decide)
    · change (eU 3).1 ∈ A ↔ _; rw [he3]; exact iff_of_false hv3A (by decide)
    · change (eU 4).1 ∈ A ↔ _; rw [he4]; exact iff_of_false (fun h => hv4_notA (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv4m.1).2⟩)) (by decide)
    · change (eU 5).1 ∈ A ↔ _; rw [he5]; exact iff_of_false (fun h => hv5_notA (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv5m.1).2⟩)) (by decide)
  · ext i; simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · change (eU 0).1 ∈ B ↔ _; rw [he0]; exact iff_of_true (Finset.mem_inter.mp hv0_mem.2).1 (by decide)
    · change (eU 1).1 ∈ B ↔ _; rw [he1]; exact iff_of_false hv1B (by decide)
    · change (eU 2).1 ∈ B ↔ _; rw [he2]; exact iff_of_false (fun h => hv2_notB (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv2m.1).2⟩)) (by decide)
    · change (eU 3).1 ∈ B ↔ _; rw [he3]; exact iff_of_true (Finset.mem_inter.mp hv3_mem.1).1 (by decide)
    · change (eU 4).1 ∈ B ↔ _; rw [he4]; exact iff_of_true (Finset.mem_inter.mp hv4m.1).1 (by decide)
    · change (eU 5).1 ∈ B ↔ _; rw [he5]; exact iff_of_false (fun h => hv5_notB (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv5m.1).2⟩)) (by decide)
  · ext i; simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · change (eU 0).1 ∈ C ↔ _; rw [he0]; exact iff_of_false hv0C (by decide)
    · change (eU 1).1 ∈ C ↔ _; rw [he1]; exact iff_of_true (Finset.mem_inter.mp hv1_mem.2).1 (by decide)
    · change (eU 2).1 ∈ C ↔ _; rw [he2]; exact iff_of_false (fun h => hv2_notC (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv2m.1).2⟩)) (by decide)
    · change (eU 3).1 ∈ C ↔ _; rw [he3]; exact iff_of_true (Finset.mem_inter.mp hv3_mem.2).1 (by decide)
    · change (eU 4).1 ∈ C ↔ _; rw [he4]; exact iff_of_false (fun h => hv4_notC (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv4m.1).2⟩)) (by decide)
    · change (eU 5).1 ∈ C ↔ _; rw [he5]; exact iff_of_true (Finset.mem_inter.mp hv5m.1).1 (by decide)

set_option maxHeartbeats 800000 in
theorem solve_u6 {n : Nat}
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hmax : ∀ a ∈ L, a.card ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hu6 : (Finset.univ \ b).card = 6)
    (hb56 : b.card = 5 ∨ b.card = 6) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U := Finset.univ \ b
  by_cases hM6 : ∃ a ∈ LU L b, (a ∩ U).card = 6
  · exact color_u6_M6 L b hb hsize hlin hcov hu6 (by omega) hM6
  by_cases hM5 : ∃ a ∈ LU L b, (a ∩ U).card = 5
  · exact color_u6_M5 L b hb hmax hsize hlin hcov hu6 hb56 hM5
  have hle4 : ∀ a ∈ LU L b, (a ∩ U).card ≤ 4 := by
    intro a ha
    have hle6 : (a ∩ U).card ≤ 6 := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hu6)
    by_contra hgt4
    have h56 : (a ∩ U).card = 5 ∨ (a ∩ U).card = 6 := by omega
    rcases h56 with h5 | h6
    · exact hM5 ⟨a, ha, h5⟩
    · exact hM6 ⟨a, ha, h6⟩
  let Big : Finset (Finset (Fin n)) := (LU L b).filter (fun a => 3 ≤ (a ∩ U).card)
  -- Case M = 4: unique 4-block Q (sp = 0 if a 3-block also exists, else sp = 2)
  by_cases hM4 : ∃ Q ∈ LU L b, (Q ∩ U).card = 4
  · obtain ⟨Q, hQLU, hQ4⟩ := hM4
    have hQL : Q ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hQLU).1).2
    have hR2 : (U \ (Q ∩ U)).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hu6, hQ4]
    obtain ⟨eU0, heQ, heR⟩ := equiv_fin6_of_partition hQ4 hR2 Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset Finset.inter_subset_right) rfl
    have htrQ0 : trace eU0 Q = {0, 1, 2, 3} := by
      ext i; simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i
      · exact iff_of_true (Finset.mem_inter.mp (heQ 0 (by decide))).1 (by decide)
      · exact iff_of_true (Finset.mem_inter.mp (heQ 1 (by decide))).1 (by decide)
      · exact iff_of_true (Finset.mem_inter.mp (heQ 2 (by decide))).1 (by decide)
      · exact iff_of_true (Finset.mem_inter.mp (heQ 3 (by decide))).1 (by decide)
      · exact iff_of_false (fun h => (Finset.mem_sdiff.mp (heR 4 (by decide))).2 (Finset.mem_inter.mpr ⟨h, (eU0 4).2⟩)) (by decide)
      · exact iff_of_false (fun h => (Finset.mem_sdiff.mp (heR 5 (by decide))).2 (Finset.mem_inter.mpr ⟨h, (eU0 5).2⟩)) (by decide)
    -- Any other big block T ∈ Big \ {Q} must meet Q∩U in ≤ 1 point and U\(Q∩U) (size 2) in 2 points!
    have hother_T : ∀ T ∈ Big, T ≠ Q → ∃ u : Fin 6, u.val < 4 ∧ trace eU0 T = {u, 4, 5} := by
      intro T hT hTQ
      obtain ⟨hTLU, hT3⟩ := Finset.mem_filter.mp hT
      have hTL : T ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hTLU).1).2
      have hle1 : (trace eU0 T ∩ {0, 1, 2, 3}).card ≤ 1 := by
        have hsub : (trace eU0 T ∩ {0, 1, 2, 3}).image (fun i => (eU0 i).1) ⊆ T ∩ Q := by
          intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hiT, hiQ⟩ := Finset.mem_inter.mp hi
          have hiQ' : i ∈ trace eU0 Q := htrQ0.symm ▸ hiQ
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hiT).2, (Finset.mem_filter.mp hiQ').2⟩
        have hinj : Function.Injective (fun i : Fin 6 => (eU0 i).1) := fun i j h => eU0.injective (Subtype.ext h)
        rw [← Finset.card_image_of_injective _ hinj]
        exact (Finset.card_le_card hsub).trans (hlin T hTL Q hQL hTQ)
      have hdiff_sub : trace eU0 T \ {0, 1, 2, 3} ⊆ {4, 5} := fun i hi => by
        have hni := (Finset.mem_sdiff.mp hi).2; fin_cases i <;> simp_all
      have hpart := Finset.card_sdiff_add_card_inter (trace eU0 T) {0, 1, 2, 3}
      have hcardT : 3 ≤ (trace eU0 T).card := by rw [trace_card eU0]; exact hT3
      have hdiff_le2 : (trace eU0 T \ {0, 1, 2, 3}).card ≤ 2 := by
        have := Finset.card_le_card hdiff_sub
        rw [show ({4, 5} : Finset (Fin 6)).card = 2 by decide] at this
        exact this
      have hdiff_eq : trace eU0 T \ {0, 1, 2, 3} = {4, 5} :=
        Finset.eq_of_subset_of_card_le hdiff_sub (by rw [show ({4, 5} : Finset (Fin 6)).card = 2 by decide]; omega)
      obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp (by omega : (trace eU0 T ∩ {0, 1, 2, 3}).card = 1)
      have hu4 : u.val < 4 := by
        have hm : u ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide
      refine ⟨u, hu4, ?_⟩
      ext i
      have hunion : i ∈ trace eU0 T ↔ i ∈ trace eU0 T ∩ {0, 1, 2, 3} ∨ i ∈ trace eU0 T \ {0, 1, 2, 3} := by
        simp only [Finset.mem_inter, Finset.mem_sdiff]; by_cases hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) <;> tauto
      rw [hunion, huEq, hdiff_eq]; simp
    by_cases hexT : ∃ T ∈ Big, T ≠ Q
    · obtain ⟨T, hT, hTQ⟩ := hexT
      obtain ⟨u, hu4, htrT0⟩ := hother_T T hT hTQ
      let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 u
      let eU : Fin 6 ≃ { y : Fin n // y ∈ U } := σ.trans eU0
      have htr_map : ∀ a : Finset (Fin n), trace eU a = (trace eU0 a).image σ := by
        intro a; ext i; simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨σ i, hi, by simp [σ]⟩
        · rintro ⟨j, hj, rfl⟩; simp [eU, σ, hj]
      have htrQ : trace eU Q = decode6 15 := by
        rw [htr_map, htrQ0]; fin_cases u <;> simp [σ] at hu4 ⊢ <;> decide
      have htrT : trace eU T = decode6 49 := by
        rw [htr_map, htrT0]; fin_cases u <;> simp [σ] at hu4 ⊢ <;> decide
      have huniqT : ∀ a ∈ Big, a = Q ∨ a = T := by
        intro a ha
        by_cases haQ : a = Q
        · exact Or.inl haQ
        · right; by_contra haT
          obtain ⟨_, _, htra⟩ := hother_T a ha haQ
          have h4a : (eU0 4).1 ∈ a := (Finset.mem_filter.mp (show (4 : Fin 6) ∈ trace eU0 a by rw [htra]; simp)).2
          have h5a : (eU0 5).1 ∈ a := (Finset.mem_filter.mp (show (5 : Fin 6) ∈ trace eU0 a by rw [htra]; simp)).2
          have h4T : (eU0 4).1 ∈ T := (Finset.mem_filter.mp (show (4 : Fin 6) ∈ trace eU0 T by rw [htrT0]; simp)).2
          have h5T : (eU0 5).1 ∈ T := (Finset.mem_filter.mp (show (5 : Fin 6) ∈ trace eU0 T by rw [htrT0]; simp)).2
          have hne45 : (eU0 4).1 ≠ (eU0 5).1 := fun h => by have := eU0.injective (Subtype.ext h); cases this
          have hs : ({(eU0 4).1, (eU0 5).1} : Finset (Fin n)) ⊆ a ∩ T := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
          have h2 := (Finset.card_pair hne45).symm ▸ Finset.card_le_card hs
          have := hlin a (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
            T (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2 haT; omega
      obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 0) (by decide) eU
        (fun bm hbm => by
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false] at hbm
          rcases hbm with rfl | rfl
          · exact ⟨Q, hQLU, htrQ⟩
          · exact ⟨T, (Finset.mem_filter.mp hT).1, htrT⟩)
        (fun a haLU ha3 => by
          have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU]; exact ha3⟩
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false]
          rcases huniqT a haB with rfl | rfl
          · left; rw [htrQ]; exact encode6_decode6 (by decide)
          · right; rw [htrT]; exact encode6_decode6 (by decide))
      exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 0) (by decide) eU lineOf hm
    · -- No other big block -> sp = 2 (`1quad`)!
      push Not at hexT
      have htrQ15 : trace eU0 Q = decode6 15 := by rw [htrQ0]; decide
      obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 2) (by decide) eU0
        (fun bm hbm => by
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false] at hbm
          subst hbm; exact ⟨Q, hQLU, htrQ15⟩)
        (fun a haLU ha3 => by
          have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU0]; exact ha3⟩
          have haQ : a = Q := hexT a haB
          subst haQ
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false]
          rw [htrQ15]; exact encode6_decode6 (by decide))
      exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 2) (by decide) eU0 lineOf hm
  · -- M ≤ 3: every block in Big has |a ∩ U| = 3!
    have hBig3 : ∀ a ∈ Big, (a ∩ U).card = 3 := by
      intro a ha
      obtain ⟨haLU, ha3⟩ := Finset.mem_filter.mp ha
      have ha4 := hle4 a haLU
      by_contra hne3
      exact hM4 ⟨a, haLU, by omega⟩
    have hdeg2 : ∀ y ∈ U, (Big.filter (fun a => y ∈ a)).card ≤ 2 := by
      intro y hyU
      let Sy := Big.filter (fun a => y ∈ a)
      have hdisj : (Sy : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U).erase y) := by
        intro a₁ h₁ a₂ h₂ hne
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨hzy, hz1'⟩ := Finset.mem_erase.mp hz1
        obtain ⟨_, hz2'⟩ := Finset.mem_erase.mp hz2
        obtain ⟨ha1B, hya1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        obtain ⟨ha2B, hya2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        have ha1L : a₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1B).1).1).2
        have ha2L : a₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2B).1).1).2
        have hs : ({y, z} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hya1, hya2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1').1, (Finset.mem_inter.mp hz2').1⟩
        have h2 := (Finset.card_pair hzy.symm).symm ▸ Finset.card_le_card hs
        have := hlin a₁ ha1L a₂ ha2L hne; omega
      have hsub : Sy.biUnion (fun a => (a ∩ U).erase y) ⊆ U.erase y :=
        Finset.biUnion_subset.mpr fun _ _ => Finset.erase_subset_erase y Finset.inter_subset_right
      have hcard_le : (Sy.biUnion (fun a => (a ∩ U).erase y)).card ≤ 5 := by
        calc (Sy.biUnion (fun a => (a ∩ U).erase y)).card ≤ (U.erase y).card := Finset.card_le_card hsub
          _ = 5 := by rw [Finset.card_erase_of_mem hyU, hu6]
      rw [Finset.card_biUnion hdisj] at hcard_le
      have h2s : ∑ a ∈ Sy, ((a ∩ U).erase y).card = 2 * Sy.card := by
        rw [Finset.sum_congr rfl (g := fun _ => 2) (fun a ha => by
          obtain ⟨haB, hya⟩ := Finset.mem_filter.mp ha
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hyU⟩), hBig3 a haB]),
          Finset.sum_const, smul_eq_mul, mul_comm]
      change Sy.card ≤ 2
      omega
    have hBig_le4 : Big.card ≤ 4 := by
      have hdc : ∑ y ∈ U, (Big.filter (fun a => y ∈ a)).card = 3 * Big.card := by
        calc ∑ y ∈ U, (Big.filter (fun a => y ∈ a)).card
            = ∑ y ∈ U, ∑ a ∈ Big, (if y ∈ a then 1 else 0) :=
                Finset.sum_congr rfl fun y _ => by rw [Finset.sum_boole, Nat.cast_id]
          _ = ∑ a ∈ Big, ∑ y ∈ U, (if y ∈ a then 1 else 0) := Finset.sum_comm
          _ = ∑ a ∈ Big, (a ∩ U).card := Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [Finset.mem_inter, and_comm]
          _ = 3 * Big.card := by
                rw [Finset.sum_congr rfl (g := fun _ => 3) hBig3, Finset.sum_const, smul_eq_mul, mul_comm]
      have hle12 : ∑ y ∈ U, (Big.filter (fun a => y ∈ a)).card ≤ 12 := by
        calc ∑ y ∈ U, (Big.filter (fun a => y ∈ a)).card ≤ ∑ _y ∈ U, 2 := Finset.sum_le_sum hdeg2
          _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hu6]
      omega
    have hBig_cases : Big.card = 0 ∨ Big.card = 1 ∨ Big.card = 2 ∨ Big.card = 3 ∨ Big.card = 4 := by omega
    rcases hBig_cases with hc0 | hc1 | hc2 | hc3 | hc4
    · -- Big.card = 0 -> sp = 6 (K6)
      let eU : Fin 6 ≃ { y : Fin n // y ∈ U } := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hu6)).symm
      obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 6) (by decide) eU
        (fun bm hbm => by simp [bigBlocks] at hbm)
        (fun a haLU ha3 => by
          have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU]; exact ha3⟩
          have := Finset.card_pos.mpr ⟨a, haB⟩; omega)
      exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 6) (by decide) eU lineOf hm
    · -- Big.card = 1 -> sp = 5 (1tri)
      obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp hc1
      have hAB : A ∈ Big := hAeq.symm ▸ Finset.mem_singleton_self A
      have hA3 : (A ∩ U).card = 3 := hBig3 A hAB
      have hR3 : (U \ (A ∩ U)).card = 3 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hu6, hA3]
      obtain ⟨eU, heA, heR⟩ := equiv_fin6_of_partition hA3 hR3 Finset.disjoint_sdiff
        (Finset.union_sdiff_of_subset Finset.inter_subset_right) rfl
      have htrA : trace eU A = decode6 7 := by
        ext i; simp only [trace, decode6, Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases i
        · exact iff_of_true (Finset.mem_inter.mp (heA 0 (by decide))).1 (by decide)
        · exact iff_of_true (Finset.mem_inter.mp (heA 1 (by decide))).1 (by decide)
        · exact iff_of_true (Finset.mem_inter.mp (heA 2 (by decide))).1 (by decide)
        · exact iff_of_false (fun h => (Finset.mem_sdiff.mp (heR 3 (by decide))).2 (Finset.mem_inter.mpr ⟨h, (eU 3).2⟩)) (by decide)
        · exact iff_of_false (fun h => (Finset.mem_sdiff.mp (heR 4 (by decide))).2 (Finset.mem_inter.mpr ⟨h, (eU 4).2⟩)) (by decide)
        · exact iff_of_false (fun h => (Finset.mem_sdiff.mp (heR 5 (by decide))).2 (Finset.mem_inter.mpr ⟨h, (eU 5).2⟩)) (by decide)
      obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 5) (by decide) eU
        (fun bm hbm => by
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false] at hbm
          subst hbm; exact ⟨A, (Finset.mem_filter.mp hAB).1, htrA⟩)
        (fun a haLU ha3 => by
          have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU]; exact ha3⟩
          have haA : a = A := Finset.mem_singleton.mp (hAeq ▸ haB)
          subst haA; simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false]
          rw [htrA]; exact encode6_decode6 (by decide))
      exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 5) (by decide) eU lineOf hm
    · -- Big.card = 2 -> sp = 3 (2intTri) or sp = 4 (2disjTri)
      obtain ⟨A, B, hABne, hABeq⟩ := Finset.card_eq_two.mp hc2
      have hAB : A ∈ Big := hABeq.symm ▸ by simp
      have hBB : B ∈ Big := hABeq.symm ▸ by simp
      have hA3 : (A ∩ U).card = 3 := hBig3 A hAB
      have hB3 : (B ∩ U).card = 3 := hBig3 B hBB
      have hAL : A ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hAB).1).1).2
      have hBL : B ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hBB).1).1).2
      have hle1 : ((A ∩ U) ∩ (B ∩ U)).card ≤ 1 :=
        (Finset.card_le_card (fun z hz => by
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)).trans (hlin A hAL B hBL hABne)
      by_cases hi1 : ((A ∩ U) ∩ (B ∩ U)).card = 1
      · -- 2intTri -> sp = 3
        obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hi1
        have hv0m : v0 ∈ A ∩ U ∧ v0 ∈ B ∩ U := Finset.mem_inter.mp (hv0 ▸ Finset.mem_singleton_self v0)
        obtain ⟨v1, v2, hv12, hArest⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hv0m.1, hA3] : ((A ∩ U).erase v0).card = 2)
        obtain ⟨v3, v4, hv34, hBrest⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hv0m.2, hB3] : ((B ∩ U).erase v0).card = 2)
        have h1m := Finset.mem_erase.mp (hArest.symm ▸ Finset.mem_insert_self v1 {v2})
        have h2m := Finset.mem_erase.mp (hArest.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
        have h3m := Finset.mem_erase.mp (hBrest.symm ▸ Finset.mem_insert_self v3 {v4})
        have h4m := Finset.mem_erase.mp (hBrest.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v4))
        have hdisj_AB : ∀ x ∈ ({v1, v2} : Finset (Fin n)), x ∉ B ∩ U := fun x hx hB' => by
          have hxA := Finset.mem_erase.mp (hArest ▸ hx)
          have : x ∈ ({v0} : Finset (Fin n)) := hv0 ▸ Finset.mem_inter.mpr ⟨hxA.2, hB'⟩
          exact hxA.1 (Finset.mem_singleton.mp this)
        have hdisj_BA : ∀ x ∈ ({v3, v4} : Finset (Fin n)), x ∉ A ∩ U := fun x hx hA' => by
          have hxB := Finset.mem_erase.mp (hBrest ▸ hx)
          have : x ∈ ({v0} : Finset (Fin n)) := hv0 ▸ Finset.mem_inter.mpr ⟨hA', hxB.2⟩
          exact hxB.1 (Finset.mem_singleton.mp this)
        let S5 : Finset (Fin n) := {v0, v1, v2, v3, v4}
        have hS5_sub : S5 ⊆ U := by
          intro z hz; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact (Finset.mem_inter.mp hv0m.1).2
          · exact (Finset.mem_inter.mp h1m.2).2
          · exact (Finset.mem_inter.mp h2m.2).2
          · exact (Finset.mem_inter.mp h3m.2).2
          · exact (Finset.mem_inter.mp h4m.2).2
        have hS5_card : S5.card = 5 := by
          dsimp only [S5]
          rw [Finset.card_insert_of_notMem (by simp [h1m.1.symm, h2m.1.symm, h3m.1.symm, h4m.1.symm]),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv12, fun h => hdisj_AB v1 (by simp) (h ▸ h3m.2), fun h => hdisj_AB v1 (by simp) (h ▸ h4m.2)⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hdisj_AB v2 (by simp) (h ▸ h3m.2), fun h => hdisj_AB v2 (by simp) (h ▸ h4m.2)⟩),
            Finset.card_pair hv34]
        obtain ⟨v5, hv5⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hS5_sub, hu6, hS5_card] : (U \ S5).card = 1)
        have hv5m := Finset.mem_sdiff.mp (hv5 ▸ Finset.mem_singleton_self v5)
        have hv5_notA : v5 ∉ A ∩ U := fun h => by
          by_cases h0 : v5 = v0
          · exact hv5m.2 (by simp [S5, h0])
          · have : v5 ∈ ({v1, v2} : Finset (Fin n)) := hArest.symm ▸ Finset.mem_erase.mpr ⟨h0, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> exact hv5m.2 (by simp [S5])
        have hv5_notB : v5 ∉ B ∩ U := fun h => by
          by_cases h0 : v5 = v0
          · exact hv5m.2 (by simp [S5, h0])
          · have : v5 ∈ ({v3, v4} : Finset (Fin n)) := hBrest.symm ▸ Finset.mem_erase.mpr ⟨h0, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> exact hv5m.2 (by simp [S5])
        have hnod : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨h1m.1.symm, h2m.1.symm, h3m.1.symm, h4m.1.symm, fun h => hv5m.2 (by simp [S5, ← h])⟩,
            ⟨hv12, fun h => hdisj_AB v1 (by simp) (h ▸ h3m.2), fun h => hdisj_AB v1 (by simp) (h ▸ h4m.2), fun h => hv5m.2 (by simp [S5, ← h])⟩,
            ⟨fun h => hdisj_AB v2 (by simp) (h ▸ h3m.2), fun h => hdisj_AB v2 (by simp) (h ▸ h4m.2), fun h => hv5m.2 (by simp [S5, ← h])⟩,
            ⟨hv34, fun h => hv5m.2 (by simp [S5, ← h])⟩,
            fun h => hv5m.2 (by simp [S5, ← h])⟩
        obtain ⟨eU, he0, he1, he2, he3, he4, he5⟩ := equiv_fin6_of_list v0 v1 v2 v3 v4 v5
          ⟨(Finset.mem_inter.mp hv0m.1).2, (Finset.mem_inter.mp h1m.2).2, (Finset.mem_inter.mp h2m.2).2,
           (Finset.mem_inter.mp h3m.2).2, (Finset.mem_inter.mp h4m.2).2, hv5m.1⟩ hnod hu6
        have htrA : trace eU A = decode6 7 := by
          ext i; simp only [trace, decode6, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases i
          · change (eU 0).1 ∈ A ↔ _; rw [he0]; exact iff_of_true (Finset.mem_inter.mp hv0m.1).1 (by decide)
          · change (eU 1).1 ∈ A ↔ _; rw [he1]; exact iff_of_true (Finset.mem_inter.mp h1m.2).1 (by decide)
          · change (eU 2).1 ∈ A ↔ _; rw [he2]; exact iff_of_true (Finset.mem_inter.mp h2m.2).1 (by decide)
          · change (eU 3).1 ∈ A ↔ _; rw [he3]; exact iff_of_false (fun h => hdisj_BA v3 (by simp) (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp h3m.2).2⟩)) (by decide)
          · change (eU 4).1 ∈ A ↔ _; rw [he4]; exact iff_of_false (fun h => hdisj_BA v4 (by simp) (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp h4m.2).2⟩)) (by decide)
          · change (eU 5).1 ∈ A ↔ _; rw [he5]; exact iff_of_false (fun h => hv5_notA (Finset.mem_inter.mpr ⟨h, hv5m.1⟩)) (by decide)
        have htrB : trace eU B = decode6 25 := by
          ext i; simp only [trace, decode6, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases i
          · change (eU 0).1 ∈ B ↔ _; rw [he0]; exact iff_of_true (Finset.mem_inter.mp hv0m.2).1 (by decide)
          · change (eU 1).1 ∈ B ↔ _; rw [he1]; exact iff_of_false (fun h => hdisj_AB v1 (by simp) (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp h1m.2).2⟩)) (by decide)
          · change (eU 2).1 ∈ B ↔ _; rw [he2]; exact iff_of_false (fun h => hdisj_AB v2 (by simp) (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp h2m.2).2⟩)) (by decide)
          · change (eU 3).1 ∈ B ↔ _; rw [he3]; exact iff_of_true (Finset.mem_inter.mp h3m.2).1 (by decide)
          · change (eU 4).1 ∈ B ↔ _; rw [he4]; exact iff_of_true (Finset.mem_inter.mp h4m.2).1 (by decide)
          · change (eU 5).1 ∈ B ↔ _; rw [he5]; exact iff_of_false (fun h => hv5_notB (Finset.mem_inter.mpr ⟨h, hv5m.1⟩)) (by decide)
        obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 3) (by decide) eU
          (fun bm hbm => by
            simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false] at hbm
            rcases hbm with rfl | rfl
            · exact ⟨A, (Finset.mem_filter.mp hAB).1, htrA⟩
            · exact ⟨B, (Finset.mem_filter.mp hBB).1, htrB⟩)
          (fun a haLU ha3 => by
            have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU]; exact ha3⟩
            rw [hABeq, Finset.mem_insert, Finset.mem_singleton] at haB
            simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false]
            rcases haB with rfl | rfl
            · left; rw [htrA]; exact encode6_decode6 (by decide)
            · right; rw [htrB]; exact encode6_decode6 (by decide))
        exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 3) (by decide) eU lineOf hm
      · -- 2disjTri -> sp = 4
        have hi0 : ((A ∩ U) ∩ (B ∩ U)).card = 0 := by omega
        have hdisj : Disjoint (A ∩ U) (B ∩ U) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi0)
        have hunion : (A ∩ U) ∪ (B ∩ U) = U :=
          Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
            (by rw [Finset.card_union_of_disjoint hdisj, hA3, hB3, hu6])
        obtain ⟨eU, heA, heB⟩ := equiv_fin6_of_partition hA3 hB3 hdisj hunion rfl
        have htrA : trace eU A = decode6 7 := by
          ext i; simp only [trace, decode6, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases i
          · exact iff_of_true (Finset.mem_inter.mp (heA 0 (by decide))).1 (by decide)
          · exact iff_of_true (Finset.mem_inter.mp (heA 1 (by decide))).1 (by decide)
          · exact iff_of_true (Finset.mem_inter.mp (heA 2 (by decide))).1 (by decide)
          · exact iff_of_false (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_inter.mpr ⟨h, (eU 3).2⟩) (heB 3 (by decide))) (by decide)
          · exact iff_of_false (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_inter.mpr ⟨h, (eU 4).2⟩) (heB 4 (by decide))) (by decide)
          · exact iff_of_false (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_inter.mpr ⟨h, (eU 5).2⟩) (heB 5 (by decide))) (by decide)
        have htrB : trace eU B = decode6 56 := by
          ext i; simp only [trace, decode6, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases i
          · exact iff_of_false (fun h => Finset.disjoint_left.mp hdisj (heA 0 (by decide)) (Finset.mem_inter.mpr ⟨h, (eU 0).2⟩)) (by decide)
          · exact iff_of_false (fun h => Finset.disjoint_left.mp hdisj (heA 1 (by decide)) (Finset.mem_inter.mpr ⟨h, (eU 1).2⟩)) (by decide)
          · exact iff_of_false (fun h => Finset.disjoint_left.mp hdisj (heA 2 (by decide)) (Finset.mem_inter.mpr ⟨h, (eU 2).2⟩)) (by decide)
          · exact iff_of_true (Finset.mem_inter.mp (heB 3 (by decide))).1 (by decide)
          · exact iff_of_true (Finset.mem_inter.mp (heB 4 (by decide))).1 (by decide)
          · exact iff_of_true (Finset.mem_inter.mp (heB 5 (by decide))).1 (by decide)
        obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 4) (by decide) eU
          (fun bm hbm => by
            simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false] at hbm
            rcases hbm with rfl | rfl
            · exact ⟨A, (Finset.mem_filter.mp hAB).1, htrA⟩
            · exact ⟨B, (Finset.mem_filter.mp hBB).1, htrB⟩)
          (fun a haLU ha3 => by
            have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU]; exact ha3⟩
            rw [hABeq, Finset.mem_insert, Finset.mem_singleton] at haB
            simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false]
            rcases haB with rfl | rfl
            · left; rw [htrA]; exact encode6_decode6 (by decide)
            · right; rw [htrB]; exact encode6_decode6 (by decide))
        exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 4) (by decide) eU lineOf hm
    · -- Big.card = 3 -> sp = 1 (3tri)
      obtain ⟨A, B, C, hAB, hAC, hBC, hABCeq⟩ := Finset.card_eq_three.mp hc3
      have hAm : A ∈ Big := hABCeq.symm ▸ by simp
      have hBm : B ∈ Big := hABCeq.symm ▸ by simp
      have hCm : C ∈ Big := hABCeq.symm ▸ by simp
      obtain ⟨eU, htrA, htrB, htrC⟩ := exists_eU_of_three_triples L b hlin hu6 Big (Finset.filter_subset _ _)
        hBig3 hdeg2 A B C hAm hBm hCm hAB hAC hBC
      have htrA' : trace eU A = decode6 7 := by rw [htrA]; decide
      have htrB' : trace eU B = decode6 25 := by rw [htrB]; decide
      have htrC' : trace eU C = decode6 42 := by rw [htrC]; decide
      obtain ⟨lineOf, hm⟩ := matches_of_bigBlocks L b hlin hcov (sp := 1) (by decide) eU
        (fun bm hbm => by
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false] at hbm
          rcases hbm with rfl | rfl | rfl
          · exact ⟨A, (Finset.mem_filter.mp hAm).1, htrA'⟩
          · exact ⟨B, (Finset.mem_filter.mp hBm).1, htrB'⟩
          · exact ⟨C, (Finset.mem_filter.mp hCm).1, htrC'⟩)
        (fun a haLU ha3 => by
          have haB : a ∈ Big := Finset.mem_filter.mpr ⟨haLU, by rw [← trace_card eU]; exact ha3⟩
          rw [hABCeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at haB
          simp only [bigBlocks, List.mem_cons, List.not_mem_nil, or_false]
          rcases haB with rfl | rfl | rfl
          · left; rw [htrA']; exact encode6_decode6 (by decide)
          · right; left; rw [htrB']; exact encode6_decode6 (by decide)
          · right; right; rw [htrC']; exact encode6_decode6 (by decide))
      exact color_of_matched_space L b hb hsize hlin hcov hu6 hb56 (sp := 1) (by decide) eU lineOf hm
    · -- Big.card = 4 -> 4triK4!
      obtain ⟨D, hDmem⟩ := Finset.card_pos.mp (by omega : 0 < Big.card)
      obtain ⟨A, B, C, hAB, hAC, hBC, h3eq⟩ := Finset.card_eq_three.mp
        (by rw [Finset.card_erase_of_mem hDmem, hc4] : (Big.erase D).card = 3)
      have hAer : A ∈ Big.erase D := by rw [h3eq]; simp
      have hBer : B ∈ Big.erase D := by rw [h3eq]; simp
      have hCer : C ∈ Big.erase D := by rw [h3eq]; simp
      have hAm : A ∈ Big := (Finset.mem_erase.mp hAer).2
      have hBm : B ∈ Big := (Finset.mem_erase.mp hBer).2
      have hCm : C ∈ Big := (Finset.mem_erase.mp hCer).2
      have hAD : A ≠ D := (Finset.mem_erase.mp hAer).1
      have hBD : B ≠ D := (Finset.mem_erase.mp hBer).1
      have hCD : C ≠ D := (Finset.mem_erase.mp hCer).1
      obtain ⟨eU, htrA, htrB, htrC⟩ := exists_eU_of_three_triples L b hlin hu6 Big (Finset.filter_subset _ _)
        hBig3 hdeg2 A B C hAm hBm hCm hAB hAC hBC
      have hnot013 : (0 : Fin 6) ∉ trace eU D ∧ (1 : Fin 6) ∉ trace eU D ∧ (3 : Fin 6) ∉ trace eU D := by
        have mk : ∀ (i : Fin 6) (X Y : Finset (Fin n)), X ∈ Big → Y ∈ Big → X ≠ Y → X ≠ D → Y ≠ D →
            i ∈ trace eU X → i ∈ trace eU Y → i ∉ trace eU D := by
          intro i X Y hX hY hXY hXD hYD hiX hiY hiD
          have hsub : ({X, Y, D} : Finset _) ⊆ Big.filter (fun a => (eU i).1 ∈ a) := by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hX, (Finset.mem_filter.mp hiX).2⟩
            · exact Finset.mem_filter.mpr ⟨hY, (Finset.mem_filter.mp hiY).2⟩
            · exact Finset.mem_filter.mpr ⟨hDmem, (Finset.mem_filter.mp hiD).2⟩
          have h3 : ({X, Y, D} : Finset _).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hXY, hXD]), Finset.card_pair hYD]
          have := (Finset.card_le_card hsub).trans (hdeg2 (eU i).1 (eU i).2); omega
        exact ⟨mk 0 A B hAm hBm hAB hAD hBD (htrA.symm ▸ by decide) (htrB.symm ▸ by decide),
          mk 1 A C hAm hCm hAC hAD hCD (htrA.symm ▸ by decide) (htrC.symm ▸ by decide),
          mk 3 B C hBm hCm hBC hBD hCD (htrB.symm ▸ by decide) (htrC.symm ▸ by decide)⟩
      have hDsub : trace eU D ⊆ {2, 4, 5} := fun i hi => by
        fin_cases i <;> simp_all
      have htrD : trace eU D = {2, 4, 5} :=
        Finset.eq_of_subset_of_card_le hDsub (by rw [trace_card eU, hBig3 D hDmem]; decide)
      exact color_u6_4triK4 L b hb hsize hlin hcov hu6 hb56 eU A B C D
        ⟨(Finset.mem_filter.mp hAm).1, htrA⟩ ⟨(Finset.mem_filter.mp hBm).1, htrB⟩
        ⟨(Finset.mem_filter.mp hCm).1, htrC⟩ ⟨(Finset.mem_filter.mp hDmem).1, htrD⟩

end MainClassify

end E19U6Cert

theorem OMA.reusedParent : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro n L hcases hsize hlin hcov
  rcases hcases with ⟨rfl, b, hb, hmax, hb5⟩ | ⟨rfl, b, hb, hmax, hb6⟩
  · have hu6 : (Finset.univ \ b).card = 6 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    exact E19U6Cert.solve_u6 L b hb hmax hsize hlin hcov hu6 (Or.inl hb5)
  · have hu6 : (Finset.univ \ b).card = 6 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    exact E19U6Cert.solve_u6 L b hb hmax hsize hlin hcov hu6 (Or.inr hb6)

theorem oma_aux_e06d09e0c6 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro L b hb hcard hsm hsize hlin hcov
  exact OMA.reusedParent 12 L (Or.inr ⟨rfl, b, hb, fun a ha =>
    if h : a = b then by subst h; exact le_rfl else by have := hsm a ha h; omega, hcard⟩) hsize hlin hcov

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3]
  intros
  have aux2 := oma_aux_e06d09e0c6
  dsimp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3] at aux2
  apply aux2
  all_goals assumption
