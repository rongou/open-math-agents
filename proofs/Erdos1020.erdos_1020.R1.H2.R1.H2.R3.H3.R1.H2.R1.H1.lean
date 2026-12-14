import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
Pure-kernel proof of `(KS_{6, 2})` (`R3.H3.R1.H2.R1.H1`), closing the `(r = 6, s = 2)`
Kleitman-point inequality `11 |L| ≤ 7 |M|` at `n = 18` via Track 102's homogeneous zigzag-cut
dual kernel with rounded integer weights (`D = 1024`, `14797` rows, exact slack `630 < 1024`).
-/

namespace KS62Support
open Finset Nat

def starCard (N k s : ℕ) : ℕ :=
  N.choose k - (N - s).choose k

def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F

def KSHyp (r s : ℕ) : Prop :=
  ∀ (hr : 1 ≤ r) (F : Finset (Finset (Fin ((s + 1) * r)))),
    (F : Set (Finset (Fin ((s + 1) * r)))).Sized r →
    IsShifted F →
    ¬ F.HasHypergraphMatching (s + 1) →
    let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
      omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := ((s + 1) * r - 1).choose r - #F0
    ((s + 1) * (r - 1)).choose r * #F1 ≤ M * starCard ((s + 1) * r - 1) (r - 1) s

end KS62Support


/-
# Zero-Mathlib Pure-Kernel General `(s + 1)`-Way Hall Dual LP Checker for `(KS_{r, s})`

Standalone Lean 4 core (`Init`-only, zero Mathlib imports) definitions of:
- Complete binary trees `BinTree` with top-down construction `ofListTopDown`
- Strictly-sorted `List Nat` combinatorics (`isSortedLt`, `domList`, `combos`)
- General `(s + 1)`-way Hall checker `hallLoop` (arbitrary forcing type `(a; b_1, ..., b_t)` with
  `a + ∑ b_j = s + 1`, including `t = 0` zero rule `isZeroForb`)
- General `DualEntry` (`shL`, `shM`, `force`)
- Radix top-down balance checkers `checkBalanceL`, `checkBalanceM` (zero `BinTree.modify` thunks!)
- Master kernel decision procedure `checkGeneralDualCert` (plus composable `checkValidList` /
  `checkBalanceL` / `checkBalanceM` entry points for large certificates such as `(KS_{5, 3})`).
-/

namespace KS62Hall

/- ### 1. Complete Binary Trees of Depth `d` -/

inductive BinTree (α : Type) : Nat → Type
  | leaf (v : α) : BinTree α 0
  | node {d : Nat} (l r : BinTree α d) : BinTree α (d + 1)

namespace BinTree

def replicate {α : Type} (v : α) : (d : Nat) → BinTree α d
  | 0 => .leaf v
  | d + 1 => .node (replicate v d) (replicate v d)

def get {α : Type} : {d : Nat} → BinTree α d → Nat → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

def splitAltAux {α : Type} : List α → List α → List α → List α × List α
  | [], ev, od => (ev.reverse, od.reverse)
  | [x], ev, od => ((x :: ev).reverse, od.reverse)
  | x :: y :: rest, ev, od => splitAltAux rest (x :: ev) (y :: od)

def ofListTopDown {α : Type} : (d : Nat) → List α → BinTree (Option α) d
  | 0, [] => .leaf none
  | 0, x :: _ => .leaf (some x)
  | d + 1, [] => replicate none (d + 1)
  | d + 1, xs =>
    let p := splitAltAux xs [] []
    .node (ofListTopDown d p.1) (ofListTopDown d p.2)

def dot : {d : Nat} → BinTree Int d → (Nat → Int) → Int
  | 0, .leaf v, f => v * f 0
  | _ + 1, .node l r, f => l.dot (fun k => f (2 * k)) + r.dot (fun k => f (2 * k + 1))

def allPair {α β : Type} (p : α → β → Bool) : {d : Nat} → BinTree α d → BinTree β d → Bool
  | 0, .leaf a, .leaf b => p a b
  | _ + 1, .node l1 r1, .node l2 r2 => allPair p l1 l2 && allPair p r1 r2

end BinTree

/- ### 2. Strictly-Sorted `List Nat` Combinatorics & Structurally Recursive `combos` -/

def isSortedLt (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < n) && go x xs
where
  go (prev : Nat) : List Nat → Bool
    | [] => true
    | y :: ys => decide (prev < y) && decide (y < n) && go y ys

def domList : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && domList as bs
  | _, _ => false

def isZeroForbAux (s t : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide ((s + 1) * t + s ≤ x) && isZeroForbAux s (t + 1) xs

def isZeroForb (s : Nat) (xs : List Nat) : Bool :=
  isZeroForbAux s 0 xs

def combosFuel : Nat → Nat → Nat → List (List Nat)
  | 0, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | _ + 1, _, 0 => [[]]
  | rem + 1, start, k + 1 =>
    (combosFuel rem (start + 1) k).map (start :: ·) ++ combosFuel rem (start + 1) (k + 1)

def combos (n k : Nat) : List (List Nat) := combosFuel n 0 k

/- ### 3. General `(s + 1)`-Way Hall Checker -/

def hallStep (v acc : Nat) : List (List Nat × Nat) → Nat × List (List Nat × Nat)
  | [] => (acc, [])
  | ([], _) :: rest => hallStep v acc rest
  | (x :: xs, w) :: rest =>
    if x == v then
      let p := hallStep v (acc + w) rest
      (p.1, (xs, w) :: p.2)
    else
      let p := hallStep v acc rest
      (p.1, (x :: xs, w) :: p.2)

def hallLoop (v : Nat) : Nat → Nat → List (List Nat × Nat) → Bool
  | 0, _, _ => true
  | rem + 1, acc, groups =>
    let p := hallStep v acc groups
    if p.1 ≤ v + 1 then hallLoop (v + 1) rem p.1 p.2 else false

def checkHall (nB : Nat) (groups : List (List Nat × Nat)) : Bool :=
  hallLoop 0 nB 0 groups

/- ### 4. General Dual Certificate Entries & Validity Checker -/

inductive DualEntry where
  | shL (i1 i2 : Nat) (w : Nat)
  | shM (j1 j2 : Nat) (w : Nat)
  | force (i : Nat) (a : Nat) (bs : List (Nat × Nat)) (w : Nat)

def resolveForceGroups {dM : Nat} (boundM : Nat) (M_tree : BinTree (Option (List Nat)) dM) :
    List (Nat × Nat) → Option (Nat × List (List Nat × Nat))
  | [] => some (0, [])
  | (j, b) :: rest =>
    if b == 0 || !(j < boundM) then none
    else
      match M_tree.get j with
      | none => none
      | some aSet =>
        match resolveForceGroups boundM M_tree rest with
        | none => none
        | some (sumB, gs) => some (b + sumB, (aSet, b) :: gs)

def checkEntryValid {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM)
    (entry : DualEntry) : Bool :=
  match entry with
  | .shL i1 i2 _ =>
    if i1 < boundL && i2 < boundL then
      match L_tree.get i1, L_tree.get i2 with
      | some e1, some e2 => domList e2 e1
      | _, _ => false
    else false
  | .shM j1 j2 _ =>
    if j1 < boundM && j2 < boundM then
      match M_tree.get j1, M_tree.get j2 with
      | some a1, some a2 => domList a1 a2
      | _, _ => false
    else false
  | .force i a bs _ =>
    if a == 0 || !(i < boundL) then false
    else
      match L_tree.get i with
      | none => false
      | some e =>
        match resolveForceGroups boundM M_tree bs with
        | none => false
        | some (sumB, gs) =>
          decide (a + sumB = s + 1) && checkHall nB ((e, a) :: gs)

def checkEntriesValid {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM) : List DualEntry → Bool
  | [] => true
  | e :: es => checkEntryValid nB s boundL boundM L_tree M_tree e &&
               checkEntriesValid nB s boundL boundM L_tree M_tree es

/- ### 5. Radix Top-Down Balance Verification (Zero `BinTree.modify` Thunks!) -/

def termsLOfEntriesAux : List DualEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | .shL i1 i2 w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsLOfEntriesAux es ((i1, wi) :: (i2, -wi) :: acc)
  | .shM _ _ _ :: es, acc =>
    termsLOfEntriesAux es acc
  | .force i _ _ w :: es, acc =>
    termsLOfEntriesAux es ((i, Int.ofNat w) :: acc)

def pushForceM (negW : Int) : List (Nat × Nat) → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (j, _) :: rest, acc => pushForceM negW rest ((j, negW) :: acc)

def termsMOfEntriesAux : List DualEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | .shL _ _ _ :: es, acc =>
    termsMOfEntriesAux es acc
  | .shM j1 j2 w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsMOfEntriesAux es ((j1, wi) :: (j2, -wi) :: acc)
  | .force _ _ bs w :: es, acc =>
    let negW : Int := -(Int.ofNat w)
    termsMOfEntriesAux es (pushForceM negW bs acc)

def sumTermsAux : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (_, w) :: rest, acc => sumTermsAux rest (acc + w)

def splitParityAux : List (Nat × Int) → List (Nat × Int) → List (Nat × Int) →
    List (Nat × Int) × List (Nat × Int)
  | [], ev, od => (ev, od)
  | (i, w) :: rest, ev, od =>
    if i % 2 == 0 then
      splitParityAux rest ((i / 2, w) :: ev) od
    else
      splitParityAux rest ev ((i / 2, w) :: od)

def checkBalanceL {dL : Nat} (s : Nat) (reqL : Int) :
    {d : Nat} → BinTree (Option (List Nat)) d → List (Nat × Int) → Bool
  | 0, .leaf opt, xs =>
    match opt with
    | none => true
    | some e => isZeroForb s e || decide (reqL ≤ sumTermsAux xs 0)
  | _ + 1, .node l r, xs =>
    let p := splitParityAux xs [] []
    checkBalanceL (dL := dL) s reqL l p.1 && checkBalanceL (dL := dL) s reqL r p.2

def checkBalanceMTree (reqM : Int) : (d : Nat) → List (Nat × Int) → Bool
  | 0, xs => decide (0 ≤ reqM + sumTermsAux xs 0)
  | _ + 1, [] => true
  | d + 1, xs =>
    let p := splitParityAux xs [] []
    checkBalanceMTree reqM d p.1 && checkBalanceMTree reqM d p.2

def buildAccTree : (d : Nat) → List (Nat × Int) → BinTree Int d
  | 0, xs => .leaf (sumTermsAux xs 0)
  | d + 1, xs =>
    let p := splitParityAux xs [] []
    .node (buildAccTree d p.1) (buildAccTree d p.2)

/- ### 6. Master Pure-Kernel Checker `checkGeneralDualCert` & Sharding Combinators -/

def checkGeneralDualCert (r s dL dM D num_c den_c : Nat) (entries : List DualEntry) : Bool :=
  let nB := (s + 1) * r - 1
  let boundL := 2 ^ dL
  let boundM := 2 ^ dM
  let L_list := combos nB (r - 1)
  let M_list := combos nB r
  if !(decide (L_list.length ≤ boundL) && decide (M_list.length ≤ boundM) && decide (0 < D)) then
    false
  else
    let L_tree : BinTree (Option (List Nat)) dL := BinTree.ofListTopDown dL L_list
    let M_tree : BinTree (Option (List Nat)) dM := BinTree.ofListTopDown dM M_list
    let reqL : Int := Int.ofNat D * Int.ofNat num_c
    let reqM : Int := Int.ofNat D * Int.ofNat den_c
    checkEntriesValid nB s boundL boundM L_tree M_tree entries &&
      checkBalanceL (dL := dL) s reqL L_tree (termsLOfEntriesAux entries []) &&
      checkBalanceMTree reqM dM (termsMOfEntriesAux entries [])

theorem checkEntriesValid_append {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM) :
    ∀ (xs ys : List DualEntry),
      checkEntriesValid nB s boundL boundM L_tree M_tree xs = true →
      checkEntriesValid nB s boundL boundM L_tree M_tree ys = true →
      checkEntriesValid nB s boundL boundM L_tree M_tree (xs ++ ys) = true
  | [], _, _, hy => hy
  | e :: xs, ys, hx, hy => by
    simp only [checkEntriesValid, Bool.and_eq_true] at hx
    simp only [List.cons_append, checkEntriesValid, Bool.and_eq_true]
    exact ⟨hx.1, checkEntriesValid_append nB s boundL boundM L_tree M_tree xs ys hx.2 hy⟩

theorem checkBalanceL_node {dL d : Nat} (s : Nat) (reqL : Int)
    (l r : BinTree (Option (List Nat)) d) (xs : List (Nat × Int))
    (h0 : checkBalanceL (dL := dL) s reqL l (splitParityAux xs [] []).1 = true)
    (h1 : checkBalanceL (dL := dL) s reqL r (splitParityAux xs [] []).2 = true) :
    checkBalanceL (dL := dL) s reqL (.node l r) xs = true := by
  simp only [checkBalanceL, Bool.and_eq_true]
  exact ⟨h0, h1⟩

theorem checkBalanceL_split {dL d : Nat} (s : Nat) (reqL : Int)
    (t : BinTree (Option (List Nat)) (d + 1)) (xs : List (Nat × Int))
    (h0 : checkBalanceL (dL := dL) s reqL (match t with | .node l _ => l) (splitParityAux xs [] []).1 = true)
    (h1 : checkBalanceL (dL := dL) s reqL (match t with | .node _ r => r) (splitParityAux xs [] []).2 = true) :
    checkBalanceL (dL := dL) s reqL t xs = true := by
  cases t with
  | node l r => exact checkBalanceL_node s reqL l r xs h0 h1

theorem checkBalanceMTree_succ (reqM : Int) (d : Nat) (xs : List (Nat × Int))
    (h0 : checkBalanceMTree reqM d (splitParityAux xs [] []).1 = true)
    (h1 : checkBalanceMTree reqM d (splitParityAux xs [] []).2 = true) :
    checkBalanceMTree reqM (d + 1) xs = true := by
  cases xs with
  | nil => rfl
  | cons _ _ =>
    simp only [checkBalanceMTree, Bool.and_eq_true]
    exact ⟨h0, h1⟩

theorem checkGeneralDualCert_of_parts {r s dL dM D num_c den_c : Nat} {entries : List DualEntry}
    (hfit : (decide ((combos ((s + 1) * r - 1) (r - 1)).length ≤ 2 ^ dL) &&
             decide ((combos ((s + 1) * r - 1) r).length ≤ 2 ^ dM) &&
             decide (0 < D)) = true)
    (hvalid : checkEntriesValid ((s + 1) * r - 1) s (2 ^ dL) (2 ^ dM)
      (BinTree.ofListTopDown dL (combos ((s + 1) * r - 1) (r - 1)))
      (BinTree.ofListTopDown dM (combos ((s + 1) * r - 1) r)) entries = true)
    (hbalL : checkBalanceL (dL := dL) s (Int.ofNat D * Int.ofNat num_c)
      (BinTree.ofListTopDown dL (combos ((s + 1) * r - 1) (r - 1)))
      (termsLOfEntriesAux entries []) = true)
    (hbalM : checkBalanceMTree (Int.ofNat D * Int.ofNat den_c) dM
      (termsMOfEntriesAux entries []) = true) :
    checkGeneralDualCert r s dL dM D num_c den_c entries = true := by
  unfold checkGeneralDualCert
  simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  exact ⟨⟨hvalid, hbalL⟩, hbalM⟩

end KS62Hall


/-
# Pure-Kernel General `(s + 1)`-Way Hall Forcing & Dual-Certificate Soundness (`∀ r ≥ 2, s ≥ 1`)

Formalizes for **EVERY `r ≥ 2` and EVERY `s ≥ 1`**:
1. **General Hall Disjoint Down-Sets Lemma (`hall_exists_disjoint_down`)**:
   If strictly-sorted sets `S_0, ..., S_{m-1} ⊆ Fin nB` satisfy `∑_i |S_i ∩ [0, v]| ≤ v + 1` for
   all `v < nB`, then there exist pairwise disjoint strictly-sorted `T_i ⊆ Fin K` (`K = ∑ |S_i|`)
   with `|T_i| = |S_i|` and `T_i ≤ S_i` elementwise.
2. **General `(s + 1)`-Way Forcing Soundness (`general_forcing_sound`)**:
   For any shifted `r`-uniform `F` on `Fin ((s + 1) * r)` with `¬ F.HasHypergraphMatching (s + 1)`
   and any forcing type `(a; b_1, ..., b_t)` (`a ≥ 1`, `b_j ≥ 1`, `a + ∑ b_j = s + 1`) satisfying
   `Hall(e^a ⊔ A_1^{b_1} ⊔ ... ⊔ A_t^{b_t})`:
   - `e ∈ L → ∃ j, A_j ∈ M` (hence `1_L(e) ≤ ∑_j 1_M(A_j)`),
   - Zero rule (`a = s + 1`, `t = 0`): `Hall(e^{s+1}) → e ∉ L` and `isZeroForb s e → e ∉ L`.
3. **Shift Rules (`shL_sound`, `shM_sound`)** and **Master General Dual-Certificate Soundness
   (`ks_of_general_dual_cert`)** connecting `checkGeneralDualCert` directly to `LadderTheorem.KSHyp r s`.
-/

namespace KS62Hall

open Finset Nat
open KS62Support

/- ### 1. `BinTree` & Top-Down Radix Lemmas -/

namespace BinTree

lemma get_replicate {α : Type} (v : α) : ∀ (d i : Nat), (replicate v d).get i = v
  | 0, _ => rfl
  | d + 1, i => by
    simp only [replicate, get]
    split_ifs <;> exact get_replicate v d (i / 2)

private def splitEv {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: splitEv rest

private def splitOd {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: splitOd rest

private lemma splitAltAux_eq {α : Type} : ∀ (xs ev od : List α),
    splitAltAux xs ev od = (ev.reverse ++ splitEv xs, od.reverse ++ splitOd xs)
  | [], ev, od => by simp [splitAltAux, splitEv, splitOd]
  | [x], ev, od => by simp [splitAltAux, splitEv, splitOd]
  | x :: y :: rest, ev, od => by
    simp only [splitAltAux, splitEv, splitOd]
    rw [splitAltAux_eq rest (x :: ev) (y :: od)]
    simp [List.append_assoc]

private lemma splitEv_length {α : Type} : ∀ (xs : List α),
    (splitEv xs).length = (xs.length + 1) / 2
  | [] => by simp [splitEv]
  | [_] => by simp [splitEv]
  | _ :: _ :: rest => by
    simp only [splitEv, List.length_cons, splitEv_length rest]
    omega

private lemma splitOd_length {α : Type} : ∀ (xs : List α),
    (splitOd xs).length = xs.length / 2
  | [] => by simp [splitOd]
  | [_] => by simp [splitOd]
  | _ :: _ :: rest => by
    simp only [splitOd, List.length_cons, splitOd_length rest]
    omega

private lemma splitEv_getElem {α : Type} : ∀ (xs : List α) (k : Nat) (hk : k < (splitEv xs).length),
    (splitEv xs)[k]'hk = xs[2 * k]'(by rw [splitEv_length] at hk; omega)
  | [], _, hk => by simp [splitEv] at hk
  | [x], k, hk => by
    have hk0 : k = 0 := by simp [splitEv] at hk; omega
    subst hk0; rfl
  | x :: _ :: rest, 0, _ => rfl
  | _ :: _ :: rest, k + 1, hk => by
    have hk' : k < (splitEv rest).length := by simp [splitEv] at hk; omega
    have hrec := splitEv_getElem rest k hk'
    have hidx : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    simpa only [splitEv, hidx, List.getElem_cons_succ] using hrec

private lemma splitOd_getElem {α : Type} : ∀ (xs : List α) (k : Nat) (hk : k < (splitOd xs).length),
    (splitOd xs)[k]'hk = xs[2 * k + 1]'(by rw [splitOd_length] at hk; omega)
  | [], _, hk => by simp [splitOd] at hk
  | [_], _, hk => by simp [splitOd] at hk
  | _ :: y :: rest, 0, _ => rfl
  | _ :: _ :: rest, k + 1, hk => by
    have hk' : k < (splitOd rest).length := by simp [splitOd] at hk; omega
    have hrec := splitOd_getElem rest k hk'
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    simpa only [splitOd, hidx, List.getElem_cons_succ] using hrec

lemma get_ofListTopDown {α : Type} : ∀ (d : Nat) (xs : List α) (_hfit : xs.length ≤ 2 ^ d)
    (j : Nat) (_hj : j < 2 ^ d),
    (ofListTopDown d xs).get j = if h : j < xs.length then some (xs[j]'h) else none
  | 0, [], _, j, _ => by simp [ofListTopDown, get]
  | 0, [x], _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp [ofListTopDown, get]
  | 0, _ :: _ :: _, hfit, _, _ => by simp at hfit
  | d + 1, [], _, j, _ => by
    simp only [ofListTopDown, get_replicate, List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
  | d + 1, x :: xs, hfit, j, hj => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [ofListTopDown, get]
    rw [splitAltAux_eq (x :: xs) [] []]
    simp only [List.reverse_nil, List.nil_append]
    have hfitEv : (splitEv (x :: xs)).length ≤ 2 ^ d := by rw [splitEv_length]; omega
    have hfitOd : (splitOd (x :: xs)).length ≤ 2 ^ d := by rw [splitOd_length]; omega
    by_cases hpar : (j % 2 == 0) = true
    · have hj0 : j % 2 = 0 := by simpa using hpar
      simp only [hpar, ↓reduceIte]
      rw [get_ofListTopDown d (splitEv (x :: xs)) hfitEv (j / 2) (by omega)]
      have hlenEv := splitEv_length (x :: xs)
      by_cases hlt : j / 2 < (splitEv (x :: xs)).length
      · rw [dif_pos hlt]
        have hjlt : j < (x :: xs).length := by omega
        rw [dif_pos hjlt, splitEv_getElem]
        congr 2; omega
      · rw [dif_neg hlt]
        have hjge : ¬ j < (x :: xs).length := by omega
        rw [dif_neg hjge]
    · have hj1 : j % 2 = 1 := by
        have : j % 2 ≠ 0 := by simpa using hpar
        omega
      simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      rw [get_ofListTopDown d (splitOd (x :: xs)) hfitOd (j / 2) (by omega)]
      have hlenOd := splitOd_length (x :: xs)
      by_cases hlt : j / 2 < (splitOd (x :: xs)).length
      · rw [dif_pos hlt]
        have hjlt : j < (x :: xs).length := by omega
        rw [dif_pos hjlt, splitOd_getElem]
        congr 2; omega
      · rw [dif_neg hlt]
        have hjge : ¬ j < (x :: xs).length := by omega
        rw [dif_neg hjge]

private lemma sum_range_two_mul (g : Nat → Int) :
    ∀ n : Nat, ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul g n, Finset.sum_range_succ]
    ring

lemma dot_eq_sum : ∀ {d : Nat} (t : BinTree Int d) (f : Nat → Int),
    t.dot f = ∑ i ∈ Finset.range (2 ^ d), t.get i * f i
  | 0, .leaf v, f => by simp [dot, get]
  | d + 1, .node l r, f => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [dot]
    rw [dot_eq_sum l, dot_eq_sum r, hpow, sum_range_two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv1 : (2 * k) / 2 = k := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    simp [get, hdiv1, hdiv2]

lemma allPair_get {α β : Type} (p : α → β → Bool) :
    ∀ {d : Nat} (t1 : BinTree α d) (t2 : BinTree β d),
      allPair p t1 t2 = true → ∀ i, i < 2 ^ d → p (t1.get i) (t2.get i) = true
  | 0, .leaf a, .leaf b, hp, i, hi => by
    have : i = 0 := by omega
    subst this; exact hp
  | d + 1, .node l1 r1, .node l2 r2, hp, i, hi => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [allPair, Bool.and_eq_true] at hp
    simp only [get]
    split_ifs
    · exact allPair_get p l1 l2 hp.1 (i / 2) (by omega)
    · exact allPair_get p r1 r2 hp.2 (i / 2) (by omega)

end BinTree

private lemma sumTermsAux_eq : ∀ (xs : List (Nat × Int)) (acc : Int),
    sumTermsAux xs acc = acc + (xs.map Prod.snd).sum
  | [], acc => by simp [sumTermsAux]
  | (_, w) :: rest, acc => by
    simp only [sumTermsAux, List.map_cons, List.sum_cons]
    rw [sumTermsAux_eq rest (acc + w)]
    ring

private lemma splitParityAux_sum (f : Nat → Int) : ∀ (xs ev od : List (Nat × Int)),
    let p := splitParityAux xs ev od
    (p.1.map (fun q => q.2 * f (2 * q.1))).sum + (p.2.map (fun q => q.2 * f (2 * q.1 + 1))).sum =
      (ev.map (fun q => q.2 * f (2 * q.1))).sum + (od.map (fun q => q.2 * f (2 * q.1 + 1))).sum +
        (xs.map (fun q => q.2 * f q.1)).sum
  | [], ev, od => by simp [splitParityAux]
  | (i, w) :: rest, ev, od => by
    dsimp only [splitParityAux]
    by_cases hpar : (i % 2 == 0) = true
    · have hi0 : i % 2 = 0 := by simpa using hpar
      have hi2 : 2 * (i / 2) = i := by omega
      simp only [hpar, ↓reduceIte]
      rw [splitParityAux_sum f rest ((i / 2, w) :: ev) od]
      simp only [List.map_cons, List.sum_cons, hi2]
      ring
    · have hi1 : i % 2 = 1 := by
        have : i % 2 ≠ 0 := by simpa using hpar
        omega
      have hi2 : 2 * (i / 2) + 1 = i := by omega
      simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      rw [splitParityAux_sum f rest ev ((i / 2, w) :: od)]
      simp only [List.map_cons, List.sum_cons, hi2]
      ring

private lemma splitParityAux_bound (b : Nat) : ∀ (xs ev od : List (Nat × Int)),
    (∀ q ∈ xs, q.1 < 2 * b) → (∀ q ∈ ev, q.1 < b) → (∀ q ∈ od, q.1 < b) →
    (∀ q ∈ (splitParityAux xs ev od).1, q.1 < b) ∧ (∀ q ∈ (splitParityAux xs ev od).2, q.1 < b)
  | [], ev, od, _, hev, hod => ⟨hev, hod⟩
  | (i, w) :: rest, ev, od, hxs, hev, hod => by
    have hi : i < 2 * b := hxs (i, w) (by simp)
    have hrest : ∀ q ∈ rest, q.1 < 2 * b := fun q hq => hxs q (by simp [hq])
    simp only [splitParityAux]
    split_ifs
    · refine splitParityAux_bound b rest ((i / 2, w) :: ev) od hrest ?_ hod
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · dsimp; omega
      · exact hev q hq'
    · refine splitParityAux_bound b rest ev ((i / 2, w) :: od) hrest hev ?_
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · dsimp; omega
      · exact hod q hq'

lemma dot_buildAccTree : ∀ (d : Nat) (xs : List (Nat × Int)) (f : Nat → Int),
    (∀ q ∈ xs, q.1 < 2 ^ d) →
    (buildAccTree d xs).dot f = (xs.map (fun q => q.2 * f q.1)).sum
  | 0, xs, f, hbd => by
    simp only [buildAccTree, BinTree.dot, sumTermsAux_eq, zero_add]
    induction xs with
    | nil => simp
    | cons q rest ih =>
      have hq0 : q.1 = 0 := by have := hbd q (by simp); omega
      simp only [List.map_cons, List.sum_cons, hq0]
      rw [add_mul, ih (fun p hp => hbd p (by simp [hp]))]
  | d + 1, xs, f, hbd => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hbd' : ∀ q ∈ xs, q.1 < 2 * 2 ^ d := fun q hq => hpow ▸ hbd q hq
    have hsp := splitParityAux_bound (2 ^ d) xs [] [] hbd' (by simp) (by simp)
    simp only [buildAccTree, BinTree.dot]
    rw [dot_buildAccTree d _ (fun k => f (2 * k)) hsp.1,
        dot_buildAccTree d _ (fun k => f (2 * k + 1)) hsp.2]
    have hsum := splitParityAux_sum f xs [] []
    simpa using hsum

lemma checkBalanceL_eq_allPair {dL : Nat} (s : Nat) (reqL : Int) :
    ∀ {d : Nat} (t : BinTree (Option (List Nat)) d) (xs : List (Nat × Int)),
      checkBalanceL (dL := dL) s reqL t xs =
        BinTree.allPair (fun opt v => match opt with
          | none => true
          | some e => isZeroForb s e || decide (reqL ≤ v)) t (buildAccTree d xs)
  | 0, .leaf _, _ => rfl
  | d + 1, .node l r, xs => by
    simp only [checkBalanceL, buildAccTree, BinTree.allPair]
    rw [checkBalanceL_eq_allPair s reqL l, checkBalanceL_eq_allPair s reqL r]

lemma buildAccTree_nil_get : ∀ (d j : Nat), (buildAccTree d []).get j = 0
  | 0, _ => rfl
  | d + 1, j => by
    simp only [buildAccTree, splitParityAux, BinTree.get]
    split_ifs <;> exact buildAccTree_nil_get d (j / 2)

lemma checkBalanceMTree_get (reqM : Int) (hreq : 0 ≤ reqM) :
    ∀ (d : Nat) (xs : List (Nat × Int)),
      checkBalanceMTree reqM d xs = true →
      ∀ j, j < 2 ^ d → 0 ≤ reqM + (buildAccTree d xs).get j
  | 0, xs, hchk, j, _ => by
    simp only [checkBalanceMTree, decide_eq_true_eq] at hchk
    simpa [buildAccTree, BinTree.get] using hchk
  | d + 1, [], _, j, _ => by
    rw [buildAccTree_nil_get (d + 1) j]; linarith
  | d + 1, x :: xs, hchk, j, hj => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [checkBalanceMTree, Bool.and_eq_true] at hchk
    simp only [buildAccTree, BinTree.get]
    split_ifs
    · exact checkBalanceMTree_get reqM hreq d _ hchk.1 (j / 2) (by omega)
    · exact checkBalanceMTree_get reqM hreq d _ hchk.2 (j / 2) (by omega)

/- ### 2. Strictly-Sorted `List Nat`, `toFinset`, `combos`, and Shifted Dominance -/

def toFinset (n : Nat) : List Nat → Finset (Fin n)
  | [] => ∅
  | x :: xs => if h : x < n then insert ⟨x, h⟩ (toFinset n xs) else toFinset n xs

lemma mem_toFinset_iff {n : Nat} : ∀ (xs : List Nat) (v : Fin n),
    v ∈ toFinset n xs ↔ v.val ∈ xs
  | [], v => by simp [toFinset]
  | x :: xs, v => by
    simp only [toFinset]
    by_cases hx : x < n
    · simp only [dif_pos hx, Finset.mem_insert, List.mem_cons]
      rw [mem_toFinset_iff xs v]
      constructor
      · rintro (rfl | h); exact Or.inl rfl; exact Or.inr h
      · rintro (h | h); exact Or.inl (Fin.ext h); exact Or.inr h
    · simp only [dif_neg hx, List.mem_cons]
      rw [mem_toFinset_iff xs v]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd (h ▸ v.isLt) hx
        · exact h

lemma isSortedLt_go_mem {n : Nat} : ∀ (prev : Nat) (xs : List Nat),
    isSortedLt.go n prev xs = true → ∀ y ∈ xs, prev < y ∧ y < n
  | _, [], _, _, hy => by simp at hy
  | prev, x :: xs, h, y, hy => by
    simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · have := isSortedLt_go_mem x xs h.2 y hy'
      omega

lemma isSortedLt_lt {n : Nat} : ∀ (xs : List Nat), isSortedLt n xs = true → ∀ y ∈ xs, y < n
  | [], _, _, hy => by simp at hy
  | x :: xs, h, y, hy => by
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact (isSortedLt_go_mem x xs h.2 y hy').2

lemma isSortedLt_tail {n : Nat} : ∀ (x : Nat) (xs : List Nat),
    isSortedLt n (x :: xs) = true → isSortedLt n xs = true
  | _, [], _ => rfl
  | x, y :: ys, h => by
    simp only [isSortedLt, isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.2.1.2, h.2.2⟩

lemma isSortedLt_not_mem_tail {n : Nat} (x : Nat) (xs : List Nat)
    (h : isSortedLt n (x :: xs) = true) : x ∉ xs := by
  simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hx
  have := (isSortedLt_go_mem x xs h.2 x hx).1
  omega

lemma isSortedLt_strict_chain {n : Nat} : ∀ (xs : List Nat),
    isSortedLt n xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    refine List.Pairwise.cons ?_ (isSortedLt_strict_chain xs (isSortedLt_tail x xs h))
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun y hy => (isSortedLt_go_mem x xs h.2 y hy).1

lemma isSortedLt_of_pairwise_lt {n : Nat} : ∀ (xs : List Nat),
    xs.Pairwise (· < ·) → (∀ y ∈ xs, y < n) → isSortedLt n xs = true
  | [], _, _ => rfl
  | x :: xs, hp, hlt => by
    have hp' := List.pairwise_cons.mp hp
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hlt x (by simp), ?_⟩
    have go_of : ∀ (prev : Nat) (ys : List Nat),
        ys.Pairwise (· < ·) → (∀ y ∈ ys, prev < y ∧ y < n) → isSortedLt.go n prev ys = true := by
      intro prev ys
      induction ys generalizing prev with
      | nil => intro _ _; rfl
      | cons y ys ih =>
        intro hpy hbd
        have hpy' := List.pairwise_cons.mp hpy
        simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hbd y (by simp), ih y hpy'.2 (fun z hz => ⟨hpy'.1 z hz, (hbd z (by simp [hz])).2⟩)⟩
    exact go_of x xs hp'.2 (fun y hy => ⟨hp'.1 y hy, hlt y (by simp [hy])⟩)

lemma card_toFinset_of_isSortedLt {n : Nat} : ∀ (xs : List Nat),
    isSortedLt n xs = true → #(toFinset n xs) = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hxlt : x < n := isSortedLt_lt (x :: xs) h x (by simp)
    have htail := isSortedLt_tail x xs h
    have hnot : (⟨x, hxlt⟩ : Fin n) ∉ toFinset n xs := by
      rw [mem_toFinset_iff]
      exact isSortedLt_not_mem_tail x xs h
    simp only [toFinset, dif_pos hxlt]
    rw [Finset.card_insert_of_notMem hnot, card_toFinset_of_isSortedLt xs htail, List.length_cons]

lemma shift_replace_local {n : ℕ} {F : Finset (Finset (Fin n))} (hsh : IsShifted F)
    {E : Finset (Fin n)} (hE : E ∈ F) {x y : Fin n} (hxy : x < y) (hx : x ∉ E) (hy : y ∈ E) :
    insert x (E.erase y) ∈ F := by
  have hmem := hsh E hE x y hxy hx hy
  convert hmem using 1
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro (rfl | ⟨hzy, hzE⟩)
    · exact ⟨Or.inr rfl, hne⟩
    · exact ⟨Or.inl hzE, hzy⟩
  · rintro ⟨hzE | rfl, hzy⟩
    · exact Or.inr ⟨hzy, hzE⟩
    · exact Or.inl rfl

private def domDist : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (b - a) + domDist as bs

private lemma domList_eq_of_dist_zero : ∀ (xs ys : List Nat),
    domList xs ys = true → domDist xs ys = 0 → xs = ys
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hdom, hdist => by
    simp only [domList, Bool.and_eq_true, decide_eq_true_eq] at hdom
    simp only [domDist] at hdist
    have hab : a = b := by omega
    rw [hab, domList_eq_of_dist_zero as bs hdom.2 (by omega)]
  | [], _ :: _, h, _ => by simp [domList] at h
  | _ :: _, [], h, _ => by simp [domList] at h

private def stepDown : List Nat → List Nat → List Nat
  | [], ys => ys
  | _, [] => []
  | a :: as, b :: bs => if a < b then a :: bs else b :: stepDown as bs

private lemma stepDown_props {n : Nat} : ∀ (xs ys : List Nat),
    isSortedLt n xs = true → isSortedLt n ys = true → domList xs ys = true →
    0 < domDist xs ys →
    isSortedLt n (stepDown xs ys) = true ∧
    domList xs (stepDown xs ys) = true ∧
    domDist xs (stepDown xs ys) < domDist xs ys ∧
    ∃ (u v : Fin n), u < v ∧ u ∉ toFinset n ys ∧ v ∈ toFinset n ys ∧
      toFinset n (stepDown xs ys) = insert u ((toFinset n ys).erase v)
  | [], [], _, _, _, hd => by simp [domDist] at hd
  | [], _ :: _, _, _, hdom, _ => by simp [domList] at hdom
  | _ :: _, [], _, _, hdom, _ => by simp [domList] at hdom
  | a :: as, b :: bs, hxa, hyb, hdom, hd => by
    simp only [domList, Bool.and_eq_true, decide_eq_true_eq] at hdom
    have halt : a < n := isSortedLt_lt (a :: as) hxa a (by simp)
    have hblt : b < n := isSortedLt_lt (b :: bs) hyb b (by simp)
    by_cases hab : a < b
    · simp only [stepDown, hab, ↓reduceIte]
      have hsort : isSortedLt n (a :: bs) = true := by
        simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hyb ⊢
        refine ⟨halt, ?_⟩
        cases bs with
        | nil => rfl
        | cons b2 bs2 =>
          simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at hyb ⊢
          exact ⟨⟨by omega, hyb.2.1.2⟩, hyb.2.2⟩
      have hdom' : domList (a :: as) (a :: bs) = true := by simp [domList, hdom.2]
      have hd' : domDist (a :: as) (a :: bs) < domDist (a :: as) (b :: bs) := by
        simp only [domDist]; omega
      refine ⟨hsort, hdom', hd', ⟨a, halt⟩, ⟨b, hblt⟩, hab, ?_, ?_, ?_⟩
      · rw [mem_toFinset_iff, List.mem_cons]
        rintro (h1 | h2)
        · dsimp at h1; omega
        · simp only [isSortedLt, Bool.and_eq_true] at hyb
          have hgt := (isSortedLt_go_mem b bs hyb.2 a h2).1
          omega
      · rw [mem_toFinset_iff]; simp
      · ext z
        simp only [Finset.mem_insert, Finset.mem_erase, mem_toFinset_iff, List.mem_cons]
        constructor
        · rintro (hz | hz)
          · exact Or.inl (Fin.ext hz)
          · refine Or.inr ⟨?_, Or.inr hz⟩
            intro heq
            have hzb : z.val = b := congrArg Fin.val heq
            exact isSortedLt_not_mem_tail b bs hyb (hzb ▸ hz)
        · rintro (rfl | ⟨hzne, hzb | hzbs⟩)
          · exact Or.inl rfl
          · exact absurd (Fin.ext hzb) hzne
          · exact Or.inr hzbs
    · have haeq : a = b := by omega
      subst haeq
      simp only [stepDown, hab, ↓reduceIte]
      have hd_tail : 0 < domDist as bs := by simp only [domDist] at hd; omega
      obtain ⟨hs_t, hdom_t, hd_t, u, v, huv, hunot, hvmem, hset_t⟩ :=
        stepDown_props as bs (isSortedLt_tail a as hxa) (isSortedLt_tail a bs hyb) hdom.2 hd_tail
      have ha_lt_tail : ∀ y ∈ stepDown as bs, a < y := by
        have hdom_all : ∀ (p q : List Nat), domList p q = true → (∀ z ∈ p, a < z) → ∀ z ∈ q, a < z := by
          intro p q
          induction p generalizing q with
          | nil => cases q <;> simp [domList]
          | cons p0 ps ih =>
            cases q with
            | nil => simp [domList]
            | cons q0 qs =>
              intro h1 h2 z hz
              simp only [domList, Bool.and_eq_true, decide_eq_true_eq] at h1
              rcases List.mem_cons.mp hz with rfl | hzs
              · have := h2 p0 (by simp); omega
              · exact ih qs h1.2 (fun w hw => h2 w (by simp [hw])) z hzs
        simp only [isSortedLt, Bool.and_eq_true] at hxa
        exact hdom_all as (stepDown as bs) hdom_t (fun w hw => (isSortedLt_go_mem a as hxa.2 w hw).1)
      have hsort : isSortedLt n (a :: stepDown as bs) = true := by
        simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨halt, ?_⟩
        cases hsd : stepDown as bs with
        | nil => rfl
        | cons y ys =>
          have hys_sort : isSortedLt n (y :: ys) = true := hsd ▸ hs_t
          simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hys_sort
          simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha_lt_tail y (by rw [hsd]; simp), hys_sort.1⟩, hys_sort.2⟩
      have hdom' : domList (a :: as) (a :: stepDown as bs) = true := by simp [domList, hdom_t]
      have hd' : domDist (a :: as) (a :: stepDown as bs) < domDist (a :: as) (a :: bs) := by
        simp only [domDist]; omega
      have ha_lt_u : a < u.val := by
        apply ha_lt_tail u.val
        rw [← mem_toFinset_iff, hset_t]
        exact Finset.mem_insert_self u _
      have ha_lt_v : a < v.val := by have : u.val < v.val := huv; omega
      refine ⟨hsort, hdom', hd', u, v, huv, ?_, ?_, ?_⟩
      · rw [mem_toFinset_iff, List.mem_cons]
        rintro (h1 | h2)
        · omega
        · exact hunot ((mem_toFinset_iff bs u).mpr h2)
      · rw [mem_toFinset_iff, List.mem_cons]
        exact Or.inr ((mem_toFinset_iff bs v).mp hvmem)
      · ext z
        simp only [Finset.mem_insert, Finset.mem_erase, mem_toFinset_iff, List.mem_cons]
        have hzt : z ∈ toFinset n (stepDown as bs) ↔ z = u ∨ (z ≠ v ∧ z ∈ toFinset n bs) := by
          rw [hset_t, Finset.mem_insert, Finset.mem_erase]
        rw [mem_toFinset_iff, mem_toFinset_iff] at hzt
        constructor
        · rintro (hza | hzs)
          · exact Or.inr ⟨fun hzv => by have : z.val = v.val := congrArg Fin.val hzv; omega, Or.inl hza⟩
          · rcases hzt.mp hzs with rfl | ⟨hzv, hzbs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzv, Or.inr hzbs⟩
        · rintro (rfl | ⟨hzv, hza | hzbs⟩)
          · exact Or.inr (hzt.mpr (Or.inl rfl))
          · exact Or.inl hza
          · exact Or.inr (hzt.mpr (Or.inr ⟨hzv, hzbs⟩))

lemma shifted_of_domList {n : Nat} {F : Finset (Finset (Fin n))} (hsh : IsShifted F) :
    ∀ (d : Nat) (xs ys : List Nat),
      domDist xs ys = d → isSortedLt n xs = true → isSortedLt n ys = true →
      domList xs ys = true → toFinset n ys ∈ F → toFinset n xs ∈ F := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro xs ys hd hxs hys hdom hmem
    by_cases h0 : d = 0
    · have heq := domList_eq_of_dist_zero xs ys hdom (hd.trans h0)
      rwa [heq]
    · obtain ⟨hs1, hdom1, hd1, u, v, huv, hunot, hvmem, hset1⟩ :=
        stepDown_props xs ys hxs hys hdom (by omega)
      have hmem1 : toFinset n (stepDown xs ys) ∈ F := by
        rw [hset1]
        exact shift_replace_local hsh hmem huv hunot hvmem
      exact ih (domDist xs (stepDown xs ys)) (hd ▸ hd1) xs (stepDown xs ys) rfl hxs hs1 hdom1 hmem1

def embFin {n m : Nat} (h : n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)⟩

lemma top_notMem_map_embFin {n m : Nat} (h : n < m) (A : Finset (Fin n)) :
    (⟨n, h⟩ : Fin m) ∉ A.map (embFin (by omega)) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ hi
  have : i.val = n := congrArg Fin.val hi
  have := i.isLt; omega

lemma toFinset_map_embFin {n m : Nat} (hnm : n ≤ m) (xs : List Nat)
    (hxs : isSortedLt n xs = true) :
    (toFinset n xs).map (embFin hnm) = toFinset m xs := by
  ext z
  simp only [Finset.mem_map, mem_toFinset_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hz
    have hzlt : z.val < n := isSortedLt_lt xs hxs z.val hz
    exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩

lemma isSortedLt_mono {n m : Nat} (hnm : n ≤ m) :
    ∀ (xs : List Nat), isSortedLt n xs = true → isSortedLt m xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by omega, ?_⟩
    have go_mono : ∀ (p : Nat) (ys : List Nat), isSortedLt.go n p ys = true → isSortedLt.go m p ys = true := by
      intro p ys
      induction ys generalizing p with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro hg
        simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
        exact ⟨⟨hg.1.1, by omega⟩, ih y hg.2⟩
    exact go_mono x xs h.2

private lemma isSortedLt_append_top {n m : Nat} (hnm : n < m) : ∀ (xs : List Nat),
    isSortedLt n xs = true → isSortedLt m (xs ++ [n]) = true
  | [], _ => by simp [isSortedLt, isSortedLt.go, hnm]
  | x :: xs, h => by
    have hxlt : x < n := isSortedLt_lt (x :: xs) h x (by simp)
    simp only [List.cons_append, isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by omega, ?_⟩
    have go_app : ∀ (p : Nat) (ys : List Nat), p < n →
        isSortedLt.go n p ys = true → isSortedLt.go m p (ys ++ [n]) = true := by
      intro p ys
      induction ys generalizing p with
      | nil => intro hp _; simp [isSortedLt.go, hp, hnm]
      | cons y ys ih =>
        intro _ hg
        simp only [List.cons_append, isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
        exact ⟨⟨hg.1.1, by omega⟩, ih y hg.1.2 hg.2⟩
    exact go_app x xs hxlt h.2

private lemma toFinset_append_top {n m : Nat} (hnm : n < m) (xs : List Nat)
    (h : isSortedLt n xs = true) :
    toFinset m (xs ++ [n]) = insert (⟨n, hnm⟩ : Fin m) ((toFinset n xs).map (embFin (by omega))) := by
  ext z
  simp only [mem_toFinset_iff, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (hz | hzn)
    · have hzlt : z.val < n := isSortedLt_lt xs h z.val hz
      exact Or.inr ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext hzn)
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl hi

private lemma domList_append_same : ∀ (xs ys : List Nat) (c : Nat),
    domList xs ys = true → domList (xs ++ [c]) (ys ++ [c]) = true
  | [], [], _, _ => by simp [domList]
  | a :: as, b :: bs, c, h => by
    simp only [domList, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, domList_append_same as bs c h.2⟩
  | [], _ :: _, _, h => by simp [domList] at h
  | _ :: _, [], _, h => by simp [domList] at h

/-- Link shifted-dominance (`shL`): if `xs ≤ ys` componentwise in `Fin n`, then
`insert last ys ∈ F → insert last xs ∈ F`. -/
lemma link_shifted_of_domList {n m : Nat} (hnm : n < m) {F : Finset (Finset (Fin m))}
    (hsh : IsShifted F) {xs ys : List Nat}
    (hxs : isSortedLt n xs = true) (hys : isSortedLt n ys = true)
    (hdom : domList xs ys = true)
    (hmem : insert (⟨n, hnm⟩ : Fin m) ((toFinset n ys).map (embFin (by omega))) ∈ F) :
    insert (⟨n, hnm⟩ : Fin m) ((toFinset n xs).map (embFin (by omega))) ∈ F := by
  rw [← toFinset_append_top hnm xs hxs]
  rw [← toFinset_append_top hnm ys hys] at hmem
  exact shifted_of_domList hsh _ (xs ++ [n]) (ys ++ [n]) rfl
    (isSortedLt_append_top hnm xs hxs) (isSortedLt_append_top hnm ys hys)
    (domList_append_same xs ys n hdom) hmem

/-- Base shifted-dominance (`shM`): if `xs ≤ ys` componentwise in `Fin n`, then
`ys ∈ F → xs ∈ F` (equivalently `xs ∈ M → ys ∈ M`). -/
lemma base_shifted_of_domList {n m : Nat} (hnm : n ≤ m) {F : Finset (Finset (Fin m))}
    (hsh : IsShifted F) {xs ys : List Nat}
    (hxs : isSortedLt n xs = true) (hys : isSortedLt n ys = true)
    (hdom : domList xs ys = true)
    (hmem : (toFinset n ys).map (embFin hnm) ∈ F) :
    (toFinset n xs).map (embFin hnm) ∈ F := by
  rw [toFinset_map_embFin hnm xs hxs]
  rw [toFinset_map_embFin hnm ys hys] at hmem
  exact shifted_of_domList hsh _ xs ys rfl
    (isSortedLt_mono hnm xs hxs) (isSortedLt_mono hnm ys hys) hdom hmem

lemma combosFuel_props : ∀ (rem start k : Nat),
    let n := start + rem
    (∀ xs ∈ combosFuel rem start k, xs.length = k ∧ (∀ y ∈ xs, start ≤ y ∧ y < n) ∧ isSortedLt n xs = true) ∧
    (combosFuel rem start k).Nodup ∧
    (∀ S : Finset (Fin n), #S = k → (∀ v ∈ S, start ≤ v.val) → ∃ xs ∈ combosFuel rem start k, toFinset n xs = S)
  | 0, start, 0 => by
    refine ⟨?_, by simp [combosFuel], ?_⟩
    · intro xs hxs; simp only [combosFuel, List.mem_singleton] at hxs; subst hxs; simp [isSortedLt]
    · intro S hSc _; exact ⟨[], by simp [combosFuel], (Finset.card_eq_zero.mp hSc).symm⟩
  | 0, start, k + 1 => by
    refine ⟨by simp [combosFuel], by simp [combosFuel], ?_⟩
    intro S hSc hSge
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have := hSge v hv; have := v.isLt; omega
  | rem + 1, start, 0 => by
    refine ⟨?_, by simp [combosFuel], ?_⟩
    · intro xs hxs; simp only [combosFuel, List.mem_singleton] at hxs; subst hxs; simp [isSortedLt]
    · intro S hSc _; exact ⟨[], by simp [combosFuel], (Finset.card_eq_zero.mp hSc).symm⟩
  | rem + 1, start, k + 1 => by
    dsimp only
    have hn_eq : start + 1 + rem = start + (rem + 1) := by omega
    have h1 := combosFuel_props rem (start + 1) k
    have h2 := combosFuel_props rem (start + 1) (k + 1)
    dsimp only at h1 h2
    rw [hn_eq] at h1 h2
    obtain ⟨h1_p, h1_nd, h1_surj⟩ := h1
    obtain ⟨h2_p, h2_nd, h2_surj⟩ := h2
    set n := start + (rem + 1)
    have hlt : start < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro xs hxs
      simp only [combosFuel] at hxs
      rcases List.mem_append.mp hxs with ha | hb
      · obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hlen, hbd, hsort⟩ := h1_p ys hys
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨le_refl _, hlt⟩
          · have := hbd y hy'; omega
        · simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hlt, ?_⟩
          cases ys with
          | nil => rfl
          | cons y0 ys0 =>
            simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hsort
            simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
            have := hbd y0 (by simp)
            exact ⟨⟨by omega, hsort.1⟩, hsort.2⟩
      · obtain ⟨hlen, hbd, hsort⟩ := h2_p xs hb
        exact ⟨hlen, fun y hy => by have := hbd y hy; omega, hsort⟩
    · simp only [combosFuel]
      refine List.nodup_append.mpr ⟨h1_nd.map (fun _ _ h => (List.cons.inj h).2), h2_nd, ?_⟩
      intro xs hx1 ys hy2 heq
      subst heq
      obtain ⟨zs, _, rfl⟩ := List.mem_map.mp hx1
      have := (h2_p (start :: zs) hy2).2.1 start (by simp)
      omega
    · intro S hSc hSge
      set sFin : Fin n := ⟨start, hlt⟩
      by_cases hs : sFin ∈ S
      · set S' := S.erase sFin
        have hS'c : #S' = k := by rw [Finset.card_erase_of_mem hs, hSc]; omega
        have hS'ge : ∀ v ∈ S', start + 1 ≤ v.val := by
          intro v hv
          have hvne : v ≠ sFin := (Finset.mem_erase.mp hv).1
          have hvge := hSge v (Finset.mem_erase.mp hv).2
          have : v.val ≠ start := fun h => hvne (Fin.ext h)
          omega
        obtain ⟨ys, hys, hys_eq⟩ := h1_surj S' hS'c hS'ge
        refine ⟨start :: ys, by simp only [combosFuel]; exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨ys, hys, rfl⟩)), ?_⟩
        simp only [toFinset, dif_pos hlt]
        rw [hys_eq, Finset.insert_erase hs]
      · have hSge' : ∀ v ∈ S, start + 1 ≤ v.val := by
          intro v hv
          have hvne : v ≠ sFin := fun h => hs (h ▸ hv)
          have hvge := hSge v hv
          have : v.val ≠ start := fun h => hvne (Fin.ext h)
          omega
        obtain ⟨xs, hxs, hxs_eq⟩ := h2_surj S hSc hSge'
        exact ⟨xs, by simp only [combosFuel]; exact List.mem_append.mpr (Or.inr hxs), hxs_eq⟩

lemma combosFrom_props (n k : Nat) :
    (∀ xs ∈ combos n k, xs.length = k ∧ (∀ y ∈ xs, 0 ≤ y ∧ y < n) ∧ isSortedLt n xs = true) ∧
    (combos n k).Nodup ∧
    (∀ S : Finset (Fin n), #S = k → (∀ v ∈ S, 0 ≤ v.val) → ∃ xs ∈ combos n k, toFinset n xs = S) := by
  have h := combosFuel_props n 0 k
  dsimp only at h
  rw [Nat.zero_add] at h
  exact h

private lemma eq_of_mem_iff_of_pairwise_lt : ∀ {xs ys : List Nat},
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => by have := (hmem y).mpr (by simp); simp at this
  | x :: _, [], _, _, hmem => by have := (hmem x).mp (by simp); simp at this
  | x :: xs, y :: ys, hx, hy, hmem => by
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (hmem x).mp (by simp)
      have hy_in : y ∈ x :: xs := (hmem y).mpr (by simp)
      rcases List.mem_cons.mp hx_in with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp hy_in with h3 | h4
        · exact h3.symm
        · have := hy'.1 x h2; have := hx'.1 y h4; omega
    subst hxy
    congr 1
    refine eq_of_mem_iff_of_pairwise_lt hx'.2 hy'.2 fun z => ?_
    have hz := hmem z
    simp only [List.mem_cons] at hz
    constructor
    · intro hzx
      have hne : z ≠ x := fun h => by have := hx'.1 z hzx; omega
      rcases hz.mp (Or.inr hzx) with rfl | hzy
      · exact (hne rfl).elim
      · exact hzy
    · intro hzy
      have hne : z ≠ x := fun h => by have := hy'.1 z hzy; omega
      rcases hz.mpr (Or.inr hzy) with rfl | hzx
      · exact (hne rfl).elim
      · exact hzx

lemma toFinset_inj_on_sorted {n : Nat} {xs ys : List Nat}
    (hx : isSortedLt n xs = true) (hy : isSortedLt n ys = true)
    (heq : toFinset n xs = toFinset n ys) : xs = ys := by
  have hmem : ∀ z, z ∈ xs ↔ z ∈ ys := by
    intro z
    constructor
    · intro hz
      have hzlt : z < n := isSortedLt_lt xs hx z hz
      have : (⟨z, hzlt⟩ : Fin n) ∈ toFinset n ys := by rw [← heq, mem_toFinset_iff]; exact hz
      exact (mem_toFinset_iff ys _).mp this
    · intro hz
      have hzlt : z < n := isSortedLt_lt ys hy z hz
      have : (⟨z, hzlt⟩ : Fin n) ∈ toFinset n xs := by rw [heq, mem_toFinset_iff]; exact hz
      exact (mem_toFinset_iff xs _).mp this
  exact eq_of_mem_iff_of_pairwise_lt (isSortedLt_strict_chain xs hx) (isSortedLt_strict_chain ys hy) hmem

lemma sum_combos_eq_powersetCard {n k : Nat} (f : Finset (Fin n) → Int) :
    ((combos n k).map (fun xs => f (toFinset n xs))).sum =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S := by
  obtain ⟨hprops, hnd, hsurj⟩ := combosFrom_props n k
  have hnd_map : ((combos n k).map (toFinset n)).Nodup := by
    refine hnd.map_on ?_
    intro xs hxs ys hys heq
    exact toFinset_inj_on_sorted (hprops xs hxs).2.2 (hprops ys hys).2.2 heq
  change ((combos n k).map (f ∘ toFinset n)).sum = _
  rw [← List.map_map, ← List.sum_toFinset _ hnd_map]
  congr 1
  ext S
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    rw [card_toFinset_of_isSortedLt xs (hprops xs hxs).2.2, (hprops xs hxs).1]
  · intro hSc
    exact hsurj S hSc (fun _ _ => Nat.zero_le _)

/- ### 3. General `(s + 1)`-Way Hall Criterion & Forcing Soundness (`∀ r ≥ 2, s ≥ 1`) -/

/-- Prefix Hall condition for weighted sorted sets `groups : List (List Nat × Nat)` on `Fin nB`:
`∀ v < nB, ∑_{(S, w) ∈ groups} w * |S ∩ [0, v]| ≤ v + 1`. -/
def HallCond (nB : Nat) (groups : List (List Nat × Nat)) : Prop :=
  ∀ v < nB, (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ v)))).sum ≤ v + 1

private lemma countP_le_zero_of_ge (v : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, v < x) → xs.countP (fun x => decide (x ≤ v)) = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : ¬ x ≤ v := by have := h x (by simp); omega
    simp [hx, countP_le_zero_of_ge v xs (fun y hy => h y (by simp [hy]))]

private lemma hallStep_props (v : Nat) : ∀ (acc : Nat) (groups : List (List Nat × Nat)),
    (∀ g ∈ groups, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v ≤ x) →
    let p := hallStep v acc groups
    (∀ g ∈ p.2, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v + 1 ≤ x) ∧
    p.1 = acc + (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ v)))).sum ∧
    (∀ u, v ≤ u →
      p.1 + (p.2.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ u)))).sum =
        acc + (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ u)))).sum)
  | acc, [], _ => by simp [hallStep]
  | acc, ([], w) :: rest, h => by
    have hrest : ∀ g ∈ rest, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v ≤ x :=
      fun g hg => h g (by simp [hg])
    have ih := hallStep_props v acc rest hrest
    simpa [hallStep] using ih
  | acc, (x :: xs, w) :: rest, h => by
    have hhead := h (x :: xs, w) (by simp)
    have hpw := List.pairwise_cons.mp hhead.1
    have hxge : v ≤ x := hhead.2 x (by simp)
    have hrest : ∀ g ∈ rest, g.1.Pairwise (· < ·) ∧ ∀ y ∈ g.1, v ≤ y :=
      fun g hg => h g (by simp [hg])
    simp only [hallStep]
    by_cases hxv : (x == v) = true
    · have hxeq : x = v := by simpa using hxv
      subst hxeq
      simp only [hxv, ↓reduceIte]
      have ih := hallStep_props x (acc + w) rest hrest
      have hxs_gt : ∀ y ∈ xs, x + 1 ≤ y := fun y hy => by have := hpw.1 y hy; omega
      have hcnt0 : xs.countP (fun y => decide (y ≤ x)) = 0 :=
        countP_le_zero_of_ge x xs (fun y hy => hpw.1 y hy)
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hpw.2, hxs_gt⟩
        · exact ih.1 g hg'
      · rw [ih.2.1]
        simp only [List.map_cons, List.sum_cons, List.countP_cons, le_refl, decide_true, ↓reduceIte, hcnt0]
        ring
      · intro u hu
        have ihu := ih.2.2 u hu
        simp only [List.map_cons, List.sum_cons, List.countP_cons, hu, decide_true, ↓reduceIte]
        rw [mul_add, mul_one]
        omega
    · have hxne : x ≠ v := by simpa using hxv
      have hxgt : v + 1 ≤ x := by omega
      simp only [hxv, Bool.false_eq_true, ↓reduceIte]
      have ih := hallStep_props v acc rest hrest
      have hall_gt : ∀ y ∈ x :: xs, v + 1 ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxgt
        · have := hpw.1 y hy'; omega
      have hcnt0 : (x :: xs).countP (fun y => decide (y ≤ v)) = 0 :=
        countP_le_zero_of_ge v (x :: xs) (fun y hy => by have := hall_gt y hy; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hhead.1, hall_gt⟩
        · exact ih.1 g hg'
      · rw [ih.2.1]
        simp only [List.map_cons, List.sum_cons, hcnt0, mul_zero, zero_add]
      · intro u hu
        have ihu := ih.2.2 u hu
        simp only [List.map_cons, List.sum_cons]
        omega

private lemma hallLoop_sound : ∀ (rem v acc : Nat) (groups : List (List Nat × Nat)),
    (∀ g ∈ groups, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v ≤ x) →
    hallLoop v rem acc groups = true →
    ∀ u, v ≤ u → u < v + rem →
      acc + (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ u)))).sum ≤ u + 1
  | 0, _, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, v, acc, groups, hg, hloop, u, hvu, hult => by
    simp only [hallLoop] at hloop
    have hstep := hallStep_props v acc groups hg
    set p := hallStep v acc groups
    by_cases hle : p.1 ≤ v + 1
    · simp only [hle, ↓reduceIte] at hloop
      by_cases huv : u = v
      · subst huv
        rw [← hstep.2.1]
        exact hle
      · have ih := hallLoop_sound rem (v + 1) p.1 p.2 hstep.1 hloop u (by omega) (by omega)
        have heq := hstep.2.2 u hvu
        omega
    · simp [hle] at hloop

/-- `checkHall nB groups = true` implies `HallCond nB groups` for strictly-sorted lists `< nB`. -/
lemma checkHall_sound {nB : Nat} {groups : List (List Nat × Nat)}
    (hsort : ∀ g ∈ groups, isSortedLt nB g.1 = true)
    (hchk : checkHall nB groups = true) :
    HallCond nB groups := by
  intro v hv
  have h := hallLoop_sound nB 0 0 groups
    (fun g hg => ⟨isSortedLt_strict_chain g.1 (hsort g hg), fun _ _ => Nat.zero_le _⟩)
    hchk v (Nat.zero_le _) (by omega)
  simpa using h

/-- Expand weighted groups `(S, w)` into `w` copies of `S`. -/
def expandGroups : List (List Nat × Nat) → List (List Nat)
  | [] => []
  | (S, w) :: rest => List.replicate w S ++ expandGroups rest

lemma expandGroups_length : ∀ (gs : List (List Nat × Nat)),
    (expandGroups gs).length = (gs.map Prod.snd).sum
  | [] => rfl
  | (_, _) :: rest => by simp [expandGroups, expandGroups_length rest]

lemma expandGroups_mem : ∀ {gs : List (List Nat × Nat)} {S : List Nat},
    S ∈ expandGroups gs → ∃ w, (S, w) ∈ gs ∧ 0 < w
  | [], _, h => by simp [expandGroups] at h
  | (A, w) :: rest, S, h => by
    simp only [expandGroups, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨hw, rfl⟩ | hrest
    · exact ⟨w, by simp, by omega⟩
    · obtain ⟨w', hm', hpos⟩ := expandGroups_mem hrest
      exact ⟨w', by simp [hm'], hpos⟩

lemma expandGroups_countP_sum (v : Nat) : ∀ (gs : List (List Nat × Nat)),
    ((expandGroups gs).map (fun S => S.countP (fun x => decide (x ≤ v)))).sum =
      (gs.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ v)))).sum
  | [] => rfl
  | (S, w) :: rest => by
    simp only [expandGroups, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons,
      expandGroups_countP_sum v rest]

lemma expandGroups_len_sum : ∀ (gs : List (List Nat × Nat)),
    ((expandGroups gs).map List.length).sum = (gs.map (fun g => g.2 * g.1.length)).sum
  | [] => rfl
  | (S, w) :: rest => by
    simp only [expandGroups, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons,
      expandGroups_len_sum rest]

private lemma countP_eq_card_filter_toFinset {nB : Nat} (xs : List Nat)
    (hxs : isSortedLt nB xs = true) (v : Nat) :
    xs.countP (fun x => decide (x ≤ v)) = #((toFinset nB xs).filter (fun z : Fin nB => z.val ≤ v)) := by
  induction xs with
  | nil => simp [toFinset]
  | cons x xs ih =>
    have hxlt : x < nB := isSortedLt_lt (x :: xs) hxs x (by simp)
    have htail := isSortedLt_tail x xs hxs
    have hnot : (⟨x, hxlt⟩ : Fin nB) ∉ toFinset nB xs := by
      rw [mem_toFinset_iff]; exact isSortedLt_not_mem_tail x xs hxs
    simp only [List.countP_cons, toFinset, dif_pos hxlt, Finset.filter_insert]
    rw [ih htail]
    by_cases hxv : x ≤ v
    · have hnot' : (⟨x, hxlt⟩ : Fin nB) ∉ (toFinset nB xs).filter (fun z : Fin nB => z.val ≤ v) :=
        fun hm => hnot (Finset.mem_filter.mp hm).1
      simp only [hxv, decide_true, ↓reduceIte, Finset.card_insert_of_notMem hnot']
    · simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private lemma list_sum_map_eq_finset_sum {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private lemma domList_of_forall_getElem : ∀ (xs ys : List Nat),
    xs.length = ys.length →
    (∀ (p : Nat) (hpx : p < xs.length) (hpy : p < ys.length), xs[p]'hpx ≤ ys[p]'hpy) →
    domList xs ys = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hle => by
    simp only [domList, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hle 0 (by simp) (by simp), domList_of_forall_getElem xs ys (by simp at hlen; omega) ?_⟩
    intro p hpx hpy
    exact hle (p + 1) (by simp; omega) (by simp; omega)

/-- **General Hall Disjoint Down-Sets Lemma (`hall_exists_disjoint_down`):**
For any `nB` and any list `sets` of strictly-sorted lists `< nB` satisfying the Hall prefix
condition `∀ v < nB, ∑_i |S_i ∩ [0, v]| ≤ v + 1`, with total cardinality `K = ∑_i |S_i|`,
we have `K ≤ nB` and there exists a family `T : Fin sets.length → List Nat` of pairwise disjoint
strictly-sorted lists `< K` such that `T i` has the same length as `sets[i]` and `domList (T i) sets[i] = true`. -/
theorem hall_exists_disjoint_down {nB : Nat} (sets : List (List Nat))
    (hsort : ∀ S ∈ sets, isSortedLt nB S = true)
    (hhall : ∀ v < nB, (sets.map (fun S => S.countP (fun x => decide (x ≤ v)))).sum ≤ v + 1) :
    let K := (sets.map List.length).sum
    K ≤ nB ∧
    ∃ T : Fin sets.length → List Nat,
      (∀ i, isSortedLt K (T i) = true) ∧
      (∀ i, (T i).length = sets[i.val].length) ∧
      (∀ i, domList (T i) sets[i.val] = true) ∧
      (∀ i j, i ≠ j → Disjoint (toFinset K (T i)) (toFinset K (T j))) := by
  intro K
  set m := sets.length
  by_cases hm : m = 0
  · have hsets : sets = [] := List.eq_nil_of_length_eq_zero hm
    subst hsets
    refine ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hm_pos : 0 < m := by omega
  have hK_le : K ≤ nB := by
    by_cases hnB : nB = 0
    · subst hnB
      have hall0 : ∀ S ∈ sets, S.length = 0 := by
        intro S hS
        cases S with
        | nil => rfl
        | cons x _ => have := isSortedLt_lt _ (hsort _ hS) x (by simp); omega
      have hK0 : K = 0 := by
        dsimp only [K]
        have : sets.map List.length = List.replicate sets.length 0 :=
          List.eq_replicate_iff.mpr ⟨by simp, fun y hy => by
            obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hy; exact hall0 S hS⟩
        rw [this]; simp
      omega
    · have hlast := hhall (nB - 1) (by omega)
      have hceq : ∀ S ∈ sets, S.countP (fun x => decide (x ≤ nB - 1)) = S.length := by
        intro S hS
        rw [List.countP_eq_length]
        intro x hx
        have := isSortedLt_lt S (hsort S hS) x hx
        simp; omega
      have hmap : sets.map (fun S => S.countP (fun x => decide (x ≤ nB - 1))) = sets.map List.length :=
        List.map_congr_left hceq
      rw [hmap] at hlast
      dsimp only [K]; omega
  -- Encode tagged elements `(v, i)` (`v ∈ sets[i]`) as `v * m + i.val : ℕ`.
  let P : Finset ℕ :=
    (Finset.univ : Finset (Fin m)).biUnion fun i =>
      (toFinset nB sets[i.val]).image (fun v : Fin nB => v.val * m + i.val)
  have hP_mem : ∀ c : ℕ, c ∈ P ↔ ∃ (i : Fin m) (v : Fin nB), v ∈ toFinset nB sets[i.val] ∧ c = v.val * m + i.val := by
    intro c
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, v, hv, rfl⟩; exact ⟨i, v, hv, rfl⟩
    · rintro ⟨i, v, hv, rfl⟩; exact ⟨i, v, hv, rfl⟩
  have hdiv_enc : ∀ a b, b < m → (a * m + b) / m = a := fun a b hb => by
    rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hP_card : #P = K := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ i : Fin m, #((toFinset nB sets[i.val]).image (fun v : Fin nB => v.val * m + i.val)) = sets[i.val].length := by
        intro i
        rw [Finset.card_image_of_injective]
        · exact card_toFinset_of_isSortedLt sets[i.val] (hsort _ (List.getElem_mem i.isLt))
        · intro a b hab
          have : a.val = b.val := by
            have := congrArg (· / m) hab
            rwa [hdiv_enc a.val i.val i.isLt, hdiv_enc b.val i.val i.isLt] at this
          exact Fin.ext this
      simp_rw [hterm]
      exact (list_sum_map_eq_finset_sum sets List.length).symm
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hci hcj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hci
      obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hcj
      have hmod := congrArg (· % m) hab
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact hij (Fin.ext hmod.symm)
  let L : List ℕ := P.sort (· ≤ ·)
  have hL_len : L.length = K := by rw [Finset.length_sort, hP_card]
  have hL_mem : ∀ c, c ∈ L ↔ c ∈ P := fun c => Finset.mem_sort (· ≤ ·)
  have hL_pw : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort P (· ≤ ·)
    have hne := List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup P (· ≤ ·))
    exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  -- Key Hall bound: for every `k < K`, `k ≤ L[k] / m`.
  have hL_hall : ∀ (k : Nat) (hk : k < L.length), k ≤ L[k]'hk / m := by
    intro k hk
    set c := L[k]'hk
    set v := c / m
    have hcP : c ∈ P := (hL_mem c).mp (List.getElem_mem hk)
    obtain ⟨i0, v0, hv0, hc_eq⟩ := (hP_mem c).mp hcP
    have hv_eq : v = v0.val := by
      dsimp only [v]
      rw [hc_eq, hdiv_enc v0.val i0.val i0.isLt]
    have hv_lt : v < nB := hv_eq ▸ v0.isLt
    -- Every `j ≤ k` has `L[j] ∈ P` and `L[j] / m ≤ v`.
    let Q := P.filter (fun x => x / m ≤ v)
    have hk1_le_Q : k + 1 ≤ #Q := by
      let f : Fin (k + 1) → ℕ := fun j => L[j.val]'(by omega)
      have hf_inj : Function.Injective f := by
        intro j1 j2 heq
        by_contra hne
        have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by
          have : j1.val ≠ j2.val := fun h => hne (Fin.ext h); omega
        rcases hlt_or with hlt | hlt
        · have := List.pairwise_iff_getElem.mp hL_pw j1.val j2.val (by omega) (by omega) hlt
          dsimp [f] at heq; omega
        · have := List.pairwise_iff_getElem.mp hL_pw j2.val j1.val (by omega) (by omega) hlt
          dsimp [f] at heq; omega
      have hf_mem : ∀ j : Fin (k + 1), f j ∈ Q := by
        intro j
        rw [Finset.mem_filter]
        refine ⟨(hL_mem _).mp (List.getElem_mem _), ?_⟩
        by_cases hjk : j.val = k
        · simp [f, hjk, c, v]
        · have hlt := List.pairwise_iff_getElem.mp hL_pw j.val k (by omega) hk (by omega)
          exact Nat.div_le_div_right (le_of_lt hlt)
      calc k + 1 = #(Finset.univ : Finset (Fin (k + 1))) := by simp
        _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ #Q := Finset.card_le_card (fun x hx => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem j)
    have hQ_le : #Q ≤ (sets.map (fun S => S.countP (fun x => decide (x ≤ v)))).sum := by
      rw [list_sum_map_eq_finset_sum]
      have hQ_sub : Q ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun i =>
          ((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)).image (fun z => z.val * m + i.val)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨i, z, hz, rfl⟩ := (hP_mem x).mp hx.1
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩⟩
        have hdiv : (z.val * m + i.val) / m = z.val := hdiv_enc z.val i.val i.isLt
        omega
      calc #Q ≤ #((Finset.univ : Finset (Fin m)).biUnion (fun i =>
              ((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)).image (fun z => z.val * m + i.val))) :=
            Finset.card_le_card hQ_sub
        _ ≤ ∑ i : Fin m, #(((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)).image (fun z => z.val * m + i.val)) :=
            Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m, #((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)) :=
            Finset.sum_le_sum (fun i _ => Finset.card_image_le)
        _ = ∑ i : Fin m, sets[i.val].countP (fun x => decide (x ≤ v)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (countP_eq_card_filter_toFinset sets[i.val] (hsort _ (List.getElem_mem i.isLt)) v).symm
    have hhallv := hhall v hv_lt
    omega
  -- Define `T i` as all positions `k < K` in `L` with `L[k] % m = i.val`.
  let T : Fin m → List Nat := fun i =>
    (List.range K).filter (fun k => if h : k < L.length then decide (L[k]'h % m = i.val) else false)
  have hT_mem : ∀ (i : Fin m) (k : Nat), k ∈ T i ↔ ∃ (hk : k < L.length), L[k]'hk % m = i.val := by
    intro i k
    simp only [T, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hkK, hcond⟩
      have hkL : k < L.length := by omega
      simp only [hkL, ↓reduceDIte, decide_eq_true_eq] at hcond
      exact ⟨hkL, hcond⟩
    · rintro ⟨hkL, hmod⟩
      refine ⟨by omega, ?_⟩
      simp [hkL, hmod]
  have hT_pw : ∀ i : Fin m, (T i).Pairwise (· < ·) := fun i =>
    (List.pairwise_lt_range).filter _
  have hT_sort : ∀ i : Fin m, isSortedLt K (T i) = true := by
    intro i
    refine isSortedLt_of_pairwise_lt (T i) (hT_pw i) ?_
    intro k hk
    obtain ⟨hkL, _⟩ := (hT_mem i k).mp hk
    omega
  have hT_disj : ∀ i j : Fin m, i ≠ j → Disjoint (toFinset K (T i)) (toFinset K (T j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    rw [mem_toFinset_iff] at hki hkj
    obtain ⟨hk1, hm1⟩ := (hT_mem i k.val).mp hki
    obtain ⟨hk2, hm2⟩ := (hT_mem j k.val).mp hkj
    exact hij (Fin.ext (by rw [← hm1, hm2]))
  -- Show `(T i).map (fun k => L[k]! / m) = sets[i.val]` to get length and dominance!
  have hT_map_eq : ∀ i : Fin m, (T i).map (fun k => if h : k < L.length then L[k]'h / m else 0) = sets[i.val] := by
    intro i
    set f : Nat → Nat := fun k => if h : k < L.length then L[k]'h / m else 0
    have hmap_pw : ((T i).map f).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (hT_pw i)
      intro k1 k2 hk1 hk2 hlt
      obtain ⟨hk1L, hm1⟩ := (hT_mem i k1).mp hk1
      obtain ⟨hk2L, hm2⟩ := (hT_mem i k2).mp hk2
      simp only [f, hk1L, hk2L, ↓reduceDIte]
      have hLlt := List.pairwise_iff_getElem.mp hL_pw k1 k2 hk1L hk2L hlt
      have hdiv1 := Nat.div_add_mod (L[k1]'hk1L) m
      have hdiv2 := Nat.div_add_mod (L[k2]'hk2L) m
      have : m * (L[k1]'hk1L / m) < m * (L[k2]'hk2L / m) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hmem_iff : ∀ z, z ∈ (T i).map f ↔ z ∈ sets[i.val] := by
      intro z
      simp only [List.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨hkL, hmod⟩ := (hT_mem i k).mp hk
        simp only [f, hkL, ↓reduceDIte]
        have hcP : L[k]'hkL ∈ P := (hL_mem _).mp (List.getElem_mem hkL)
        obtain ⟨j, v, hv, hceq⟩ := (hP_mem _).mp hcP
        have hji : j.val = i.val := by
          have := congrArg (· % m) hceq
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt] at this
          omega
        have hjeq : j = i := Fin.ext hji
        subst hjeq
        have hdiv : L[k]'hkL / m = v.val := by
          rw [hceq, hdiv_enc v.val j.val j.isLt]
        rw [hdiv]
        exact (mem_toFinset_iff sets[j.val] v).mp hv
      · intro hz
        have hsi := hsort _ (List.getElem_mem i.isLt)
        have hzlt : z < nB := isSortedLt_lt sets[i.val] hsi z hz
        have hzm : (⟨z, hzlt⟩ : Fin nB) ∈ toFinset nB sets[i.val] := (mem_toFinset_iff _ _).mpr hz
        have hcL : z * m + i.val ∈ L :=
          (hL_mem _).mpr ((hP_mem _).mpr ⟨i, ⟨z, hzlt⟩, hzm, rfl⟩)
        obtain ⟨k, hkL, hk_eq⟩ := List.getElem_of_mem hcL
        refine ⟨k, (hT_mem i k).mpr ⟨hkL, ?_⟩, ?_⟩
        · rw [hk_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · simp only [f, hkL, ↓reduceDIte, hk_eq]
          exact hdiv_enc z i.val i.isLt
    exact eq_of_mem_iff_of_pairwise_lt hmap_pw
      (isSortedLt_strict_chain sets[i.val] (hsort _ (List.getElem_mem i.isLt))) hmem_iff
  have hT_len : ∀ i : Fin m, (T i).length = sets[i.val].length := by
    intro i
    have h := congrArg List.length (hT_map_eq i)
    simpa using h
  have hT_dom : ∀ i : Fin m, domList (T i) sets[i.val] = true := by
    intro i
    refine domList_of_forall_getElem (T i) sets[i.val] (hT_len i) ?_
    intro p hpx hpy
    have hmeq := hT_map_eq i
    have hget : sets[i.val][p]'hpy =
        ((T i).map (fun k => if h : k < L.length then L[k]'h / m else 0))[p]'(by simpa using hpx) := by
      simp_rw [hmeq]
    rw [hget, List.getElem_map]
    have hmem : (T i)[p]'hpx ∈ T i := List.getElem_mem hpx
    obtain ⟨hkL, _⟩ := (hT_mem i _).mp hmem
    simp only [hkL, ↓reduceDIte]
    exact hL_hall _ hkL
  exact ⟨hK_le, T, hT_sort, hT_len, hT_dom, hT_disj⟩

private lemma map_embFin_disjoint {n m : Nat} (hnm : n ≤ m) {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (A.map (embFin hnm)) (B.map (embFin hnm)) := by
  rw [Finset.disjoint_left] at h ⊢
  intro z hz1 hz2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz1
  obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hz2
  have : j = i := (embFin hnm).injective hji
  subst this; exact h hi hj

/-- **General `(s + 1)`-Way Hall Forcing Soundness (`general_forcing_sound`, `∀ r ≥ 2, s ≥ 1`):**
For any shifted `r`-uniform `F` on `Fin ((s + 1) * r)` with `¬ F.HasHypergraphMatching (s + 1)`,
any link `e` (strictly sorted `< nB`, length `r - 1`), any `a ≥ 1`, and any list `As` of
`(A_j, b_j)` (strictly sorted `< nB`, length `r`, `b_j ≥ 1`) with `a + ∑ b_j = s + 1` and
`HallCond nB ((e, a) :: As)`:
if `insert last e ∈ F`, then `∃ (A, b) ∈ As, A ∉ F`! -/
theorem general_forcing_sound {r s : Nat} (hr : 2 ≤ r) (_hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e : List Nat} (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    {a : Nat} (ha : 1 ≤ a) {As : List (List Nat × Nat)}
    (hAs_valid : ∀ g ∈ As, isSortedLt ((s + 1) * r - 1) g.1 = true ∧ g.1.length = r ∧ 1 ≤ g.2)
    (hsum : a + (As.map Prod.snd).sum = s + 1)
    (hhall : HallCond ((s + 1) * r - 1) ((e, a) :: As))
    (heF : insert (⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r))
      ((toFinset ((s + 1) * r - 1) e).map (embFin (by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∈ F) :
    ∃ g ∈ As, (toFinset ((s + 1) * r - 1) g.1).map (embFin (by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega)) ∉ F := by
  by_contra hAllIn
  push Not at hAllIn
  let n := (s + 1) * r
  have hn_pos : 1 ≤ n := Nat.mul_pos (Nat.succ_pos s) (by omega)
  let nB := n - 1
  have hnB_lt : nB < n := by omega
  let last : Fin n := ⟨nB, hnB_lt⟩
  let gs : List (List Nat × Nat) := (e, a) :: As
  let sets : List (List Nat) := expandGroups gs
  have hsets_len : sets.length = s + 1 := by
    dsimp only [sets, gs]; rw [expandGroups_length]; simp [hsum]
  have hsets_sort : ∀ S ∈ sets, isSortedLt nB S = true := by
    intro S hS
    obtain ⟨w, hmem, _⟩ := expandGroups_mem hS
    rcases List.mem_cons.mp hmem with h1 | h2
    · injection h1 with hSe _; subst hSe; exact he_sort
    · exact (hAs_valid (S, w) h2).1
  have hsets_hall : ∀ v < nB, (sets.map (fun S => S.countP (fun x => decide (x ≤ v)))).sum ≤ v + 1 := by
    intro v hv
    dsimp only [sets]
    rw [expandGroups_countP_sum v gs]
    exact hhall v hv
  obtain ⟨hK_le, T, hT_sort, hT_len, hT_dom, hT_disj⟩ :=
    hall_exists_disjoint_down sets hsets_sort hsets_hall
  let K := (sets.map List.length).sum
  have hAs_len_sum : (As.map (fun g => g.2 * g.1.length)).sum = (As.map Prod.snd).sum * r := by
    have : As.map (fun g => g.2 * g.1.length) = (As.map Prod.snd).map (· * r) := by
      rw [List.map_map]
      refine List.map_congr_left fun g hg => ?_
      simp [(hAs_valid g hg).2.1]
    rw [this, List.sum_map_mul_right, List.map_id']
  have hK_eq : K = nB + 1 - a := by
    dsimp only [K, sets, gs]
    rw [expandGroups_len_sum, List.map_cons, List.sum_cons, hAs_len_sum, he_len]
    have ha_le : a ≤ s + 1 := by omega
    have hmul : a * (r - 1) + (As.map Prod.snd).sum * r = (a + (As.map Prod.snd).sum) * r - a := by
      have : a * (r - 1) + a = a * r := by
        calc a * (r - 1) + a = a * ((r - 1) + 1) := by ring
          _ = a * r := by rw [show r - 1 + 1 = r by omega]
      have : (a + (As.map Prod.snd).sum) * r = a * r + (As.map Prod.snd).sum * r := by ring
      omega
    rw [hmul, hsum]
    dsimp only [nB, n]
    omega
  have ha_le_n : a ≤ n := by
    have : s + 1 ≤ (s + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [n]; omega
  have hK_add : K + a = n := by dsimp only [nB] at hK_eq; omega
  -- Helper: identify `sets[idx]` for `idx < a` vs `a ≤ idx`.
  have hsets_lt_a : ∀ (idx : Fin sets.length), idx.val < a → sets[idx.val] = e := by
    intro idx hlt
    simp only [sets, gs, expandGroups]
    rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
  have hsets_ge_a : ∀ (idx : Fin sets.length), a ≤ idx.val → ∃ g ∈ As, sets[idx.val] = g.1 := by
    intro idx hge
    have hmem : sets[idx.val] ∈ expandGroups As := by
      have heq : sets[idx.val] = (List.replicate a e ++ expandGroups As)[idx.val]'(by simpa [sets, gs, expandGroups] using idx.isLt) := rfl
      rw [heq, List.getElem_append_right (by simp [hge])]
      exact List.getElem_mem _
    obtain ⟨w, hgw, _⟩ := expandGroups_mem hmem
    exact ⟨(sets[idx.val], w), hgw, rfl⟩
  -- Build the `(s + 1)`-matching `E : Fin sets.length → Finset (Fin n)`.
  let E : Fin sets.length → Finset (Fin n) := fun idx =>
    if idx.val = 0 then
      insert last ((toFinset nB (T idx)).map (embFin hnB_lt.le))
    else if h : idx.val < a then
      insert (⟨K + idx.val - 1, by omega⟩ : Fin n) ((toFinset nB (T idx)).map (embFin hnB_lt.le))
    else
      (toFinset nB (T idx)).map (embFin hnB_lt.le)
  have hT_sort_nB : ∀ idx, isSortedLt nB (T idx) = true := fun idx =>
    isSortedLt_mono hK_le (T idx) (hT_sort idx)
  have hT_lt_K : ∀ (idx : Fin sets.length) (z : Fin n),
      z ∈ (toFinset nB (T idx)).map (embFin hnB_lt.le) → z.val < K := by
    intro idx z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact isSortedLt_lt (T idx) (hT_sort idx) x.val ((mem_toFinset_iff _ x).mp hx)
  have hE_mem : ∀ idx : Fin sets.length, E idx ∈ F := by
    intro idx
    dsimp only [E]
    by_cases h0 : idx.val = 0
    · rw [if_pos h0]
      have hse : sets[idx.val] = e := hsets_lt_a idx (by omega)
      have hdom : domList (T idx) e = true := hse ▸ hT_dom idx
      exact link_shifted_of_domList hnB_lt hsh (hT_sort_nB idx) he_sort hdom heF
    · rw [if_neg h0]
      by_cases hlt : idx.val < a
      · rw [dif_pos hlt]
        have hse : sets[idx.val] = e := hsets_lt_a idx hlt
        have hdom : domList (T idx) e = true := hse ▸ hT_dom idx
        have hbase := link_shifted_of_domList hnB_lt hsh (hT_sort_nB idx) he_sort hdom heF
        let u : Fin n := ⟨K + idx.val - 1, by omega⟩
        have hu_lt : u < last := show u.val < last.val by dsimp only [u, last, nB]; omega
        have hu_not : u ∉ insert last ((toFinset nB (T idx)).map (embFin hnB_lt.le)) := by
          simp only [Finset.mem_insert, not_or]
          refine ⟨hu_lt.ne, fun hm => ?_⟩
          have := hT_lt_K idx u hm; dsimp [u] at this; omega
        have hsh1 := shift_replace_local hsh hbase hu_lt hu_not (Finset.mem_insert_self _ _)
        rwa [Finset.erase_insert (top_notMem_map_embFin hnB_lt (toFinset nB (T idx)))] at hsh1
      · rw [dif_neg hlt]
        obtain ⟨g, hgAs, hsg⟩ := hsets_ge_a idx (by omega)
        have hdom : domList (T idx) g.1 = true := hsg ▸ hT_dom idx
        exact base_shifted_of_domList hnB_lt.le hsh (hT_sort_nB idx) (hAs_valid g hgAs).1 hdom (hAllIn g hgAs)
  have hE_ne : ∀ idx : Fin sets.length, (E idx).Nonempty := by
    intro idx
    dsimp only [E]
    split_ifs with h0 hlt
    · exact Finset.insert_nonempty _ _
    · exact Finset.insert_nonempty _ _
    · obtain ⟨g, hgAs, hsg⟩ := hsets_ge_a idx (by omega)
      apply Finset.card_pos.mp
      rw [Finset.card_map, card_toFinset_of_isSortedLt (T idx) (hT_sort_nB idx), hT_len idx, hsg,
        (hAs_valid g hgAs).2.1]
      omega
  have hE_disj : ∀ i j : Fin sets.length, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    have hbase_disj : Disjoint ((toFinset nB (T i)).map (embFin hnB_lt.le))
        ((toFinset nB (T j)).map (embFin hnB_lt.le)) := by
      have hK_disj := hT_disj i j hij
      rw [Finset.disjoint_left] at hK_disj ⊢
      intro z hzi hzj
      obtain ⟨xi, hxi, rfl⟩ := Finset.mem_map.mp hzi
      obtain ⟨xj, hxj, hxij⟩ := Finset.mem_map.mp hzj
      have hveq : xi.val = xj.val := (congrArg Fin.val ((embFin hnB_lt.le).injective hxij)).symm
      have hxiK : xi.val < K := isSortedLt_lt (T i) (hT_sort i) xi.val ((mem_toFinset_iff _ _).mp hxi)
      exact hK_disj (a := ⟨xi.val, hxiK⟩)
        ((mem_toFinset_iff (T i) _).mpr ((mem_toFinset_iff (T i) xi).mp hxi))
        ((mem_toFinset_iff (T j) _).mpr (hveq ▸ (mem_toFinset_iff (T j) xj).mp hxj))
    rw [Finset.disjoint_left]
    intro z hzi hzj
    dsimp only [E] at hzi hzj
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact hij (Fin.ext (by omega))
    · rw [if_pos hi0, Finset.mem_insert] at hzi
      rw [if_neg hj0] at hzj
      by_cases hjlt : j.val < a
      · rw [dif_pos hjlt, Finset.mem_insert] at hzj
        rcases hzi with rfl | hzi <;> rcases hzj with hzj | hzj
        · have := congrArg Fin.val hzj; dsimp only [last, nB, n] at this hK_eq; omega
        · have := hT_lt_K j last hzj; dsimp only [last, nB, n] at this hK_eq; omega
        · have := hT_lt_K i z hzi; have := congrArg Fin.val hzj; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hjlt] at hzj
        rcases hzi with rfl | hzi
        · have := hT_lt_K j last hzj; dsimp only [last, nB, n] at this hK_eq; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
    · rw [if_neg hi0] at hzi
      rw [if_pos hj0, Finset.mem_insert] at hzj
      by_cases hilt : i.val < a
      · rw [dif_pos hilt, Finset.mem_insert] at hzi
        rcases hzi with hzi | hzi <;> rcases hzj with rfl | hzj
        · have := congrArg Fin.val hzi; dsimp only [last, nB, n] at this hK_eq; omega
        · have := hT_lt_K j z hzj; have := congrArg Fin.val hzi; dsimp at this; omega
        · have := hT_lt_K i last hzi; dsimp only [last, nB, n] at this hK_eq; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hilt] at hzi
        rcases hzj with rfl | hzj
        · have := hT_lt_K i last hzi; dsimp only [last, nB, n] at this hK_eq; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
    · rw [if_neg hi0] at hzi
      rw [if_neg hj0] at hzj
      by_cases hilt : i.val < a <;> by_cases hjlt : j.val < a
      · rw [dif_pos hilt, Finset.mem_insert] at hzi
        rw [dif_pos hjlt, Finset.mem_insert] at hzj
        rcases hzi with hzi | hzi <;> rcases hzj with hzj | hzj
        · have h1 := congrArg Fin.val hzi; have h2 := congrArg Fin.val hzj
          dsimp at h1 h2
          exact hij (Fin.ext (by omega))
        · have := hT_lt_K j z hzj; have := congrArg Fin.val hzi; dsimp at this; omega
        · have := hT_lt_K i z hzi; have := congrArg Fin.val hzj; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_pos hilt, Finset.mem_insert] at hzi
        rw [dif_neg hjlt] at hzj
        rcases hzi with hzi | hzi
        · have := hT_lt_K j z hzj; have := congrArg Fin.val hzi; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hilt] at hzi
        rw [dif_pos hjlt, Finset.mem_insert] at hzj
        rcases hzj with hzj | hzj
        · have := hT_lt_K i z hzi; have := congrArg Fin.val hzj; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hilt] at hzi
        rw [dif_neg hjlt] at hzj
        exact Finset.disjoint_left.mp hbase_disj hzi hzj
  have hE_inj : Function.Injective E := by
    intro i j heq
    by_contra hne
    have hd := hE_disj i j hne
    rw [heq, Finset.disjoint_self_iff_empty] at hd
    exact (hE_ne j).ne_empty hd
  apply hM
  refine ⟨Finset.univ.image E, ?_, ?_, ?_⟩
  · intro X hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact hE_mem i
  · rw [Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin, hsets_len]
  · rw [Finset.coe_image]
    rintro X ⟨i, _, rfl⟩ Y ⟨j, _, rfl⟩ hXY
    exact hE_disj i j (fun h => hXY (by rw [h]))

/-- **General Zero Rule (`zero_rule_of_hall`):** If `HallCond nB [(e, s + 1)]`, then `e ∉ L`. -/
theorem zero_rule_of_hall {r s : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e : List Nat} (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    (hhall : HallCond ((s + 1) * r - 1) [(e, s + 1)]) :
    insert (⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r))
      ((toFinset ((s + 1) * r - 1) e).map (embFin (by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∉ F := by
  intro heF
  obtain ⟨g, hg, _⟩ := general_forcing_sound hr hs hsh hM he_sort he_len (a := s + 1) (by omega)
    (As := []) (by simp) (by simp) hhall heF
  simp at hg

private lemma isZeroForbAux_countP (s v : Nat) : ∀ (t : Nat) (xs : List Nat),
    isZeroForbAux s t xs = true →
    (s + 1) * (t + xs.countP (fun x => decide (x ≤ v))) ≤ max ((s + 1) * t) (v + 1)
  | _, [], _ => by simp
  | t, x :: xs, hf => by
    simp only [isZeroForbAux, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [List.countP_cons]
    by_cases hxv : x ≤ v
    · simp only [hxv, decide_true, ↓reduceIte]
      have ih := isZeroForbAux_countP s v (t + 1) xs hf.2
      have hmax : (s + 1) * (t + 1) ≤ v + 1 := by
        have : (s + 1) * (t + 1) = (s + 1) * t + s + 1 := by ring
        omega
      have hmax_eq : max ((s + 1) * (t + 1)) (v + 1) = v + 1 := max_eq_right hmax
      rw [hmax_eq] at ih
      have hmax2 : v + 1 ≤ max ((s + 1) * t) (v + 1) := le_max_right _ _
      have heq : t + (xs.countP (fun y => decide (y ≤ v)) + 1) = (t + 1) + xs.countP (fun y => decide (y ≤ v)) := by omega
      rw [heq]; omega
    · simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ih := isZeroForbAux_countP s v (t + 1) xs hf.2
      have : (s + 1) * (t + xs.countP (fun y => decide (y ≤ v))) ≤
          max ((s + 1) * t) (v + 1) := by
        -- Actually if `x > v` and `xs` is strictly sorted? Wait: `isZeroForbAux` ALREADY gives `∀ y ∈ xs, (s+1)*(t+1)+s ≤ y`!
        -- Wait: `x` might not be ≤ `y` without `isSortedLt`, so handle via `xs.countP = 0` when `v < (s+1)*(t+1)+s`!
        by_cases h0 : xs.countP (fun y => decide (y ≤ v)) = 0
        · rw [h0, Nat.add_zero]; exact le_max_left _ _
        · have hge : (s + 1) * (t + 1) + s ≤ v := by
            have h1 : 0 < xs.countP (fun y => decide (y ≤ v)) := by omega
            obtain ⟨y, hy, hyv⟩ := List.countP_pos_iff.mp h1
            have hy_ge : ∀ (t' : Nat) (ys : List Nat), isZeroForbAux s t' ys = true →
                ∀ z ∈ ys, (s + 1) * t' + s ≤ z := by
              intro t' ys
              induction ys generalizing t' with
              | nil => intro _ _ hz; simp at hz
              | cons a as iha =>
                intro hfa z hz
                simp only [isZeroForbAux, Bool.and_eq_true, decide_eq_true_eq] at hfa
                rcases List.mem_cons.mp hz with rfl | hzs
                · exact hfa.1
                · have := iha (t' + 1) hfa.2 z hzs
                  have : (s + 1) * (t' + 1) = (s + 1) * t' + s + 1 := by ring
                  omega
            have := hy_ge (t + 1) xs hf.2 y hy
            simp only [decide_eq_true_eq] at hyv; omega
          have hmax : (s + 1) * (t + 1) ≤ v + 1 := by omega
          rw [max_eq_right hmax] at ih
          have hle : t + xs.countP (fun y => decide (y ≤ v)) ≤ (t + 1) + xs.countP (fun y => decide (y ≤ v)) := by omega
          exact (Nat.mul_le_mul_left (s + 1) hle).trans (ih.trans (le_max_right _ _))
      exact this

/-- **Explicit Zero Rule (`zero_rule_of_isZeroForb`):** `isZeroForb s e = true` (`∀ t, (s+1)t + s ≤ e[t]`)
implies `e ∉ L` for EVERY `r ≥ 2, s ≥ 1`! -/
theorem zero_rule_of_isZeroForb {r s : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e : List Nat} (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    (hforb : isZeroForb s e = true) :
    insert (⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r))
      ((toFinset ((s + 1) * r - 1) e).map (embFin (by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∉ F := by
  refine zero_rule_of_hall hr hs hsh hM he_sort he_len ?_
  intro v _
  have h := isZeroForbAux_countP s v 0 e hforb
  simpa using h

/- ### 4. Master General Dual-Certificate Soundness Theorem (`ks_of_general_dual_cert`) -/

private lemma resolveForceGroups_sound {dM : Nat} {boundM : Nat}
    {M_tree : BinTree (Option (List Nat)) dM} :
    ∀ {bs : List (Nat × Nat)} {sumB : Nat} {gs : List (List Nat × Nat)},
      resolveForceGroups boundM M_tree bs = some (sumB, gs) →
      sumB = (gs.map Prod.snd).sum ∧
      (∀ p ∈ bs, p.1 < boundM) ∧
      (∀ g ∈ gs, 1 ≤ g.2 ∧ ∃ p ∈ bs, M_tree.get p.1 = some g.1) ∧
      ∀ (yV : Nat → Int) (yF : List Nat → Int),
        (∀ j a, j < boundM → M_tree.get j = some a → yV j = yF a) →
        (bs.map (fun p => yV p.1)).sum = (gs.map (fun g => yF g.1)).sum
  | [], sumB, gs, h => by
    simp only [resolveForceGroups, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | (j, b) :: rest, sumB, gs, h => by
    simp only [resolveForceGroups] at h
    by_cases hbad : (b == 0 || !(j < boundM)) = true
    · simp [hbad] at h
    · have hb_pos : 1 ≤ b := by
        have : b ≠ 0 := by
          intro hb0; simp [hb0] at hbad
        omega
      have hj_lt : j < boundM := by
        by_contra hge
        simp [hge] at hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : M_tree.get j with
      | none => simp [hm] at h
      | some aSet =>
        simp only [hm] at h
        cases hres : resolveForceGroups boundM M_tree rest with
        | none => simp [hres] at h
        | some p =>
          simp only [hres, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hsum, hbd, hgmem, hysum⟩ := resolveForceGroups_sound hres
          refine ⟨by simp [hsum], ?_, ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
            · exact hj_lt
            · exact hbd q hq'
          · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
            · exact ⟨hb_pos, (j, b), by simp, hm⟩
            · obtain ⟨hb', q, hq, hqm⟩ := hgmem g hg'
              exact ⟨hb', q, by simp [hq], hqm⟩
          · intro yV yF hy
            simp only [List.map_cons, List.sum_cons]
            rw [hy j aSet hj_lt hm, hysum yV yF hy]

private lemma pushForceM_sum (negW : Int) (yV : Nat → Int) :
    ∀ (bs : List (Nat × Nat)) (acc : List (Nat × Int)),
      ((pushForceM negW bs acc).map (fun q => q.2 * yV q.1)).sum =
        (acc.map (fun q => q.2 * yV q.1)).sum + negW * (bs.map (fun p => yV p.1)).sum
  | [], acc => by simp [pushForceM]
  | (j, _) :: rest, acc => by
    simp only [pushForceM, List.map_cons, List.sum_cons]
    rw [pushForceM_sum negW yV rest ((j, negW) :: acc)]
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma pushForceM_bound (boundM : Nat) (negW : Int) :
    ∀ (bs : List (Nat × Nat)) (acc : List (Nat × Int)),
      (∀ p ∈ bs, p.1 < boundM) → (∀ q ∈ acc, q.1 < boundM) →
      ∀ q ∈ pushForceM negW bs acc, q.1 < boundM
  | [], _, _, hacc, q, hq => hacc q hq
  | (j, b) :: rest, acc, hbs, hacc, q, hq => by
    refine pushForceM_bound boundM negW rest ((j, negW) :: acc)
      (fun p hp => hbs p (by simp [hp])) ?_ q hq
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact hbs (j, b) (by simp)
    · exact hacc p hp'

private lemma list_sum_nonneg_of_exists_ge_one (f : List Nat × Nat → Int)
    (h0 : ∀ g, 0 ≤ f g) : ∀ (gs : List (List Nat × Nat)),
    (∃ g ∈ gs, 1 ≤ f g) → 1 ≤ (gs.map f).sum
  | [], ⟨_, hg, _⟩ => by simp at hg
  | g :: rest, ⟨g0, hg0, hge⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hg0 with rfl | hrest
    · have : 0 ≤ (rest.map f).sum := List.sum_nonneg (fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact h0 x)
      linarith
    · have h1 := list_sum_nonneg_of_exists_ge_one f h0 rest ⟨g0, hrest, hge⟩
      have h2 := h0 g
      linarith

private lemma checkEntriesValid_sound {r s dL dM : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (F : Finset (Finset (Fin ((s + 1) * r)))) (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM)
    (hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e →
      isSortedLt ((s + 1) * r - 1) e = true ∧ e.length = r - 1)
    (hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a →
      isSortedLt ((s + 1) * r - 1) a = true ∧ a.length = r) :
    let nB := (s + 1) * r - 1
    let last : Fin ((s + 1) * r) := ⟨nB, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩
    let xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin (by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∈ F then 1 else 0
    let yF : Finset (Fin nB) → Int := fun S => if S.map (embFin (by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega)) ∉ F then 1 else 0
    let xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
    let yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
    ∀ (entries : List DualEntry) (accL accM : List (Nat × Int)),
      checkEntriesValid nB s (2 ^ dL) (2 ^ dM) L_tree M_tree entries = true →
      (∀ q ∈ accL, q.1 < 2 ^ dL) → (∀ q ∈ accM, q.1 < 2 ^ dM) →
      (∀ q ∈ termsLOfEntriesAux entries accL, q.1 < 2 ^ dL) ∧
      (∀ q ∈ termsMOfEntriesAux entries accM, q.1 < 2 ^ dM) ∧
      ((termsLOfEntriesAux entries accL).map (fun q => q.2 * xV q.1)).sum +
        ((termsMOfEntriesAux entries accM).map (fun q => q.2 * yV q.1)).sum ≤
        (accL.map (fun q => q.2 * xV q.1)).sum + (accM.map (fun q => q.2 * yV q.1)).sum := by
  intro nB last xF yF xV yV entries
  have hn_pos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
  have hnB_lt : nB < (s + 1) * r := by omega
  induction entries with
  | nil =>
    intro accL accM _ hbdL hbdM
    exact ⟨hbdL, hbdM, le_refl _⟩
  | cons entry es ih =>
    intro accL accM hval hbdL hbdM
    simp only [checkEntriesValid, Bool.and_eq_true] at hval
    obtain ⟨he_ok, hes_ok⟩ := hval
    cases entry with
    | shL i1 i2 w =>
      simp only [checkEntryValid] at he_ok
      by_cases hbd : (i1 < 2 ^ dL && i2 < 2 ^ dL) = true
      · simp only [hbd, ↓reduceIte] at he_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        cases h1 : L_tree.get i1 with
        | none => simp [h1] at he_ok
        | some e1 =>
          cases h2 : L_tree.get i2 with
          | none => simp [h1, h2] at he_ok
          | some e2 =>
            simp only [h1, h2] at he_ok
            have hrow : xV i1 - xV i2 ≤ 0 := by
              simp only [xV, h1, h2, xF]
              by_cases hm1 : insert last ((toFinset nB e1).map (embFin (by omega))) ∈ F
              · have hm2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F :=
                  link_shifted_of_domList hnB_lt hsh
                    (hL_valid i2 e2 hbd.2 h2).1 (hL_valid i1 e1 hbd.1 h1).1 he_ok hm1
                simp [hm1, hm2]
              · by_cases hm2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F <;>
                  simp [hm1, hm2]
            have haccL' : ∀ q ∈ ((i1, Int.ofNat w) :: (i2, -(Int.ofNat w)) :: accL), q.1 < 2 ^ dL := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hbd.1
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hbd.2
                · exact hbdL q hq2
            obtain ⟨hl, hm, hsum⟩ := ih ((i1, Int.ofNat w) :: (i2, -(Int.ofNat w)) :: accL) accM hes_ok haccL' hbdM
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfEntriesAux, termsMOfEntriesAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
      · simp [hbd] at he_ok
    | shM j1 j2 w =>
      simp only [checkEntryValid] at he_ok
      by_cases hbd : (j1 < 2 ^ dM && j2 < 2 ^ dM) = true
      · simp only [hbd, ↓reduceIte] at he_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        cases h1 : M_tree.get j1 with
        | none => simp [h1] at he_ok
        | some a1 =>
          cases h2 : M_tree.get j2 with
          | none => simp [h1, h2] at he_ok
          | some a2 =>
            simp only [h1, h2] at he_ok
            have hrow : yV j1 - yV j2 ≤ 0 := by
              simp only [yV, h1, h2, yF]
              by_cases hm2 : (toFinset nB a2).map (embFin (by omega)) ∈ F
              · have hm1 : (toFinset nB a1).map (embFin (by omega)) ∈ F :=
                  base_shifted_of_domList (by omega) hsh
                    (hM_valid j1 a1 hbd.1 h1).1 (hM_valid j2 a2 hbd.2 h2).1 he_ok hm2
                simp [hm1, hm2]
              · by_cases hm1 : (toFinset nB a1).map (embFin (by omega)) ∈ F <;>
                  simp [hm1, hm2]
            have haccM' : ∀ q ∈ ((j1, Int.ofNat w) :: (j2, -(Int.ofNat w)) :: accM), q.1 < 2 ^ dM := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hbd.1
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hbd.2
                · exact hbdM q hq2
            obtain ⟨hl, hm, hsum⟩ := ih accL ((j1, Int.ofNat w) :: (j2, -(Int.ofNat w)) :: accM) hes_ok hbdL haccM'
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfEntriesAux, termsMOfEntriesAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
      · simp [hbd] at he_ok
    | force i a bs w =>
      simp only [checkEntryValid] at he_ok
      by_cases hbad : (a == 0 || !(i < 2 ^ dL)) = true
      · simp [hbad] at he_ok
      · have ha_pos : 1 ≤ a := by
          have : a ≠ 0 := fun ha0 => by simp [ha0] at hbad
          omega
        have hi_lt : i < 2 ^ dL := by
          by_contra hge; simp [hge] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he_ok
        cases h1 : L_tree.get i with
        | none => simp [h1] at he_ok
        | some e =>
          simp only [h1] at he_ok
          cases hres : resolveForceGroups (2 ^ dM) M_tree bs with
          | none => simp [hres] at he_ok
          | some p =>
            simp only [hres, Bool.and_eq_true, decide_eq_true_eq] at he_ok
            obtain ⟨hsumB, hhall_chk⟩ := he_ok
            obtain ⟨hp1, hbs_bd, hgs_mem, hysum⟩ := resolveForceGroups_sound hres
            have hgs_valid : ∀ g ∈ p.2, isSortedLt nB g.1 = true ∧ g.1.length = r ∧ 1 ≤ g.2 := by
              intro g hg
              obtain ⟨hb, q, hqbs, hqm⟩ := hgs_mem g hg
              have hmv := hM_valid q.1 g.1 (hbs_bd q hqbs) hqm
              exact ⟨hmv.1, hmv.2, hb⟩
            have hhall_cond : HallCond nB ((e, a) :: p.2) := by
              refine checkHall_sound ?_ hhall_chk
              intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
              · exact (hL_valid i e hi_lt h1).1
              · exact (hgs_valid g hg').1
            have hrow : xV i - (bs.map (fun q => yV q.1)).sum ≤ 0 := by
              have hyeq : (bs.map (fun q => yV q.1)).sum = (p.2.map (fun g => yF (toFinset nB g.1))).sum :=
                hysum yV (fun aSet => yF (toFinset nB aSet)) (fun j aSet _ hm => by simp [yV, hm])
              rw [hyeq]
              simp only [xV, h1, xF]
              by_cases heF : insert last ((toFinset nB e).map (embFin (by omega))) ∈ F
              · simp only [heF, ↓reduceIte]
                obtain ⟨g, hg, hgnot⟩ := general_forcing_sound hr hs hsh hM
                  (hL_valid i e hi_lt h1).1 (hL_valid i e hi_lt h1).2 ha_pos hgs_valid
                  (by omega) hhall_cond heF
                have h1_le : (1 : Int) ≤ (p.2.map (fun g => yF (toFinset nB g.1))).sum := by
                  refine list_sum_nonneg_of_exists_ge_one (fun g => yF (toFinset nB g.1)) ?_ p.2 ⟨g, hg, ?_⟩
                  · intro g'; dsimp [yF]; split_ifs <;> omega
                  · have hgnot' : (toFinset nB g.1).map (embFin (by omega)) ∉ F := hgnot
                    simp [yF, hgnot']
                linarith
              · simp only [heF, ↓reduceIte]
                have h0_le : (0 : Int) ≤ (p.2.map (fun g => yF (toFinset nB g.1))).sum :=
                  List.sum_nonneg (fun z hz => by
                    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hz
                    dsimp [yF]; split_ifs <;> omega)
                linarith
            have haccL' : ∀ q ∈ ((i, Int.ofNat w) :: accL), q.1 < 2 ^ dL := by
              intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
              · exact hi_lt
              · exact hbdL q hq'
            have haccM' : ∀ q ∈ pushForceM (-(Int.ofNat w)) bs accM, q.1 < 2 ^ dM :=
              pushForceM_bound (2 ^ dM) (-(Int.ofNat w)) bs accM hbs_bd hbdM
            obtain ⟨hl, hm, hsum⟩ := ih ((i, Int.ofNat w) :: accL) (pushForceM (-(Int.ofNat w)) bs accM) hes_ok haccL' haccM'
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfEntriesAux, termsMOfEntriesAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            rw [pushForceM_sum (-(Int.ofNat w)) yV bs accM] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith

private lemma list_map_sum_eq_range {α : Type} (xs : List α) (g : α → Int) :
    (xs.map g).sum = ∑ i ∈ Finset.range xs.length, if h : i < xs.length then g (xs[i]'h) else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < xs.length := Finset.mem_range.mp hi
    have hilt' : i + 1 < xs.length + 1 := by omega
    simp [hilt, hilt']

/-- **Master General Dual-Certificate Soundness Theorem (`ks_of_general_dual_cert`):**
For ANY rank `r ≥ 2` and matching number `s ≥ 1`, any dual certificate passing
`checkGeneralDualCert r s dL dM D num_c den_c entries = true` (with exact Kleitman ratio
`C((s + 1) * (r - 1), r) * den_c = num_c * starCard ((s + 1) * r - 1) (r - 1) s`)
immediately proves `LadderTheorem.KSHyp r s`! -/
theorem ks_of_general_dual_cert {r s dL dM D num_c den_c : Nat}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hnum : 0 < num_c) (hden : 0 < den_c)
    (hratio : ((s + 1) * (r - 1)).choose r * den_c = num_c * starCard ((s + 1) * r - 1) (r - 1) s)
    (entries : List DualEntry)
    (hcert : checkGeneralDualCert r s dL dM D num_c den_c entries = true) :
    KSHyp r s := by
  intro _ F hFr hFsh hFM
  have hn_pos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
  set nB := (s + 1) * r - 1
  have hnB_lt : nB < (s + 1) * r := by omega
  set last : Fin ((s + 1) * r) := ⟨nB, hnB_lt⟩
  set F0 := F.filter (fun E => last ∉ E)
  set F1 := F.filter (fun E => last ∈ E)
  set M := nB.choose r - #F0
  unfold checkGeneralDualCert at hcert
  dsimp only at hcert
  set L_list := combos nB (r - 1)
  set M_list := combos nB r
  have hfit : L_list.length ≤ 2 ^ dL ∧ M_list.length ≤ 2 ^ dM ∧ 0 < D := by
    by_contra h
    have hf : (decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) = false := by
      cases h1 : decide (L_list.length ≤ 2 ^ dL) <;> cases h2 : decide (M_list.length ≤ 2 ^ dM) <;>
        cases h3 : decide (0 < D) <;> simp_all
    simp [hf] at hcert
  have hfit_b : (decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) = true := by
    simp [hfit.1, hfit.2.1, hfit.2.2]
  simp only [hfit_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
  obtain ⟨⟨hvalid, hbalL⟩, hbalM⟩ := hcert
  set L_tree := BinTree.ofListTopDown dL L_list
  set M_tree := BinTree.ofListTopDown dM M_list
  set reqL : Int := Int.ofNat D * Int.ofNat num_c
  set reqM : Int := Int.ofNat D * Int.ofNat den_c
  have hL_props := (combosFrom_props nB (r - 1)).1
  have hM_props := (combosFrom_props nB r).1
  have hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e → isSortedLt nB e = true ∧ e.length = r - 1 := by
    intro i e hi hget
    rw [BinTree.get_ofListTopDown dL L_list hfit.1 i hi] at hget
    by_cases hilt : i < L_list.length
    · rw [dif_pos hilt] at hget
      injection hget with heq; subst heq
      have hmem : L_list[i] ∈ L_list := List.getElem_mem hilt
      exact ⟨(hL_props _ hmem).2.2, (hL_props _ hmem).1⟩
    · rw [dif_neg hilt] at hget; cases hget
  have hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a → isSortedLt nB a = true ∧ a.length = r := by
    intro j a hj hget
    rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j hj] at hget
    by_cases hjlt : j < M_list.length
    · rw [dif_pos hjlt] at hget
      injection hget with heq; subst heq
      have hmem : M_list[j] ∈ M_list := List.getElem_mem hjlt
      exact ⟨(hM_props _ hmem).2.2, (hM_props _ hmem).1⟩
    · rw [dif_neg hjlt] at hget; cases hget
  set xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin (by omega))) ∈ F then 1 else 0
  set yF : Finset (Fin nB) → Int := fun S => if S.map (embFin (by omega)) ∉ F then 1 else 0
  set xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
  set yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
  obtain ⟨hbdL, hbdM, hterms_le⟩ := checkEntriesValid_sound hr hs F hFsh hFM L_tree M_tree
    hL_valid hM_valid entries [] [] hvalid (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, add_zero] at hterms_le
  set accL := buildAccTree dL (termsLOfEntriesAux entries [])
  set accM := buildAccTree dM (termsMOfEntriesAux entries [])
  have hdot_le : accL.dot xV + accM.dot yV ≤ 0 := by
    rw [dot_buildAccTree dL _ xV hbdL, dot_buildAccTree dM _ yV hbdM]
    exact hterms_le
  rw [checkBalanceL_eq_allPair] at hbalL
  have hL_bound : reqL * (∑ i ∈ Finset.range (2 ^ dL), xV i) ≤ accL.dot xV := by
    rw [BinTree.dot_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
    have hpi := BinTree.allPair_get _ L_tree accL hbalL i hilt
    cases hget : L_tree.get i with
    | none => simp [xV, hget]
    | some e =>
      simp only [hget, Bool.or_eq_true, decide_eq_true_eq] at hpi
      simp only [xV, hget]
      rcases hpi with hforb | hge
      · have hnot := zero_rule_of_isZeroForb hr hs hFsh hFM (hL_valid i e hilt hget).1
          (hL_valid i e hilt hget).2 hforb
        have hx0 : xF (toFinset nB e) = 0 := if_neg hnot
        simp [hx0]
      · have hx01 : xF (toFinset nB e) = 0 ∨ xF (toFinset nB e) = 1 := by
          dsimp [xF]; split_ifs <;> simp
        rcases hx01 with hx0 | hx1
        · simp [hx0]
        · simp [hx1, hge]
  have hreqM_nonneg : (0 : Int) ≤ reqM := by
    dsimp only [reqM]
    exact mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg den_c)
  have hM_bound : -reqM * (∑ j ∈ Finset.range (2 ^ dM), yV j) ≤ accM.dot yV := by
    rw [BinTree.dot_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < 2 ^ dM := Finset.mem_range.mp hj
    have hpj : 0 ≤ reqM + accM.get j := checkBalanceMTree_get reqM hreqM_nonneg dM _ hbalM j hjlt
    cases hget : M_tree.get j with
    | none => simp [yV, hget]
    | some a =>
      simp only [yV, hget]
      have hy01 : yF (toFinset nB a) = 0 ∨ yF (toFinset nB a) = 1 := by
        dsimp [yF]; split_ifs <;> simp
      rcases hy01 with hy0 | hy1
      · simp [hy0]
      · simp only [hy1, mul_one]; omega
  have hsumX_eq : ∑ i ∈ Finset.range (2 ^ dL), xV i = (#F1 : Int) := by
    have h1 : ∑ i ∈ Finset.range (2 ^ dL), xV i = ∑ i ∈ Finset.range L_list.length, xV i := by
      refine (Finset.sum_subset (Finset.range_mono hfit.1) ?_).symm
      intro i hi hni
      have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
      have hge : ¬ i < L_list.length := by simpa [Finset.mem_range] using hni
      dsimp only [xV]
      rw [BinTree.get_ofListTopDown dL L_list hfit.1 i hilt, dif_neg hge]
    rw [h1]
    have h2 : ∑ i ∈ Finset.range L_list.length, xV i = (L_list.map (fun e => xF (toFinset nB e))).sum := by
      rw [list_map_sum_eq_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < L_list.length := Finset.mem_range.mp hi
      dsimp only [xV]
      rw [BinTree.get_ofListTopDown dL L_list hfit.1 i (by omega), dif_pos hilt, dif_pos hilt]
    rw [h2, sum_combos_eq_powersetCard xF]
    have hbij : ∑ S ∈ (Finset.univ : Finset (Fin nB)).powersetCard (r - 1), xF S =
        (#((Finset.univ : Finset (Fin nB)).powersetCard (r - 1) |>.filter
          (fun S => insert last (S.map (embFin (by omega))) ∈ F)) : Int) := by
      simp [xF]
    rw [hbij]
    congr 1
    refine Finset.card_bij (fun S _ => insert last (S.map (embFin (by omega)))) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨hS.2, Finset.mem_insert_self _ _⟩
    · intro S1 _ S2 _ heq
      have h1 : (S1.map (embFin (show nB ≤ (s + 1) * r by omega))) =
          (S2.map (embFin (show nB ≤ (s + 1) * r by omega))) := by
        have h := congrArg (fun T => T.erase last) heq
        rw [Finset.erase_insert (top_notMem_map_embFin hnB_lt S1),
            Finset.erase_insert (top_notMem_map_embFin hnB_lt S2)] at h
        exact h
      exact Finset.map_injective (embFin (show nB ≤ (s + 1) * r by omega)) h1
    · intro E hE
      rw [Finset.mem_filter] at hE
      set S : Finset (Fin nB) := Finset.univ.filter (fun i => embFin (by omega) i ∈ E)
      have hmap : insert last (S.map (embFin (by omega))) = E := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩); exact hE.2; exact hi
        · intro hz
          by_cases hzl : z = last
          · exact Or.inl hzl
          · right
            have hzlt : z.val < nB := by
              have hlt3 := z.isLt
              have hne : z.val ≠ nB := fun h => hzl (Fin.ext h)
              omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
      have hSc : #S = r - 1 := by
        have hEc : #E = r := hFr hE.1
        rw [← hmap, Finset.card_insert_of_notMem (top_notMem_map_embFin hnB_lt S), Finset.card_map] at hEc
        omega
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, ?_⟩, hmap⟩
      rw [hmap]; exact hE.1
  have hsumY_eq : ∑ j ∈ Finset.range (2 ^ dM), yV j = (M : Int) := by
    have h1 : ∑ j ∈ Finset.range (2 ^ dM), yV j = ∑ j ∈ Finset.range M_list.length, yV j := by
      refine (Finset.sum_subset (Finset.range_mono hfit.2.1) ?_).symm
      intro j hj hnj
      have hjlt : j < 2 ^ dM := Finset.mem_range.mp hj
      have hge : ¬ j < M_list.length := by simpa [Finset.mem_range] using hnj
      dsimp only [yV]
      rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j hjlt, dif_neg hge]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range M_list.length, yV j = (M_list.map (fun a => yF (toFinset nB a))).sum := by
      rw [list_map_sum_eq_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < M_list.length := Finset.mem_range.mp hj
      dsimp only [yV]
      rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j (by omega), dif_pos hjlt, dif_pos hjlt]
    rw [h2, sum_combos_eq_powersetCard yF]
    set U := (Finset.univ : Finset (Fin nB)).powersetCard r
    set U_in := U.filter (fun A => A.map (embFin (by omega)) ∈ F)
    set U_out := U.filter (fun A => A.map (embFin (by omega)) ∉ F)
    have hbij : ∑ A ∈ U, yF A = (#U_out : Int) := by
      dsimp only [yF, U_out]
      rw [Finset.sum_boole]
    rw [hbij]
    have hpart : #U_in + #U_out = #U := Finset.card_filter_add_card_filter_not _
    have hUcard : #U = nB.choose r := by simp [U]
    have hUin_eq : #U_in = #F0 := by
      refine Finset.card_bij (fun A _ => A.map (embFin (by omega))) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter] at hA ⊢
        exact ⟨hA.2, top_notMem_map_embFin hnB_lt A⟩
      · intro A1 _ A2 _ heq; exact Finset.map_injective (embFin (by omega)) heq
      · intro E hE
        rw [Finset.mem_filter] at hE
        set A : Finset (Fin nB) := Finset.univ.filter (fun i => embFin (by omega) i ∈ E)
        have hmap : A.map (embFin (by omega)) = E := by
          ext z
          simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            have hzl : z ≠ last := fun h => hE.2 (h ▸ hz)
            have hzlt : z.val < nB := by
              have hlt3 := z.isLt
              have hne : z.val ≠ nB := fun h => hzl (Fin.ext h)
              omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
        have hAc : #A = r := by
          have hEc : #E = r := hFr hE.1
          rw [← hmap, Finset.card_map] at hEc; exact hEc
        refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, ?_⟩, hmap⟩
        rw [hmap]; exact hE.1
    have hM_eq : #U_out = M := by omega
    rw [hM_eq]
  have hmain_int : (D : Int) * ((num_c : Int) * (#F1 : Int)) ≤ (D : Int) * ((den_c : Int) * (M : Int)) := by
    rw [hsumX_eq] at hL_bound
    rw [hsumY_eq] at hM_bound
    have hsum : reqL * (#F1 : Int) + -reqM * (M : Int) ≤ 0 := by linarith
    dsimp only [reqL, reqM] at hsum
    change (D : Int) * (num_c : Int) * (#F1 : Int) + -((D : Int) * (den_c : Int)) * (M : Int) ≤ 0 at hsum
    linarith
  have hDpos : (0 : Int) < (D : Int) := by exact_mod_cast hfit.2.2
  have hred_int : (num_c : Int) * (#F1 : Int) ≤ (den_c : Int) * (M : Int) :=
    le_of_mul_le_mul_left hmain_int hDpos
  have hred_nat : num_c * #F1 ≤ den_c * M := by exact_mod_cast hred_int
  have h1 : num_c * den_c * (((s + 1) * (r - 1)).choose r * #F1) =
      den_c * (((s + 1) * (r - 1)).choose r * (num_c * #F1)) := by ring
  have h2 : den_c * (((s + 1) * (r - 1)).choose r * (num_c * #F1)) ≤
      den_c * (((s + 1) * (r - 1)).choose r * (den_c * M)) :=
    Nat.mul_le_mul_left den_c (Nat.mul_le_mul_left _ hred_nat)
  have h3 : den_c * (((s + 1) * (r - 1)).choose r * (den_c * M)) =
      num_c * den_c * (M * starCard nB (r - 1) s) := by
    calc den_c * (((s + 1) * (r - 1)).choose r * (den_c * M))
        = (((s + 1) * (r - 1)).choose r * den_c) * (den_c * M) := by ring
      _ = (num_c * starCard nB (r - 1) s) * (den_c * M) := by rw [hratio]
      _ = num_c * den_c * (M * starCard nB (r - 1) s) := by ring
  have hfinal := Nat.le_of_mul_le_mul_left (by omega : num_c * den_c * (((s + 1) * (r - 1)).choose r * #F1) ≤
      num_c * den_c * (M * starCard nB (r - 1) s)) (Nat.mul_pos hnum hden)
  simpa [nB, last, F0, F1, M] using hfinal

end KS62Hall


/-
# Zero-Mathlib Pure-Kernel Homogeneous Zigzag-Cut & Slack-Aware Dual LP Checker (`∀ r ≥ 2, s ≥ 1`)

Standalone Lean 4 core (`Init`-only, zero Mathlib imports) extension of Track 98's
`GeneralHallKernel` supporting:
- General `(s + 1)`-way Hall forcing entries (`shL`, `shM`, `force`),
- **Homogeneous Zigzag-Cut entries (`zigzag`)**: 2-term Hall forcing pair `(e; A, B)` of arbitrary
  type `(a; b_1, b_2)` (`a + b_1 + b_2 = s + 1`) paired with an arbitrary shift-dominance walk
  `A = C_0, C_1, ..., C_m = B` (each step either an up-step `C_t ≤ C_{t+1}` or a down-step
  `C_{t+1} ≤ C_t`),
- **Exact Integer-Slack Radix Balance Accumulators (`slackLTree`, `slackMTree`)** with explicit
  discharge of all Hall-forbidden links (`isZeroForb s e = true`) and integer-rounding slack bound
  `slackL + slackM < D`,
- Composable sharding combinators (`checkZigzagEntriesValid_append`, `slackLTree_split`,
  `slackMTree_succ`, `checkZigzagDualCert_of_parts`) for low-RAM pure-kernel verification of
  large certificates such as `(KS_{6, 2})`.
-/

namespace KS62Zig

open KS62Hall

/- ### 1. General Zigzag Dual Certificate Entries & Validity Checker -/

inductive ZigzagEntry where
  | shL (i1 i2 : Nat) (w : Nat)
  | shM (j1 j2 : Nat) (w : Nat)
  | force (i : Nat) (a : Nat) (bs : List (Nat × Nat)) (w : Nat)
  | zigzag (i : Nat) (a : Nat) (jA b1 : Nat) (jB b2 : Nat) (steps : List (Bool × Nat)) (w : Nat)

def checkWalkValid {dM : Nat} (boundM : Nat) (M_tree : BinTree (Option (List Nat)) dM)
    (jB : Nat) : Nat → List Nat → List (Bool × Nat) → Bool
  | cur, _, [] => cur == jB
  | _, cCur, (isUp, nxt) :: rest =>
    if nxt < boundM then
      match M_tree.get nxt with
      | none => false
      | some cNext =>
        (if isUp then domList cCur cNext else domList cNext cCur) &&
          checkWalkValid boundM M_tree jB nxt cNext rest
    else false

def checkZigzagEntryValid {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM)
    (entry : ZigzagEntry) : Bool :=
  match entry with
  | .shL i1 i2 _ =>
    if i1 < boundL && i2 < boundL then
      match L_tree.get i1, L_tree.get i2 with
      | some e1, some e2 => domList e2 e1
      | _, _ => false
    else false
  | .shM j1 j2 _ =>
    if j1 < boundM && j2 < boundM then
      match M_tree.get j1, M_tree.get j2 with
      | some a1, some a2 => domList a1 a2
      | _, _ => false
    else false
  | .force i a bs _ =>
    if a == 0 || !(i < boundL) then false
    else
      match L_tree.get i with
      | none => false
      | some e =>
        match resolveForceGroups boundM M_tree bs with
        | none => false
        | some (sumB, gs) =>
          decide (a + sumB = s + 1) && checkHall nB ((e, a) :: gs)
  | .zigzag i a jA b1 jB b2 steps _ =>
    if a == 0 || b1 == 0 || b2 == 0 || !(i < boundL) || !(jA < boundM) || !(jB < boundM) then
      false
    else if decide (a + b1 + b2 = s + 1) then
      match L_tree.get i, M_tree.get jA, M_tree.get jB with
      | some e, some cA, some cB =>
        checkHall nB [(e, a), (cA, b1), (cB, b2)] &&
          checkWalkValid boundM M_tree jB jA cA steps
      | _, _, _ => false
    else false

def checkZigzagEntriesValid {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM) : List ZigzagEntry → Bool
  | [] => true
  | e :: es => checkZigzagEntryValid nB s boundL boundM L_tree M_tree e &&
               checkZigzagEntriesValid nB s boundL boundM L_tree M_tree es

/- ### 2. Term Expansion & Slack-Aware Radix Top-Down Balance Verification -/

def pushWalkM (w : Int) : Nat → List (Bool × Nat) → List (Nat × Int) → List (Nat × Int)
  | _, [], acc => acc
  | cur, (true, nxt) :: rest, acc => pushWalkM w nxt rest ((cur, w) :: (nxt, -w) :: acc)
  | _, (false, nxt) :: rest, acc => pushWalkM w nxt rest acc

def termsLOfZigzagAux : List ZigzagEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | .shL i1 i2 w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsLOfZigzagAux es ((i1, wi) :: (i2, -wi) :: acc)
  | .shM _ _ _ :: es, acc =>
    termsLOfZigzagAux es acc
  | .force i _ _ w :: es, acc =>
    termsLOfZigzagAux es ((i, Int.ofNat w) :: acc)
  | .zigzag i _ _ _ _ _ _ w :: es, acc =>
    termsLOfZigzagAux es ((i, Int.ofNat w) :: acc)

def termsMOfZigzagAux : List ZigzagEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | .shL _ _ _ :: es, acc =>
    termsMOfZigzagAux es acc
  | .shM j1 j2 w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsMOfZigzagAux es ((j1, wi) :: (j2, -wi) :: acc)
  | .force _ _ bs w :: es, acc =>
    let negW : Int := -(Int.ofNat w)
    termsMOfZigzagAux es (pushForceM negW bs acc)
  | .zigzag _ _ jA _ _ _ steps w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsMOfZigzagAux es (pushWalkM wi jA steps ((jA, -wi) :: acc))

def slackLTree (s : Nat) (reqL : Int) :
    {d : Nat} → BinTree (Option (List Nat)) d → List (Nat × Int) → Nat
  | 0, .leaf opt, xs =>
    match opt with
    | none => 0
    | some e => if isZeroForb s e then 0 else (reqL - sumTermsAux xs 0).toNat
  | _ + 1, .node l r, xs =>
    let p := splitParityAux xs [] []
    slackLTree s reqL l p.1 + slackLTree s reqL r p.2

def slackMTree (reqM : Int) : (d : Nat) → List (Nat × Int) → Nat
  | 0, xs => (-(reqM + sumTermsAux xs 0)).toNat
  | _ + 1, [] => 0
  | d + 1, xs =>
    let p := splitParityAux xs [] []
    slackMTree reqM d p.1 + slackMTree reqM d p.2

/- ### 3. Master Pure-Kernel Checker `checkZigzagDualCert` & Sharding Combinators -/

def checkZigzagDualCert (r s dL dM D num_c den_c : Nat) (entries : List ZigzagEntry) : Bool :=
  let nB := (s + 1) * r - 1
  let boundL := 2 ^ dL
  let boundM := 2 ^ dM
  let L_list := combos nB (r - 1)
  let M_list := combos nB r
  if !(decide (L_list.length ≤ boundL) && decide (M_list.length ≤ boundM) && decide (0 < D)) then
    false
  else
    let L_tree : BinTree (Option (List Nat)) dL := BinTree.ofListTopDown dL L_list
    let M_tree : BinTree (Option (List Nat)) dM := BinTree.ofListTopDown dM M_list
    let reqL : Int := Int.ofNat D * Int.ofNat num_c
    let reqM : Int := Int.ofNat D * Int.ofNat den_c
    checkZigzagEntriesValid nB s boundL boundM L_tree M_tree entries &&
      decide (slackLTree s reqL L_tree (termsLOfZigzagAux entries []) +
              slackMTree reqM dM (termsMOfZigzagAux entries []) < D)

theorem checkZigzagEntriesValid_append {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM) :
    ∀ (xs ys : List ZigzagEntry),
      checkZigzagEntriesValid nB s boundL boundM L_tree M_tree xs = true →
      checkZigzagEntriesValid nB s boundL boundM L_tree M_tree ys = true →
      checkZigzagEntriesValid nB s boundL boundM L_tree M_tree (xs ++ ys) = true
  | [], _, _, hy => hy
  | e :: xs, ys, hx, hy => by
    simp only [checkZigzagEntriesValid, Bool.and_eq_true] at hx
    simp only [List.cons_append, checkZigzagEntriesValid, Bool.and_eq_true]
    exact ⟨hx.1, checkZigzagEntriesValid_append nB s boundL boundM L_tree M_tree xs ys hx.2 hy⟩

def binLeft {α : Type} {d : Nat} : BinTree α (d + 1) → BinTree α d
  | .node l _ => l

def binRight {α : Type} {d : Nat} : BinTree α (d + 1) → BinTree α d
  | .node _ r => r

theorem slackLTree_split {d : Nat} (s : Nat) (reqL : Int)
    (t : BinTree (Option (List Nat)) (d + 1)) (xs : List (Nat × Int)) (a b : Nat)
    (h0 : slackLTree s reqL (binLeft t) (splitParityAux xs [] []).1 ≤ a)
    (h1 : slackLTree s reqL (binRight t) (splitParityAux xs [] []).2 ≤ b) :
    slackLTree s reqL t xs ≤ a + b := by
  cases t with
  | node l r =>
    simp only [slackLTree, binLeft, binRight] at h0 h1 ⊢
    exact Nat.add_le_add h0 h1

theorem slackMTree_succ (reqM : Int) (d : Nat) (xs : List (Nat × Int)) (a b : Nat)
    (h0 : slackMTree reqM d (splitParityAux xs [] []).1 ≤ a)
    (h1 : slackMTree reqM d (splitParityAux xs [] []).2 ≤ b) :
    slackMTree reqM (d + 1) xs ≤ a + b := by
  cases xs with
  | nil =>
    simp only [slackMTree]
    exact Nat.zero_le _
  | cons _ _ =>
    simp only [slackMTree]
    exact Nat.add_le_add h0 h1

theorem checkZigzagDualCert_of_parts {r s dL dM D num_c den_c sL sM : Nat}
    {entries : List ZigzagEntry}
    (hfit : (decide ((combos ((s + 1) * r - 1) (r - 1)).length ≤ 2 ^ dL) &&
             decide ((combos ((s + 1) * r - 1) r).length ≤ 2 ^ dM) &&
             decide (0 < D)) = true)
    (hvalid : checkZigzagEntriesValid ((s + 1) * r - 1) s (2 ^ dL) (2 ^ dM)
      (BinTree.ofListTopDown dL (combos ((s + 1) * r - 1) (r - 1)))
      (BinTree.ofListTopDown dM (combos ((s + 1) * r - 1) r)) entries = true)
    (hbalL : slackLTree s (Int.ofNat D * Int.ofNat num_c)
      (BinTree.ofListTopDown dL (combos ((s + 1) * r - 1) (r - 1)))
      (termsLOfZigzagAux entries []) ≤ sL)
    (hbalM : slackMTree (Int.ofNat D * Int.ofNat den_c) dM
      (termsMOfZigzagAux entries []) ≤ sM)
    (hslack : sL + sM < D) :
    checkZigzagDualCert r s dL dM D num_c den_c entries = true := by
  unfold checkZigzagDualCert
  simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hvalid, decide_eq_true (Nat.lt_of_le_of_lt (Nat.add_le_add hbalL hbalM) hslack)⟩

end KS62Zig


/-
# Pure-Kernel Soundness of Homogeneous Zigzag Cuts (`Lemma Z` / `Lemma Z_s`) & Slack-Aware Dual Certificates (`∀ r ≥ 2, s ≥ 1`)

Formalizes completely symbolically for **EVERY `r ≥ 2` and EVERY `s ≥ 1`**:
1. **Boolean Cover-Walk Inequality (`zigzag_walk_bound`):**
   For any right-shifted (upward-closed in Gale shift order) predicate `P_M : Finset (Fin nB) → Prop`
   with `{0, 1}` indicator `y` and any shift-dominance walk `A = C_0, C_1, ..., C_m = B`
   (each step either an up-step `C_t ≤ C_{t+1}` or a down-step `C_{t+1} ≤ C_t`):
   `max (y A) (y B) ≤ y A + ∑_{up-steps u → v} (y v - y u)`.
2. **Homogeneous Zigzag Cut Soundness (`zigzag_cut_sound`, ALL `r ≥ 2, s ≥ 1`):**
   For any shifted `(s + 1)`-matching-free `r`-uniform family `F` on `Fin ((s + 1) * r)`,
   any 2-term Hall forcing triple `(e; A, B)` of type `(a; b_1, b_2)` (`a + b_1 + b_2 = s + 1`)
   satisfying `HallCond nB [(e, a), (A, b_1), (B, b_2)]`, and any valid shift-dominance walk from
   `A` to `B`:
   `x_e ≤ y_A + ∑_{up-steps u → v} (y_v - y_u)`.
3. **Integer-Slack Rounding (`int_le_zero_of_mul_lt`)** and **Master Zigzag Dual-Certificate
   Soundness (`ks_of_zigzag_dual_cert`)** connecting `checkZigzagDualCert` directly to
   `LadderTheorem.KSHyp r s` with explicit `zero_rule_of_isZeroForb` discharge for all
   Hall-forbidden links.
-/

namespace KS62Zig

open Finset Nat
open KS62Support
open KS62Hall

/- ### 1. Boolean Cover-Walk Inequality (`zigzag_walk_bound`) & `Lemma Z_s` (`zigzag_cut_sound`) -/

/-- Endpoint of a shift-dominance walk starting at `cur`. -/
def walkEnd (cur : List Nat) : List (Bool × List Nat) → List Nat
  | [] => cur
  | (_, nxt) :: rest => walkEnd nxt rest

/-- Validity of a shift-dominance walk in `Fin nB`: every vertex is strictly sorted `< nB`,
each `true` step satisfies `domList cur nxt = true` (up-step), and each `false` step satisfies
`domList nxt cur = true` (down-step). -/
def walkValid (nB : Nat) (cur : List Nat) : List (Bool × List Nat) → Prop
  | [] => isSortedLt nB cur = true
  | (true, nxt) :: rest =>
    isSortedLt nB cur = true ∧ domList cur nxt = true ∧ walkValid nB nxt rest
  | (false, nxt) :: rest =>
    isSortedLt nB cur = true ∧ domList nxt cur = true ∧ walkValid nB nxt rest

/-- Sum of upward increments `∑_{up-steps u → v} (y v - y u)` along a walk. -/
def walkUpSum (y : List Nat → Int) (cur : List Nat) : List (Bool × List Nat) → Int
  | [] => 0
  | (true, nxt) :: rest => (y nxt - y cur) + walkUpSum y nxt rest
  | (false, nxt) :: rest => walkUpSum y nxt rest

private lemma walkValid_head_sorted {nB : Nat} {cur : List Nat} {steps : List (Bool × List Nat)}
    (h : walkValid nB cur steps) : isSortedLt nB cur = true := by
  cases steps with
  | nil => exact h
  | cons st rest =>
    cases st with
    | mk isUp nxt =>
      cases isUp <;> exact h.1

private lemma walkUpSum_props {nB : Nat} (y : List Nat → Int)
    (hmono : ∀ u v, isSortedLt nB u = true → isSortedLt nB v = true →
      domList u v = true → y u ≤ y v) :
    ∀ (cur : List Nat) (steps : List (Bool × List Nat)),
      walkValid nB cur steps →
      0 ≤ walkUpSum y cur steps ∧ y (walkEnd cur steps) ≤ y cur + walkUpSum y cur steps
  | cur, [], _ => by
    simp [walkUpSum, walkEnd]
  | cur, (true, nxt) :: rest, h => by
    obtain ⟨hcur, hdom, hrest⟩ := h
    have hnxt : isSortedLt nB nxt = true := walkValid_head_sorted hrest
    have hstep : y cur ≤ y nxt := hmono cur nxt hcur hnxt hdom
    obtain ⟨hU, hEnd⟩ := walkUpSum_props y hmono nxt rest hrest
    simp only [walkUpSum, walkEnd]
    exact ⟨by linarith, by linarith⟩
  | cur, (false, nxt) :: rest, h => by
    obtain ⟨hcur, hdom, hrest⟩ := h
    have hnxt : isSortedLt nB nxt = true := walkValid_head_sorted hrest
    have hstep : y nxt ≤ y cur := hmono nxt cur hnxt hcur hdom
    obtain ⟨hU, hEnd⟩ := walkUpSum_props y hmono nxt rest hrest
    simp only [walkUpSum, walkEnd]
    exact ⟨hU, by linarith⟩

/-- **Boolean Cover-Walk Inequality (`zigzag_walk_bound`):**
For any right-shifted (upward-closed in Gale shift order) predicate `P_M : Finset (Fin nB) → Prop`
with indicator `y(S) ∈ {0, 1}` and any shift-dominance walk `A = C_0, C_1, ..., C_m = B`:
`max (y A) (y B) ≤ y A + ∑_{up-steps u → v} (y v - y u)`. -/
theorem zigzag_walk_bound {nB : Nat} (P_M : Finset (Fin nB) → Prop) [DecidablePred P_M]
    (hmono : ∀ u v, isSortedLt nB u = true → isSortedLt nB v = true →
      domList u v = true → P_M (toFinset nB u) → P_M (toFinset nB v))
    (A : List Nat) (steps : List (Bool × List Nat))
    (hwalk : walkValid nB A steps) :
    let y : List Nat → Int := fun S => if P_M (toFinset nB S) then 1 else 0
    max (y A) (y (walkEnd A steps)) ≤ y A + walkUpSum y A steps := by
  intro y
  have hymono : ∀ u v, isSortedLt nB u = true → isSortedLt nB v = true →
      domList u v = true → y u ≤ y v := by
    intro u v hu hv hdom
    dsimp only [y]
    by_cases hPu : P_M (toFinset nB u)
    · have hPv : P_M (toFinset nB v) := hmono u v hu hv hdom hPu
      simp [hPu, hPv]
    · by_cases hPv : P_M (toFinset nB v) <;> simp [hPu, hPv]
  obtain ⟨hU, hEnd⟩ := walkUpSum_props y hymono A steps hwalk
  exact max_le (by linarith) hEnd

/-- **Homogeneous Zigzag Cut Soundness (`zigzag_cut_sound`, ALL `r ≥ 2, s ≥ 1`):**
For every shifted `(s + 1)`-matching-free `r`-uniform family `F` on `Fin ((s + 1) * r)`,
any 2-term Hall forcing pair `(e; A, B)` of type `(a; b_1, b_2)` (`a + b_1 + b_2 = s + 1`),
and any shift-dominance walk from `A` to `B`:
`x_e ≤ y_A + ∑_{up-steps u → v} (y_v - y_u)`. -/
theorem zigzag_cut_sound {r s : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e A B : List Nat}
    (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    (hA_sort : isSortedLt ((s + 1) * r - 1) A = true) (hA_len : A.length = r)
    (hB_sort : isSortedLt ((s + 1) * r - 1) B = true) (hB_len : B.length = r)
    {a b1 b2 : Nat} (ha : 1 ≤ a) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hsum : a + b1 + b2 = s + 1)
    (hhall : HallCond ((s + 1) * r - 1) [(e, a), (A, b1), (B, b2)])
    (steps : List (Bool × List Nat))
    (hwalk : walkValid ((s + 1) * r - 1) A steps)
    (hend : walkEnd A steps = B) :
    let nB := (s + 1) * r - 1
    let hn : nB < (s + 1) * r := by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega
    let last : Fin ((s + 1) * r) := ⟨nB, hn⟩
    let x : List Nat → Int := fun S =>
      if insert last ((toFinset nB S).map (embFin hn.le)) ∈ F then 1 else 0
    let y : List Nat → Int := fun S =>
      if (toFinset nB S).map (embFin hn.le) ∉ F then 1 else 0
    x e ≤ y A + walkUpSum y A steps := by
  intro nB hn last x y
  have hmax : x e ≤ max (y A) (y B) := by
    dsimp only [x, y]
    by_cases heF : insert last ((toFinset nB e).map (embFin hn.le)) ∈ F
    · simp only [heF, ↓reduceIte]
      have hAs : ∀ g ∈ ([(A, b1), (B, b2)] : List (List Nat × Nat)),
          isSortedLt nB g.1 = true ∧ g.1.length = r ∧ 1 ≤ g.2 := by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨hA_sort, hA_len, hb1⟩
        · exact ⟨hB_sort, hB_len, hb2⟩
      obtain ⟨g, hg, hgnot⟩ := general_forcing_sound hr hs hsh hM he_sort he_len ha hAs
        (by simp; omega) hhall heF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · have hAnot : (toFinset nB A).map (embFin hn.le) ∉ F := hgnot
        simp only [hAnot, not_false_eq_true, ↓reduceIte]
        exact le_max_left _ _
      · have hBnot : (toFinset nB B).map (embFin hn.le) ∉ F := hgnot
        simp only [hBnot, not_false_eq_true, ↓reduceIte]
        exact le_max_right _ _
    · simp only [heF, ↓reduceIte]
      have h0 : (0 : Int) ≤ if (toFinset nB A).map (embFin hn.le) ∉ F then 1 else 0 := by
        split_ifs <;> omega
      exact h0.trans (le_max_left _ _)
  let P_M : Finset (Fin nB) → Prop := fun S => S.map (embFin hn.le) ∉ F
  have hmono : ∀ u v, isSortedLt nB u = true → isSortedLt nB v = true →
      domList u v = true → P_M (toFinset nB u) → P_M (toFinset nB v) := by
    intro u v hu hv hdom huNot hvIn
    exact huNot (base_shifted_of_domList hn.le hsh hu hv hdom hvIn)
  have hwb := zigzag_walk_bound P_M hmono A steps hwalk
  rw [hend] at hwb
  exact hmax.trans hwb

/-- **Integer-Slack Rounding Lemma (`int_le_zero_of_mul_lt`):**
If `D > 0`, `z : Int`, and `D * z ≤ slack < D`, then `z ≤ 0`. -/
theorem int_le_zero_of_mul_lt {D : Nat} (hD : 0 < D) {z : Int} {slack : Nat}
    (hle : (D : Int) * z ≤ (slack : Int)) (hslack : slack < D) : z ≤ 0 := by
  by_contra h
  have hz1 : (1 : Int) ≤ z := by omega
  have hDpos : (0 : Int) < (D : Int) := by exact_mod_cast hD
  have hmul : (D : Int) ≤ (D : Int) * z := by nlinarith
  have hsl : (slack : Int) < (D : Int) := by exact_mod_cast hslack
  linarith

/- ### 2. Slack-Tree & Radix Accumulator Soundness -/

private lemma sum_range_two_mul_nat (g : Nat → Nat) :
    ∀ n : Nat, ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul_nat g n, Finset.sum_range_succ]
    omega

private def leafSlackL (s : Nat) (reqL : Int) : Option (List Nat) → Int → Nat
  | none, _ => 0
  | some e, v => if isZeroForb s e then 0 else (reqL - v).toNat

private lemma slackLTree_eq_sum (s : Nat) (reqL : Int) :
    ∀ {d : Nat} (t : BinTree (Option (List Nat)) d) (xs : List (Nat × Int)),
      slackLTree s reqL t xs =
        ∑ i ∈ Finset.range (2 ^ d), leafSlackL s reqL (t.get i) ((buildAccTree d xs).get i)
  | 0, .leaf opt, xs => by
    cases opt <;> simp [slackLTree, leafSlackL, buildAccTree, BinTree.get]
  | d + 1, .node l r, xs => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [slackLTree, buildAccTree]
    rw [slackLTree_eq_sum s reqL l, slackLTree_eq_sum s reqL r, hpow, sum_range_two_mul_nat,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv1 : (2 * k) / 2 = k := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    simp [BinTree.get, hdiv1, hdiv2]

private lemma slackMTree_eq_sum (reqM : Int) (hreq : 0 ≤ reqM) :
    ∀ (d : Nat) (xs : List (Nat × Int)),
      slackMTree reqM d xs =
        ∑ j ∈ Finset.range (2 ^ d), (-(reqM + (buildAccTree d xs).get j)).toNat
  | 0, xs => by
    simp [slackMTree, buildAccTree, BinTree.get]
  | d + 1, [] => by
    simp only [slackMTree]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [buildAccTree_nil_get (d + 1) j, add_zero]
    have hle : -reqM ≤ 0 := by omega
    exact Int.toNat_of_nonpos hle
  | d + 1, x :: xs => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [slackMTree, buildAccTree]
    rw [slackMTree_eq_sum reqM hreq d, slackMTree_eq_sum reqM hreq d, hpow, sum_range_two_mul_nat,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv1 : (2 * k) / 2 = k := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    simp [BinTree.get, hdiv1, hdiv2]

/- ### 3. Entry-List Soundness (`checkZigzagEntriesValid_sound`) -/

private lemma resolveForceGroups_sound_loc {dM : Nat} {boundM : Nat}
    {M_tree : BinTree (Option (List Nat)) dM} :
    ∀ {bs : List (Nat × Nat)} {sumB : Nat} {gs : List (List Nat × Nat)},
      resolveForceGroups boundM M_tree bs = some (sumB, gs) →
      sumB = (gs.map Prod.snd).sum ∧
      (∀ p ∈ bs, p.1 < boundM) ∧
      (∀ g ∈ gs, 1 ≤ g.2 ∧ ∃ p ∈ bs, M_tree.get p.1 = some g.1) ∧
      ∀ (yV : Nat → Int) (yF : List Nat → Int),
        (∀ j a, j < boundM → M_tree.get j = some a → yV j = yF a) →
        (bs.map (fun p => yV p.1)).sum = (gs.map (fun g => yF g.1)).sum
  | [], sumB, gs, h => by
    simp only [resolveForceGroups, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | (j, b) :: rest, sumB, gs, h => by
    simp only [resolveForceGroups] at h
    by_cases hbad : (b == 0 || !(j < boundM)) = true
    · simp [hbad] at h
    · have hb_pos : 1 ≤ b := by
        have : b ≠ 0 := fun hb0 => by simp [hb0] at hbad
        omega
      have hj_lt : j < boundM := by
        by_contra hge; simp [hge] at hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : M_tree.get j with
      | none => simp [hm] at h
      | some aSet =>
        simp only [hm] at h
        cases hres : resolveForceGroups boundM M_tree rest with
        | none => simp [hres] at h
        | some p =>
          simp only [hres, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hsum, hbd, hgmem, hysum⟩ := resolveForceGroups_sound_loc hres
          refine ⟨by simp [hsum], ?_, ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
            · exact hj_lt
            · exact hbd q hq'
          · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
            · exact ⟨hb_pos, (j, b), by simp, hm⟩
            · obtain ⟨hb', q, hq, hqm⟩ := hgmem g hg'
              exact ⟨hb', q, by simp [hq], hqm⟩
          · intro yV yF hy
            simp only [List.map_cons, List.sum_cons]
            rw [hy j aSet hj_lt hm, hysum yV yF hy]

private lemma pushForceM_sum_loc (negW : Int) (yV : Nat → Int) :
    ∀ (bs : List (Nat × Nat)) (acc : List (Nat × Int)),
      ((pushForceM negW bs acc).map (fun q => q.2 * yV q.1)).sum =
        (acc.map (fun q => q.2 * yV q.1)).sum + negW * (bs.map (fun p => yV p.1)).sum
  | [], acc => by simp [pushForceM]
  | (j, _) :: rest, acc => by
    simp only [pushForceM, List.map_cons, List.sum_cons]
    rw [pushForceM_sum_loc negW yV rest ((j, negW) :: acc)]
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma pushForceM_bound_loc (boundM : Nat) (negW : Int) :
    ∀ (bs : List (Nat × Nat)) (acc : List (Nat × Int)),
      (∀ p ∈ bs, p.1 < boundM) → (∀ q ∈ acc, q.1 < boundM) →
      ∀ q ∈ pushForceM negW bs acc, q.1 < boundM
  | [], _, _, hacc, q, hq => hacc q hq
  | (j, b) :: rest, acc, hbs, hacc, q, hq => by
    refine pushForceM_bound_loc boundM negW rest ((j, negW) :: acc)
      (fun p hp => hbs p (by simp [hp])) ?_ q hq
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact hbs (j, b) (by simp)
    · exact hacc p hp'

private lemma list_sum_nonneg_of_exists_ge_one_loc (f : List Nat × Nat → Int)
    (h0 : ∀ g, 0 ≤ f g) : ∀ (gs : List (List Nat × Nat)),
    (∃ g ∈ gs, 1 ≤ f g) → 1 ≤ (gs.map f).sum
  | [], ⟨_, hg, _⟩ => by simp at hg
  | g :: rest, ⟨g0, hg0, hge⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hg0 with rfl | hrest
    · have : 0 ≤ (rest.map f).sum := List.sum_nonneg (fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact h0 x)
      linarith
    · have h1 := list_sum_nonneg_of_exists_ge_one_loc f h0 rest ⟨g0, hrest, hge⟩
      have h2 := h0 g
      linarith

private lemma checkWalkValid_sound {dM : Nat} (nB boundM : Nat)
    (M_tree : BinTree (Option (List Nat)) dM)
    (hM_sort : ∀ j a, j < boundM → M_tree.get j = some a → isSortedLt nB a = true)
    (yV : Nat → Int) (yL : List Nat → Int)
    (hy : ∀ j a, j < boundM → M_tree.get j = some a → yV j = yL a)
    (jB : Nat) (w : Int) :
    ∀ (cur : Nat) (cCur : List Nat) (steps : List (Bool × Nat)) (acc : List (Nat × Int)),
      cur < boundM → M_tree.get cur = some cCur →
      checkWalkValid boundM M_tree jB cur cCur steps = true →
      (∀ q ∈ acc, q.1 < boundM) →
      ∃ cSteps : List (Bool × List Nat),
        walkValid nB cCur cSteps ∧
        M_tree.get jB = some (walkEnd cCur cSteps) ∧
        (∀ q ∈ pushWalkM w cur steps acc, q.1 < boundM) ∧
        ((pushWalkM w cur steps acc).map (fun q => q.2 * yV q.1)).sum =
          (acc.map (fun q => q.2 * yV q.1)).sum - w * walkUpSum yL cCur cSteps
  | cur, cCur, [], acc, hcur_lt, hcur_get, hchk, hacc_bd => by
    simp only [checkWalkValid, beq_iff_eq] at hchk
    subst hchk
    refine ⟨[], hM_sort cur cCur hcur_lt hcur_get, hcur_get, hacc_bd, ?_⟩
    simp [pushWalkM, walkUpSum]
  | cur, cCur, (isUp, nxt) :: rest, acc, hcur_lt, hcur_get, hchk, hacc_bd => by
    simp only [checkWalkValid] at hchk
    by_cases hnxt_lt : nxt < boundM
    · simp only [hnxt_lt, ↓reduceIte] at hchk
      cases hnxt_get : M_tree.get nxt with
      | none => simp [hnxt_get] at hchk
      | some cNext =>
        simp only [hnxt_get, Bool.and_eq_true] at hchk
        obtain ⟨hdom, hrest_chk⟩ := hchk
        cases isUp with
        | true =>
          simp only [↓reduceIte] at hdom
          have hacc' : ∀ q ∈ ((cur, w) :: (nxt, -w) :: acc), q.1 < boundM := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq1
            · exact hcur_lt
            · rcases List.mem_cons.mp hq1 with rfl | hq2
              · exact hnxt_lt
              · exact hacc_bd q hq2
          obtain ⟨cRest, hvalid, hend, hbd, hsum⟩ :=
            checkWalkValid_sound nB boundM M_tree hM_sort yV yL hy jB w
              nxt cNext rest ((cur, w) :: (nxt, -w) :: acc) hnxt_lt hnxt_get hrest_chk hacc'
          refine ⟨(true, cNext) :: cRest,
            ⟨hM_sort cur cCur hcur_lt hcur_get, hdom, hvalid⟩, hend, hbd, ?_⟩
          simp only [pushWalkM, walkUpSum]
          rw [hsum]
          simp only [List.map_cons, List.sum_cons]
          rw [hy cur cCur hcur_lt hcur_get, hy nxt cNext hnxt_lt hnxt_get]
          ring
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hdom
          obtain ⟨cRest, hvalid, hend, hbd, hsum⟩ :=
            checkWalkValid_sound nB boundM M_tree hM_sort yV yL hy jB w
              nxt cNext rest acc hnxt_lt hnxt_get hrest_chk hacc_bd
          refine ⟨(false, cNext) :: cRest,
            ⟨hM_sort cur cCur hcur_lt hcur_get, hdom, hvalid⟩, hend, hbd, ?_⟩
          simp only [pushWalkM, walkUpSum]
          exact hsum
    · simp [hnxt_lt] at hchk

private lemma checkZigzagEntriesValid_sound {r s dL dM : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (F : Finset (Finset (Fin ((s + 1) * r)))) (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM)
    (hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e →
      isSortedLt ((s + 1) * r - 1) e = true ∧ e.length = r - 1)
    (hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a →
      isSortedLt ((s + 1) * r - 1) a = true ∧ a.length = r) :
    let nB := (s + 1) * r - 1
    let hn : nB < (s + 1) * r := by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega
    let last : Fin ((s + 1) * r) := ⟨nB, hn⟩
    let xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin hn.le)) ∈ F then 1 else 0
    let yF : Finset (Fin nB) → Int := fun S => if S.map (embFin hn.le) ∉ F then 1 else 0
    let xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
    let yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
    ∀ (entries : List ZigzagEntry) (accL accM : List (Nat × Int)),
      checkZigzagEntriesValid nB s (2 ^ dL) (2 ^ dM) L_tree M_tree entries = true →
      (∀ q ∈ accL, q.1 < 2 ^ dL) → (∀ q ∈ accM, q.1 < 2 ^ dM) →
      (∀ q ∈ termsLOfZigzagAux entries accL, q.1 < 2 ^ dL) ∧
      (∀ q ∈ termsMOfZigzagAux entries accM, q.1 < 2 ^ dM) ∧
      ((termsLOfZigzagAux entries accL).map (fun q => q.2 * xV q.1)).sum +
        ((termsMOfZigzagAux entries accM).map (fun q => q.2 * yV q.1)).sum ≤
        (accL.map (fun q => q.2 * xV q.1)).sum + (accM.map (fun q => q.2 * yV q.1)).sum := by
  intro nB hn last xF yF xV yV entries
  induction entries with
  | nil =>
    intro accL accM _ hbdL hbdM
    exact ⟨hbdL, hbdM, le_refl _⟩
  | cons entry es ih =>
    intro accL accM hval hbdL hbdM
    simp only [checkZigzagEntriesValid, Bool.and_eq_true] at hval
    obtain ⟨he_ok, hes_ok⟩ := hval
    cases entry with
    | shL i1 i2 w =>
      simp only [checkZigzagEntryValid] at he_ok
      by_cases hbd : (i1 < 2 ^ dL && i2 < 2 ^ dL) = true
      · simp only [hbd, ↓reduceIte] at he_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        cases h1 : L_tree.get i1 with
        | none => simp [h1] at he_ok
        | some e1 =>
          cases h2 : L_tree.get i2 with
          | none => simp [h1, h2] at he_ok
          | some e2 =>
            simp only [h1, h2] at he_ok
            have hrow : xV i1 - xV i2 ≤ 0 := by
              simp only [xV, h1, h2, xF]
              by_cases hm1 : insert last ((toFinset nB e1).map (embFin hn.le)) ∈ F
              · have hm2 : insert last ((toFinset nB e2).map (embFin hn.le)) ∈ F :=
                  link_shifted_of_domList hn hsh
                    (hL_valid i2 e2 hbd.2 h2).1 (hL_valid i1 e1 hbd.1 h1).1 he_ok hm1
                simp [hm1, hm2]
              · by_cases hm2 : insert last ((toFinset nB e2).map (embFin hn.le)) ∈ F <;>
                  simp [hm1, hm2]
            have haccL' : ∀ q ∈ ((i1, Int.ofNat w) :: (i2, -(Int.ofNat w)) :: accL), q.1 < 2 ^ dL := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hbd.1
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hbd.2
                · exact hbdL q hq2
            obtain ⟨hl, hm, hsum⟩ := ih ((i1, Int.ofNat w) :: (i2, -(Int.ofNat w)) :: accL) accM hes_ok haccL' hbdM
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfZigzagAux, termsMOfZigzagAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
      · simp [hbd] at he_ok
    | shM j1 j2 w =>
      simp only [checkZigzagEntryValid] at he_ok
      by_cases hbd : (j1 < 2 ^ dM && j2 < 2 ^ dM) = true
      · simp only [hbd, ↓reduceIte] at he_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        cases h1 : M_tree.get j1 with
        | none => simp [h1] at he_ok
        | some a1 =>
          cases h2 : M_tree.get j2 with
          | none => simp [h1, h2] at he_ok
          | some a2 =>
            simp only [h1, h2] at he_ok
            have hrow : yV j1 - yV j2 ≤ 0 := by
              simp only [yV, h1, h2, yF]
              by_cases hm2 : (toFinset nB a2).map (embFin hn.le) ∈ F
              · have hm1 : (toFinset nB a1).map (embFin hn.le) ∈ F :=
                  base_shifted_of_domList hn.le hsh
                    (hM_valid j1 a1 hbd.1 h1).1 (hM_valid j2 a2 hbd.2 h2).1 he_ok hm2
                simp [hm1, hm2]
              · by_cases hm1 : (toFinset nB a1).map (embFin hn.le) ∈ F <;>
                  simp [hm1, hm2]
            have haccM' : ∀ q ∈ ((j1, Int.ofNat w) :: (j2, -(Int.ofNat w)) :: accM), q.1 < 2 ^ dM := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hbd.1
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hbd.2
                · exact hbdM q hq2
            obtain ⟨hl, hm, hsum⟩ := ih accL ((j1, Int.ofNat w) :: (j2, -(Int.ofNat w)) :: accM) hes_ok hbdL haccM'
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfZigzagAux, termsMOfZigzagAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
      · simp [hbd] at he_ok
    | force i a bs w =>
      simp only [checkZigzagEntryValid] at he_ok
      by_cases hbad : (a == 0 || !(i < 2 ^ dL)) = true
      · simp [hbad] at he_ok
      · have ha_pos : 1 ≤ a := by
          have : a ≠ 0 := fun ha0 => by simp [ha0] at hbad
          omega
        have hi_lt : i < 2 ^ dL := by
          by_contra hge; simp [hge] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he_ok
        cases h1 : L_tree.get i with
        | none => simp [h1] at he_ok
        | some e =>
          simp only [h1] at he_ok
          cases hres : resolveForceGroups (2 ^ dM) M_tree bs with
          | none => simp [hres] at he_ok
          | some p =>
            simp only [hres, Bool.and_eq_true, decide_eq_true_eq] at he_ok
            obtain ⟨hsumB, hhall_chk⟩ := he_ok
            obtain ⟨hp1, hbs_bd, hgs_mem, hysum⟩ := resolveForceGroups_sound_loc hres
            have hgs_valid : ∀ g ∈ p.2, isSortedLt nB g.1 = true ∧ g.1.length = r ∧ 1 ≤ g.2 := by
              intro g hg
              obtain ⟨hb, q, hqbs, hqm⟩ := hgs_mem g hg
              have hmv := hM_valid q.1 g.1 (hbs_bd q hqbs) hqm
              exact ⟨hmv.1, hmv.2, hb⟩
            have hhall_cond : HallCond nB ((e, a) :: p.2) := by
              refine checkHall_sound ?_ hhall_chk
              intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
              · exact (hL_valid i e hi_lt h1).1
              · exact (hgs_valid g hg').1
            have hrow : xV i - (bs.map (fun q => yV q.1)).sum ≤ 0 := by
              have hyeq : (bs.map (fun q => yV q.1)).sum = (p.2.map (fun g => yF (toFinset nB g.1))).sum :=
                hysum yV (fun aSet => yF (toFinset nB aSet)) (fun j aSet _ hm => by simp [yV, hm])
              rw [hyeq]
              simp only [xV, h1, xF]
              by_cases heF : insert last ((toFinset nB e).map (embFin hn.le)) ∈ F
              · simp only [heF, ↓reduceIte]
                obtain ⟨g, hg, hgnot⟩ := general_forcing_sound hr hs hsh hM
                  (hL_valid i e hi_lt h1).1 (hL_valid i e hi_lt h1).2 ha_pos hgs_valid
                  (by omega) hhall_cond heF
                have h1_le : (1 : Int) ≤ (p.2.map (fun g => yF (toFinset nB g.1))).sum := by
                  refine list_sum_nonneg_of_exists_ge_one_loc (fun g => yF (toFinset nB g.1)) ?_ p.2 ⟨g, hg, ?_⟩
                  · intro g'; dsimp [yF]; split_ifs <;> omega
                  · have hgnot' : (toFinset nB g.1).map (embFin hn.le) ∉ F := hgnot
                    simp [yF, hgnot']
                linarith
              · simp only [heF, ↓reduceIte]
                have h0_le : (0 : Int) ≤ (p.2.map (fun g => yF (toFinset nB g.1))).sum :=
                  List.sum_nonneg (fun z hz => by
                    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hz
                    dsimp [yF]; split_ifs <;> omega)
                linarith
            have haccL' : ∀ q ∈ ((i, Int.ofNat w) :: accL), q.1 < 2 ^ dL := by
              intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
              · exact hi_lt
              · exact hbdL q hq'
            have haccM' : ∀ q ∈ pushForceM (-(Int.ofNat w)) bs accM, q.1 < 2 ^ dM :=
              pushForceM_bound_loc (2 ^ dM) (-(Int.ofNat w)) bs accM hbs_bd hbdM
            obtain ⟨hl, hm, hsum⟩ := ih ((i, Int.ofNat w) :: accL) (pushForceM (-(Int.ofNat w)) bs accM) hes_ok haccL' haccM'
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfZigzagAux, termsMOfZigzagAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            rw [pushForceM_sum_loc (-(Int.ofNat w)) yV bs accM] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
    | zigzag i a jA b1 jB b2 steps w =>
      simp only [checkZigzagEntryValid] at he_ok
      by_cases hbad : (a == 0 || b1 == 0 || b2 == 0 || !(i < 2 ^ dL) || !(jA < 2 ^ dM) || !(jB < 2 ^ dM)) = true
      · simp [hbad] at he_ok
      · have ha_pos : 1 ≤ a := by
          have : a ≠ 0 := fun h0 => by simp [h0] at hbad
          omega
        have hb1_pos : 1 ≤ b1 := by
          have : b1 ≠ 0 := fun h0 => by simp [h0] at hbad
          omega
        have hb2_pos : 1 ≤ b2 := by
          have : b2 ≠ 0 := fun h0 => by simp [h0] at hbad
          omega
        have hi_lt : i < 2 ^ dL := by
          by_contra hge; simp [hge] at hbad
        have hjA_lt : jA < 2 ^ dM := by
          by_contra hge; simp [hge] at hbad
        have hjB_lt : jB < 2 ^ dM := by
          by_contra hge; simp [hge] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he_ok
        by_cases hsum_eq : decide (a + b1 + b2 = s + 1) = true
        · simp only [hsum_eq, ↓reduceIte] at he_ok
          have hsum_nat : a + b1 + b2 = s + 1 := of_decide_eq_true hsum_eq
          cases he_get : L_tree.get i with
          | none => simp [he_get] at he_ok
          | some e =>
            cases hA_get : M_tree.get jA with
            | none => simp [he_get, hA_get] at he_ok
            | some cA =>
              cases hB_get : M_tree.get jB with
              | none => simp [he_get, hA_get, hB_get] at he_ok
              | some cB =>
                simp only [he_get, hA_get, hB_get, Bool.and_eq_true] at he_ok
                obtain ⟨hhall_chk, hwalk_chk⟩ := he_ok
                have he_v := hL_valid i e hi_lt he_get
                have hA_v := hM_valid jA cA hjA_lt hA_get
                have hB_v := hM_valid jB cB hjB_lt hB_get
                have hhall_cond : HallCond nB [(e, a), (cA, b1), (cB, b2)] := by
                  refine checkHall_sound ?_ hhall_chk
                  intro g hg
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl
                  · exact he_v.1
                  · exact hA_v.1
                  · exact hB_v.1
                let wi : Int := Int.ofNat w
                have haccM_init : ∀ q ∈ ((jA, -wi) :: accM), q.1 < 2 ^ dM := by
                  intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
                  · exact hjA_lt
                  · exact hbdM q hq'
                obtain ⟨cSteps, hcValid, hcEndGet, haccM', hwalkSum⟩ :=
                  checkWalkValid_sound nB (2 ^ dM) M_tree
                    (fun j a hj hm => (hM_valid j a hj hm).1)
                    yV (fun aSet => yF (toFinset nB aSet))
                    (fun j a _ hm => by simp [yV, hm])
                    jB wi jA cA steps ((jA, -wi) :: accM) hjA_lt hA_get hwalk_chk haccM_init
                have hcEnd : walkEnd cA cSteps = cB := by
                  rw [hB_get] at hcEndGet
                  exact Option.some.inj hcEndGet.symm
                have hcut := zigzag_cut_sound hr hs hsh hM he_v.1 he_v.2 hA_v.1 hA_v.2
                  hB_v.1 hB_v.2 ha_pos hb1_pos hb2_pos hsum_nat hhall_cond cSteps hcValid hcEnd
                have hx_eq : xV i = (if insert last ((toFinset nB e).map (embFin hn.le)) ∈ F then 1 else 0) := by
                  simp [xV, he_get, xF]
                have hyA_eq : yV jA = yF (toFinset nB cA) := by
                  simp [yV, hA_get]
                have haccL' : ∀ q ∈ ((i, wi) :: accL), q.1 < 2 ^ dL := by
                  intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
                  · exact hi_lt
                  · exact hbdL q hq'
                obtain ⟨hl, hm, hsum⟩ := ih ((i, wi) :: accL) (pushWalkM wi jA steps ((jA, -wi) :: accM)) hes_ok haccL' haccM'
                refine ⟨hl, hm, ?_⟩
                simp only [termsLOfZigzagAux, termsMOfZigzagAux]
                simp only [List.map_cons, List.sum_cons] at hsum
                rw [hwalkSum] at hsum
                simp only [List.map_cons, List.sum_cons] at hsum
                rw [hx_eq, hyA_eq] at hsum
                have hw : (0 : Int) ≤ wi := Int.natCast_nonneg w
                dsimp only [yF] at hsum
                nlinarith
        · simp [hsum_eq] at he_ok

private lemma list_map_sum_eq_range_loc {α : Type} (xs : List α) (g : α → Int) :
    (xs.map g).sum = ∑ i ∈ Finset.range xs.length, if h : i < xs.length then g (xs[i]'h) else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < xs.length := Finset.mem_range.mp hi
    have hilt' : i + 1 < xs.length + 1 := by omega
    simp [hilt, hilt']

/- ### 4. Master Reusable Zigzag Dual-Certificate Soundness Theorem (`ks_of_zigzag_dual_cert`) -/

/-- **Master Zigzag Dual-Certificate Soundness Theorem (`ks_of_zigzag_dual_cert`, ALL `r ≥ 2, s ≥ 1`):**
Any certificate passing `checkZigzagDualCert r s dL dM D num_c den_c entries = true` (combining
`shL`, `shM`, general `(s + 1)`-way Hall `force` rows, homogeneous `zigzag` cut rows, explicit
Hall-forbidden link discharge via `zero_rule_of_isZeroForb`, and exact integer-slack rounding
`slackL + slackM < D`) proves `LadderTheorem.KSHyp r s`! -/
theorem ks_of_zigzag_dual_cert {r s dL dM D num_c den_c : Nat}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hnum : 0 < num_c) (hden : 0 < den_c)
    (hratio : ((s + 1) * (r - 1)).choose r * den_c = num_c * starCard ((s + 1) * r - 1) (r - 1) s)
    (entries : List ZigzagEntry)
    (hcert : checkZigzagDualCert r s dL dM D num_c den_c entries = true) :
    KSHyp r s := by
  intro _ F hFr hFsh hFM
  have hn_pos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
  set nB := (s + 1) * r - 1
  have hnB_lt : nB < (s + 1) * r := by omega
  set last : Fin ((s + 1) * r) := ⟨nB, hnB_lt⟩
  set F0 := F.filter (fun E => last ∉ E)
  set F1 := F.filter (fun E => last ∈ E)
  set M := nB.choose r - #F0
  unfold checkZigzagDualCert at hcert
  dsimp only at hcert
  set L_list := combos nB (r - 1)
  set M_list := combos nB r
  have hfit : L_list.length ≤ 2 ^ dL ∧ M_list.length ≤ 2 ^ dM ∧ 0 < D := by
    by_contra h
    have hf : (decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) = false := by
      cases h1 : decide (L_list.length ≤ 2 ^ dL) <;> cases h2 : decide (M_list.length ≤ 2 ^ dM) <;>
        cases h3 : decide (0 < D) <;> simp_all
    simp [hf] at hcert
  have hfit_b : (decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) = true := by
    simp [hfit.1, hfit.2.1, hfit.2.2]
  simp only [hfit_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hcert
  obtain ⟨hvalid, hslack_lt⟩ := hcert
  set L_tree := BinTree.ofListTopDown dL L_list
  set M_tree := BinTree.ofListTopDown dM M_list
  set reqL : Int := Int.ofNat D * Int.ofNat num_c
  set reqM : Int := Int.ofNat D * Int.ofNat den_c
  have hL_props := (combosFrom_props nB (r - 1)).1
  have hM_props := (combosFrom_props nB r).1
  have hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e → isSortedLt nB e = true ∧ e.length = r - 1 := by
    intro i e hi hget
    rw [BinTree.get_ofListTopDown dL L_list hfit.1 i hi] at hget
    by_cases hilt : i < L_list.length
    · rw [dif_pos hilt] at hget
      injection hget with heq; subst heq
      have hmem : L_list[i] ∈ L_list := List.getElem_mem hilt
      exact ⟨(hL_props _ hmem).2.2, (hL_props _ hmem).1⟩
    · rw [dif_neg hilt] at hget; cases hget
  have hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a → isSortedLt nB a = true ∧ a.length = r := by
    intro j a hj hget
    rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j hj] at hget
    by_cases hjlt : j < M_list.length
    · rw [dif_pos hjlt] at hget
      injection hget with heq; subst heq
      have hmem : M_list[j] ∈ M_list := List.getElem_mem hjlt
      exact ⟨(hM_props _ hmem).2.2, (hM_props _ hmem).1⟩
    · rw [dif_neg hjlt] at hget; cases hget
  set xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin hnB_lt.le)) ∈ F then 1 else 0
  set yF : Finset (Fin nB) → Int := fun S => if S.map (embFin hnB_lt.le) ∉ F then 1 else 0
  set xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
  set yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
  obtain ⟨hbdL, hbdM, hterms_le⟩ := checkZigzagEntriesValid_sound hr hs F hFsh hFM L_tree M_tree
    hL_valid hM_valid entries [] [] hvalid (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, add_zero] at hterms_le
  set accL := buildAccTree dL (termsLOfZigzagAux entries [])
  set accM := buildAccTree dM (termsMOfZigzagAux entries [])
  have hdot_le : accL.dot xV + accM.dot yV ≤ 0 := by
    rw [dot_buildAccTree dL _ xV hbdL, dot_buildAccTree dM _ yV hbdM]
    exact hterms_le
  set sL := slackLTree s reqL L_tree (termsLOfZigzagAux entries [])
  set sM := slackMTree reqM dM (termsMOfZigzagAux entries [])
  have hL_bound : reqL * (∑ i ∈ Finset.range (2 ^ dL), xV i) - accL.dot xV ≤ (sL : Int) := by
    have hsL_eq : (sL : Int) = ∑ i ∈ Finset.range (2 ^ dL),
        (leafSlackL s reqL (L_tree.get i) (accL.get i) : Int) := by
      dsimp only [sL, accL]
      rw [slackLTree_eq_sum s reqL L_tree]
      push_cast
      rfl
    rw [hsL_eq, BinTree.dot_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
    cases hget : L_tree.get i with
    | none => simp [xV, hget, leafSlackL]
    | some e =>
      simp only [xV, hget, leafSlackL]
      by_cases hforb : isZeroForb s e = true
      · simp only [hforb, ↓reduceIte]
        have hnot := zero_rule_of_isZeroForb hr hs hFsh hFM (hL_valid i e hilt hget).1
          (hL_valid i e hilt hget).2 hforb
        have hx0 : xF (toFinset nB e) = 0 := if_neg hnot
        simp [hx0]
      · simp only [hforb, Bool.false_eq_true, ↓reduceIte]
        have hx01 : xF (toFinset nB e) = 0 ∨ xF (toFinset nB e) = 1 := by
          dsimp [xF]; split_ifs <;> simp
        rcases hx01 with hx0 | hx1
        · rw [hx0]; simp
        · rw [hx1, mul_one, mul_one]
          exact Int.self_le_toNat (reqL - accL.get i)
  have hreqM_nonneg : (0 : Int) ≤ reqM := by
    dsimp only [reqM]
    exact mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg den_c)
  have hM_bound : -reqM * (∑ j ∈ Finset.range (2 ^ dM), yV j) - accM.dot yV ≤ (sM : Int) := by
    have hsM_eq : (sM : Int) = ∑ j ∈ Finset.range (2 ^ dM),
        ((-(reqM + accM.get j)).toNat : Int) := by
      dsimp only [sM, accM]
      rw [slackMTree_eq_sum reqM hreqM_nonneg dM]
      push_cast
      rfl
    rw [hsM_eq, BinTree.dot_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    cases hget : M_tree.get j with
    | none => simp [yV, hget]
    | some a =>
      simp only [yV, hget]
      have hy01 : yF (toFinset nB a) = 0 ∨ yF (toFinset nB a) = 1 := by
        dsimp [yF]; split_ifs <;> simp
      rcases hy01 with hy0 | hy1
      · rw [hy0]; simp
      · rw [hy1, mul_one, mul_one]
        have hself := Int.self_le_toNat (-(reqM + accM.get j))
        linarith
  have hsumX_eq : ∑ i ∈ Finset.range (2 ^ dL), xV i = (#F1 : Int) := by
    have h1 : ∑ i ∈ Finset.range (2 ^ dL), xV i = ∑ i ∈ Finset.range L_list.length, xV i := by
      refine (Finset.sum_subset (Finset.range_mono hfit.1) ?_).symm
      intro i hi hni
      have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
      have hge : ¬ i < L_list.length := by simpa [Finset.mem_range] using hni
      dsimp only [xV]
      rw [BinTree.get_ofListTopDown dL L_list hfit.1 i hilt, dif_neg hge]
    rw [h1]
    have h2 : ∑ i ∈ Finset.range L_list.length, xV i = (L_list.map (fun e => xF (toFinset nB e))).sum := by
      rw [list_map_sum_eq_range_loc]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < L_list.length := Finset.mem_range.mp hi
      dsimp only [xV]
      rw [BinTree.get_ofListTopDown dL L_list hfit.1 i (by omega), dif_pos hilt, dif_pos hilt]
    rw [h2, sum_combos_eq_powersetCard xF]
    have hbij : ∑ S ∈ (Finset.univ : Finset (Fin nB)).powersetCard (r - 1), xF S =
        (#((Finset.univ : Finset (Fin nB)).powersetCard (r - 1) |>.filter
          (fun S => insert last (S.map (embFin hnB_lt.le)) ∈ F)) : Int) := by
      simp [xF]
    rw [hbij]
    congr 1
    refine Finset.card_bij (fun S _ => insert last (S.map (embFin hnB_lt.le))) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨hS.2, Finset.mem_insert_self _ _⟩
    · intro S1 _ S2 _ heq
      have h1 : (S1.map (embFin hnB_lt.le)) = (S2.map (embFin hnB_lt.le)) := by
        have h := congrArg (fun T => T.erase last) heq
        rw [Finset.erase_insert (top_notMem_map_embFin hnB_lt S1),
            Finset.erase_insert (top_notMem_map_embFin hnB_lt S2)] at h
        exact h
      exact Finset.map_injective (embFin hnB_lt.le) h1
    · intro E hE
      rw [Finset.mem_filter] at hE
      set S : Finset (Fin nB) := Finset.univ.filter (fun i => embFin hnB_lt.le i ∈ E)
      have hmap : insert last (S.map (embFin hnB_lt.le)) = E := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩); exact hE.2; exact hi
        · intro hz
          by_cases hzl : z = last
          · exact Or.inl hzl
          · right
            have hzlt : z.val < nB := by
              have hlt3 := z.isLt
              have hne : z.val ≠ nB := fun h => hzl (Fin.ext h)
              omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
      have hSc : #S = r - 1 := by
        have hEc : #E = r := hFr hE.1
        rw [← hmap, Finset.card_insert_of_notMem (top_notMem_map_embFin hnB_lt S), Finset.card_map] at hEc
        omega
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, ?_⟩, hmap⟩
      rw [hmap]; exact hE.1
  have hsumY_eq : ∑ j ∈ Finset.range (2 ^ dM), yV j = (M : Int) := by
    have h1 : ∑ j ∈ Finset.range (2 ^ dM), yV j = ∑ j ∈ Finset.range M_list.length, yV j := by
      refine (Finset.sum_subset (Finset.range_mono hfit.2.1) ?_).symm
      intro j hj hnj
      have hjlt : j < 2 ^ dM := Finset.mem_range.mp hj
      have hge : ¬ j < M_list.length := by simpa [Finset.mem_range] using hnj
      dsimp only [yV]
      rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j hjlt, dif_neg hge]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range M_list.length, yV j = (M_list.map (fun a => yF (toFinset nB a))).sum := by
      rw [list_map_sum_eq_range_loc]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < M_list.length := Finset.mem_range.mp hj
      dsimp only [yV]
      rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j (by omega), dif_pos hjlt, dif_pos hjlt]
    rw [h2, sum_combos_eq_powersetCard yF]
    set U := (Finset.univ : Finset (Fin nB)).powersetCard r
    set U_in := U.filter (fun A => A.map (embFin hnB_lt.le) ∈ F)
    set U_out := U.filter (fun A => A.map (embFin hnB_lt.le) ∉ F)
    have hbij : ∑ A ∈ U, yF A = (#U_out : Int) := by
      dsimp only [yF, U_out]
      rw [Finset.sum_boole]
    rw [hbij]
    have hpart : #U_in + #U_out = #U := Finset.card_filter_add_card_filter_not _
    have hUcard : #U = nB.choose r := by simp [U]
    have hUin_eq : #U_in = #F0 := by
      refine Finset.card_bij (fun A _ => A.map (embFin hnB_lt.le)) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter] at hA ⊢
        exact ⟨hA.2, top_notMem_map_embFin hnB_lt A⟩
      · intro A1 _ A2 _ heq; exact Finset.map_injective (embFin hnB_lt.le) heq
      · intro E hE
        rw [Finset.mem_filter] at hE
        set A : Finset (Fin nB) := Finset.univ.filter (fun i => embFin hnB_lt.le i ∈ E)
        have hmap : A.map (embFin hnB_lt.le) = E := by
          ext z
          simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            have hzl : z ≠ last := fun h => hE.2 (h ▸ hz)
            have hzlt : z.val < nB := by
              have hlt3 := z.isLt
              have hne : z.val ≠ nB := fun h => hzl (Fin.ext h)
              omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
        have hAc : #A = r := by
          have hEc : #E = r := hFr hE.1
          rw [← hmap, Finset.card_map] at hEc; exact hEc
        refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, ?_⟩, hmap⟩
        rw [hmap]; exact hE.1
    have hM_eq : #U_out = M := by omega
    rw [hM_eq]
  have hmain_int : (D : Int) * ((num_c : Int) * (#F1 : Int) - (den_c : Int) * (M : Int)) ≤ ((sL + sM : Nat) : Int) := by
    rw [hsumX_eq] at hL_bound
    rw [hsumY_eq] at hM_bound
    have hsum : reqL * (#F1 : Int) + -reqM * (M : Int) ≤ (sL : Int) + (sM : Int) := by linarith
    dsimp only [reqL, reqM] at hsum
    change (D : Int) * (num_c : Int) * (#F1 : Int) + -((D : Int) * (den_c : Int)) * (M : Int) ≤
      (sL : Int) + (sM : Int) at hsum
    push_cast
    linarith
  have hdiff_le : (num_c : Int) * (#F1 : Int) - (den_c : Int) * (M : Int) ≤ 0 :=
    int_le_zero_of_mul_lt hfit.2.2 hmain_int hslack_lt
  have hred_nat : num_c * #F1 ≤ den_c * M := by omega
  have h1 : num_c * den_c * (((s + 1) * (r - 1)).choose r * #F1) =
      den_c * (((s + 1) * (r - 1)).choose r * (num_c * #F1)) := by ring
  have h2 : den_c * (((s + 1) * (r - 1)).choose r * (num_c * #F1)) ≤
      den_c * (((s + 1) * (r - 1)).choose r * (den_c * M)) :=
    Nat.mul_le_mul_left den_c (Nat.mul_le_mul_left _ hred_nat)
  have h3 : den_c * (((s + 1) * (r - 1)).choose r * (den_c * M)) =
      num_c * den_c * (M * starCard nB (r - 1) s) := by
    calc den_c * (((s + 1) * (r - 1)).choose r * (den_c * M))
        = (((s + 1) * (r - 1)).choose r * den_c) * (den_c * M) := by ring
      _ = (num_c * starCard nB (r - 1) s) * (den_c * M) := by rw [hratio]
      _ = num_c * den_c * (M * starCard nB (r - 1) s) := by ring
  have hfinal := Nat.le_of_mul_le_mul_left (by omega : num_c * den_c * (((s + 1) * (r - 1)).choose r * #F1) ≤
      num_c * den_c * (M * starCard nB (r - 1) s)) (Nat.mul_pos hnum hden)
  simpa [nB, last, F0, F1, M] using hfinal

end KS62Zig

namespace KS62Zig
open KS62Hall
private def certD : Nat := 1024
private def certNum : Nat := 11
private def certDen : Nat := 7
private abbrev T := true
private abbrev F := false
private abbrev L := ZigzagEntry.shL
private abbrev M := ZigzagEntry.shM
private abbrev A (i j w : Nat) : ZigzagEntry := .force i 2 [(j,1)] w
private abbrev B (i j w : Nat) : ZigzagEntry := .force i 1 [(j,2)] w
private abbrev P (i a b w : Nat) : ZigzagEntry := .force i 1 [(a,1),(b,1)] w
private abbrev Z (i a b : Nat) (st : List (Bool × Nat)) (w : Nat) : ZigzagEntry := .zigzag i 1 a 1 b 1 st w
private def c0_0 : List ZigzagEntry := [L 1 0 143273,L 5 4 194630,L 9 8 102400,L 13 1 132009,L 15 3 47565,L 16 4 56320,L 18 6 35630,L 20 8 63179,L 22 10 67253,L 24 12 45056,L 26 25 100352,L 29 18 24366,L 32 31 90112,L 34 23 6465,L 37 27 135168,L 39 29 134958,L 41 31 124497,L 43 33 11264,L 47 38 25126,L 49 48 123911,L 53 44 2316,L 55 47 33792,L 57 49 25511,L 58 57 14247,L 60 52 42118,L 62 54 45046,L 64 63 22528,L 68 67 50187,L 71 65 11264,L 73 67 41195,L 75 69 45056,L 79 78 33792,L 82 78 20582,L 84 83 17,L 88 86 11264,L 91 13 78848,L 93 15 45056,L 95 17 124448,L 97 19 28581,L 99 21 79872,L 101 23 28682,L 103 25 67584,L 105 27 45056,L 107 96 11808,L 109 98 18123,L 111 33 75140,L 113 35 33792,L 115 37 123904,L 117 39 112430,L 119 41 101969,L 121 111 35710,L 123 45 33792,L 125 47 33792,L 127 49 87135,L 129 120 22528,L 130 121 13182,L 132 54 34066,L 134 56 53554,L 136 58 67584,L 138 60 30854,L 140 62 33792,L 142 141 52647,L 144 143 13112,L 146 68 53259,L 148 142 33251,L 150 72 17264,L 152 151 4096,L 154 76 111773,L 156 78 17070,L 158 80 33792,L 160 82 25262,L 162 84 22528,L 164 163 67269,L 166 164 33477,L 168 90 33792,L 172 106 22528,L 174 173 11264,L 178 177 53592,L 181 180 11264,L 183 182 33792,L 185 119 33792,L 187 177 11264,L 189 179 47255,L 193 192 33792,L 197 188 17081,L 198 189 2199,L 200 192 22528,L 202 136 22528,L 204 138 19590,L 206 198 11264,L 210 209 33278,L 212 146 32071,L 215 209 10534,L 217 211 27648,L 219 213 11264,L 222 156 1710,L 225 159 22528,L 227 161 50,L 230 229 11308,L 232 166 22213,L 235 180 22528,L 237 182 56320,L 239 184 11264,L 241 186 22528,L 244 189 22528,L 246 237 22528,L 248 193 22528,L 250 249 11264,L 251 242 3072,L 253 198 57769,L 255 200 11264,L 257 249 19897,L 259 251 22528,L 261 253 11264,L 263 262 33792,L 265 210 11264,L 267 212 11264,L 269 263 22528,L 271 216 15800,L 273 272 11264,L 275 220 11264,L 277 222 11264,L 279 224 22528,L 282 227 5567,L 283 279 11264,L 285 284 11579,L 287 232 10949,L 288 286 11264]
private def c0_1 : List ZigzagEntry := [L 291 290 47339,L 293 292 33792,L 297 296 27615,L 300 292 11264,L 302 294 19180,L 304 296 11264,L 306 298 22528,L 310 309 35132,L 315 309 11264,L 316 310 16349,L 318 312 11264,L 321 320 19689,L 325 321 8425,L 328 324 11264,L 332 330 11264,L 334 289 174,L 336 335 11264,L 338 302 7916,L 341 305 8976,L 342 306 11264,L 344 308 13935,L 345 344 16399,L 347 311 11188,L 348 347 219,L 350 314 11264,L 352 316 11264,L 356 320 24343,L 358 322 1155,L 359 323 9241,L 360 324 22528,L 363 327 19107,L 365 329 33812,L 367 331 25264,L 369 367 11264,L 372 371 33792,L 376 375 26539,L 379 373 22528,L 381 375 18662,L 382 376 15275,L 385 384 22528,L 389 385 11264,L 390 386 11341,L 391 390 115,L 394 393 22508,L 396 394 11244,L 399 378 11264,L 401 380 2506,L 403 382 4096,L 406 405 16110,L 409 388 22528,L 411 407 8996,L 413 409 11264,L 415 414 22528,L 417 415 11264,L 419 398 11264,L 423 422 33792,L 426 422 22528,L 428 424 22528,L 432 430 11264,L 435 425 11264,L 437 427 11264,L 439 429 11264,L 441 431 11264,L 443 433 11264,L 446 445 33792,L 449 447 22528,L 452 449 11264,L 455 91 22528,L 457 93 22528,L 459 95 90112,L 461 97 17317,L 463 99 68608,L 465 101 9994,L 467 103 56320,L 469 468 11264,L 471 460 11264,L 473 109 6859,L 475 111 28166,L 477 113 22528,L 479 478 77174,L 481 117 89902,L 483 119 56913,L 485 475 24070,L 487 123 22528,L 489 125 22528,L 491 127 64607,L 493 129 11264,L 495 486 1542,L 497 133 11264,L 499 491 54324,L 501 137 11264,L 503 139 11264,L 505 141 80621,L 506 499 43060,L 508 144 9016,L 510 146 11264,L 512 506 35831,L 514 150 11264,L 516 515 793,L 518 154 28361,L 520 156 11264,L 522 158 22528,L 524 160 8289,L 526 162 11264,L 528 164 22528,L 530 528 11264,L 532 168 22528,L 534 533 63008,L 536 172 11264,L 538 537 78848,L 540 539 45908,L 542 178 27305,L 544 534 51744,L 546 480 39286,L 547 481 33792,L 549 185 11264,L 551 541 22528,L 553 189 11264,L 555 546 107751,L 556 555 42624,L 558 194 81169,L 561 560 7738,L 563 555 39108,L 565 201 8498,L 567 203 11264,L 570 562 11264,L 571 505 35084,L 573 209 67233]
private def c0_2 : List ZigzagEntry := [L 575 211 21185,L 576 575 435,L 578 512 11264,L 580 574 11264,L 583 577 11264,L 585 584 12683,L 587 586 247,L 589 523 18683,L 590 586 1898,L 592 588 11264,L 594 593 32410,L 596 594 10701,L 598 234 33792,L 600 599 22528,L 602 547 22528,L 604 603 11264,L 606 551 11264,L 608 244 11264,L 610 609 110133,L 612 611 22528,L 614 559 7077,L 615 560 22528,L 617 253 35241,L 619 611 47855,L 621 613 39492,L 623 615 11264,L 626 571 50908,L 628 627 11264,L 630 575 1214,L 633 627 11264,L 638 632 11264,L 640 639 11264,L 643 588 11845,L 645 281 2053,L 648 593 11264,L 650 595 11264,L 654 290 113429,L 656 292 35564,L 658 294 23262,L 660 296 20105,L 662 298 45056,L 664 663 11264,L 666 621 28228,L 668 660 8812,L 671 307 30562,L 673 666 8641,L 675 668 474,L 678 314 958,L 680 674 38,L 684 320 31822,L 686 322 9822,L 691 327 191,L 694 693 204,L 697 333 107,L 699 663 15360,L 701 665 4449,L 703 702 651,L 707 671 11264,L 709 345 723,L 713 677 10286,L 715 679 246,L 720 684 4488,L 726 362 1869,L 731 367 2736,L 735 371 68434,L 737 373 56583,L 739 375 17628,L 742 736 23378,L 744 738 11264,L 747 741 642,L 749 748 27268,L 752 388 9792,L 759 395 9410,L 763 742 11264,L 765 764 263,L 769 405 9715,L 770 769 3809,L 776 412 231,L 783 762 11379,L 785 784 34188,L 787 786 8051,L 789 785 22924,L 792 788 7977,L 798 434 22528,L 807 797 571,L 809 445 21273,L 811 447 22528,L 814 450 11345,L 818 454 432,L 822 821 91437,L 826 825 38362,L 830 820 85428,L 832 822 80173,L 833 832 20353,L 835 825 29222,L 836 826 31550,L 838 828 17440,L 841 832 14764,L 843 842 47579,L 847 846 9276,L 850 849 11264,L 852 844 11264,L 854 846 22342,L 858 857 18899,L 864 858 13556,L 865 864 2695,L 867 861 11264,L 871 870 20447,L 873 872 10145,L 875 871 9183,L 878 874 11264,L 882 880 11264,L 885 830 74164,L 886 885 51636,L 888 833 48271,L 890 835 17958,L 892 837 22657,L 894 839 25958,L 896 887 11264,L 897 888 18091,L 899 844 19456,L 900 891 9615,L 902 847 3459,L 903 848 27054,L 904 849 11264,L 906 620 18916,L 908 622 3698,L 910 855 5120]
private def c0_3 : List ZigzagEntry := [L 912 857 45774,L 915 629 528,L 917 862 11264,L 919 913 11982,L 923 868 4753,L 925 870 34674,L 927 872 14431,L 931 876 7241,L 933 929 113,L 935 880 11264,L 939 884 22528,L 941 940 71599,L 945 944 11264,L 949 941 39711,L 951 950 4523,L 952 944 2048,L 956 948 21609,L 960 959 824,L 965 959 3159,L 967 961 179,L 969 963 5529,L 978 974 72,L 982 980 224,L 986 950 20098,L 988 987 979,L 990 954 2048,L 993 957 1869,L 999 992 286,L 1010 974 9121,L 1016 1015 228,L 1020 984 11264,L 1024 1023 11264,L 1028 1022 23283,L 1031 1025 11702,L 1034 748 381,L 1040 1036 52,L 1049 1028 12019,L 1054 1033 7228,L 1057 771 351,L 1059 1038 4817,L 1064 1043 11264,L 1066 1045 11264,L 1071 1070 22132,L 1075 1071 10868,L 1078 1074 3531,L 1084 1069 606,L 1091 1081 6517,L 1096 1095 30683,L 1099 1097 11264,L 1106 886 48264,L 1108 1107 11264,L 1110 890 6694,L 1112 892 11393,L 1114 894 11264,L 1116 1115 13592,L 1118 1117 11264,L 1120 1119 4215,L 1123 903 11264,L 1125 905 10016,L 1127 1119 2945,L 1132 912 11264,L 1136 916 13,L 1144 1138 694,L 1146 1145 882,L 1154 934 8410,L 1159 939 11264,L 1161 1160 1931,L 1163 1162 6654,L 1168 948 22468,L 1171 1163 2018,L 1173 953 616,L 1176 1131 1006,L 1177 957 11264,L 1181 961 464,L 1190 970 9216,L 1201 981 5809,L 1205 985 11264,L 1207 987 2224,L 1212 1176 946,L 1214 1213 1493,L 1228 1223 429,L 1241 1021 22251,L 1243 1023 11264,L 1248 1242 9944,L 1255 1254 236,L 1265 1045 10734,L 1269 1049 755,L 1274 1054 135,L 1275 1254 4969,L 1290 1070 22528,L 1292 1072 11264,L 1299 1079 6144,L 1304 1084 11264,L 1315 1095 11264,L 1317 1097 11264,L 1326 1325 46553,L 1330 1329 21871,L 1334 1326 35289,L 1336 1328 33792,L 1338 1330 10607,L 1340 1332 11264,L 1343 1342 22528,L 1349 1343 11264,L 1352 1346 11264,L 1356 1355 23552,L 1360 1356 1024,L 1363 1359 11264,L 1368 1366 8970,L 1371 1335 22528,L 1373 1337 20976,L 1375 1339 21832,L 1378 1342 47382,L 1380 1344 9064,L 1384 1348 11264,L 1387 1381 4416,L 1392 1356 11264,L 1395 1359 13312,L 1402 1366 22774,L 1405 1369 22528,L 1409 1408 9795,L 1414 1408 9287,L 1418 1412 18244,L 1425 1424 175,L 1439 1418 6980,L 1442 1421 89,L 1451 1430 7822,L 1456 1455 16294,L 1463 1459 11264]
private def c0_4 : List ZigzagEntry := [L 1474 1464 11264,L 1490 1370 11264,L 1492 1372 11264,L 1495 1375 11264,L 1498 1378 11264,L 1511 1391 11264,L 1520 1400 4750,L 1523 1403 138,L 1526 1406 24353,L 1530 1410 10742,L 1533 1527 8192,L 1538 1532 11264,L 1540 1420 710,L 1543 1423 7433,L 1550 1430 11264,L 1554 1434 597,L 1575 1455 22618,L 1577 1457 9181,L 1580 1576 90,L 1586 1466 10566,L 1602 1482 3072,L 1613 1612 22528,L 1617 1611 37541,L 1619 1613 11264,L 1621 1620 1084,L 1624 1623 22528,L 1633 1632 11264,L 1638 1617 26277,L 1639 1638 3749,L 1643 1622 23091,L 1645 1624 11264,L 1648 1627 21592,L 1653 1632 13312,L 1660 1659 20744,L 1667 1663 23061,L 1672 1671 602,L 1677 1667 9040,L 1678 1675 513,L 1699 1643 11827,L 1704 1648 9201,L 1709 1653 5043,L 1715 1659 11264,L 1717 1661 10240,L 1721 1706 343,L 1724 1668 11264,L 1741 1685 1225,L 1743 1741 943,L 1753 1752 11264,L 1756 1752 22528,L 1765 1755 785,L 1769 1759 11264,L 1804 1803 8192,L 1818 1814 4096,L 1821 456 22528,L 1823 458 22528,L 1825 460 11264,L 1827 462 11264,L 1829 464 28823,L 1832 1821 11264,L 1834 1823 11264,L 1836 1835 11264,L 1838 1837 11264,L 1840 1829 28507,L 1842 477 11264,L 1844 479 4096,L 1846 481 22318,L 1848 483 11264,L 1850 1840 24411,L 1851 1850 855,L 1853 488 129574,L 1855 1854 84518,L 1857 1856 11264,L 1859 1850 12292,L 1862 1854 22528,L 1864 1856 20150,L 1866 1858 13015,L 1869 504 11264,L 1871 1870 27054,L 1873 1872 703,L 1877 512 22297,L 1882 517 11264,L 1884 1883 11264,L 1892 527 22528,L 1898 533 82944,L 1900 1899 60416,L 1902 1901 11264,L 1904 1903 47655,L 1907 1906 2496,L 1909 544 7260,L 1911 1901 22528,L 1913 548 22528,L 1915 1905 25102,L 1918 1908 45056,L 1920 555 14755,L 1922 1856 19312,L 1924 1915 11264,L 1925 1916 7163,L 1928 563 16580,L 1930 1929 15360,L 1935 1927 11264,L 1937 1871 7234,L 1943 1877 6335,L 1950 1949 811,L 1958 1892 11264,L 1964 1909 3164,L 1966 1911 11264,L 1968 1913 11264,L 1970 1915 3067,L 1973 1918 11264,L 1975 1920 3491,L 1977 612 11264,L 1982 617 11264,L 1984 1976 5958,L 1989 1981 402,L 1992 1937 528,L 2004 1949 496,L 2019 654 54486,L 2021 2020 20694,L 2028 2020 11264,L 2030 2029 1094,L 2065 2029 11264,L 2100 735 22528,L 2104 2076 842,L 2148 783 115,L 2150 2149 372,L 2185 2184 131660,L 2187 2186 33792,L 2189 824 22528]
private def c0_5 : List ZigzagEntry := [L 2191 2190 471,L 2195 2185 19456,L 2197 832 11264,L 2199 2189 11264,L 2202 2192 17408,L 2204 2194 43957,L 2206 2205 33792,L 2208 2207 11264,L 2210 2201 11264,L 2213 2204 21429,L 2215 1929 9402,L 2228 863 434,L 2244 879 7355,L 2250 2195 8192,L 2252 2251 47534,L 2254 2253 20910,L 2256 2201 1536,L 2259 2204 11264,L 2261 2260 11264,L 2263 2254 8192,L 2269 2214 6994,L 2289 2288 9913,L 2294 2293 14069,L 2298 2297 20425,L 2300 2297 505,L 2302 2300 22528,L 2305 940 39594,L 2307 942 7168,L 2311 2266 3072,L 2328 2327 11264,L 2334 2333 11264,L 2339 2338 11264,L 2343 2342 14722,L 2346 2343 3458,L 2347 2345 11264,L 2349 2348 10603,L 2355 2319 11264,L 2361 2325 384,L 2365 2359 3072,L 2370 2369 10240,L 2375 2374 11352,L 2379 2378 11264,L 2382 2381 33792,L 2384 2382 22528,L 2386 1021 11264,L 2389 2361 11264,L 2391 2363 11264,L 2399 2394 11264,L 2404 2400 11264,L 2408 2405 11264,L 2411 2409 11264,L 2413 2412 11264,L 2416 2395 11264,L 2418 2397 11264,L 2420 2415 1327,L 2425 2421 33792,L 2429 2426 23518,L 2432 2430 11264,L 2434 2433 22528,L 2436 2421 11264,L 2438 2423 11264,L 2440 2425 22528,L 2443 2442 16384,L 2444 2441 18910,L 2446 2445 10411,L 2448 2447 11264,L 2450 2440 11264,L 2452 2442 11264,L 2454 2444 22528,L 2456 2455 59134,L 2458 2456 36606,L 2459 2458 9661,L 2461 2455 11264,L 2463 2457 22528,L 2465 2464 1389,L 2467 2464 3027,L 2473 2253 4096,L 2480 2260 16966,L 2481 2480 11264,L 2487 2478 6828,L 2493 2273 3072,L 2495 2275 11264,L 2500 2280 10240,L 2502 2282 11264,L 2507 2287 11264,L 2511 2291 11264,L 2513 2293 11264,L 2516 2296 11264,L 2517 2297 10814,L 2519 2299 12150,L 2522 2302 11264,L 2527 2482 609,L 2548 2547 11264,L 2554 2553 22528,L 2559 2558 22528,L 2563 2562 22528,L 2564 2561 22578,L 2566 2565 47078,L 2568 2566 16730,L 2572 2536 7845,L 2574 2538 11264,L 2576 2540 10160,L 2584 2583 18453,L 2590 2589 11264,L 2595 2375 88,L 2596 2592 10781,L 2600 2597 11264,L 2603 2601 11264,L 2605 2604 11264,L 2608 2580 11607,L 2609 2608 343,L 2611 2583 11264,L 2618 2617 22528,L 2623 2622 11264,L 2627 2626 11264,L 2630 2629 33792,L 2632 2630 22528,L 2635 2614 13312,L 2637 2616 11264,L 2639 2618 11264,L 2644 2643 22528,L 2648 2647 11264,L 2651 2650 49152,L 2653 2651 37888,L 2656 2641 11264,L 2658 2643 11264,L 2660 2645 22528,L 2664 2649 4574]
private def c0_6 : List ZigzagEntry := [L 2666 2665 11264,L 2668 2667 11264,L 2670 2660 11264,L 2672 2662 11264,L 2674 2664 22528,L 2676 2675 67584,L 2678 2677 18432,L 2679 2678 7168,L 2681 2675 11264,L 2683 2677 33792,L 2685 2684 33792,L 2687 2686 11264,L 2689 2688 11264,L 2691 2690 76047,L 2693 2692 11264,L 2696 1331 2669,L 2699 2691 11264,L 2701 2700 11264,L 2704 2539 11264,L 2707 1342 9481,L 2709 2544 11264,L 2711 2546 7223,L 2715 2550 11264,L 2717 2552 5836,L 2719 2554 11264,L 2721 2556 10866,L 2723 2558 11264,L 2726 2561 11264,L 2728 2563 11264,L 2730 2565 11264,L 2732 2567 11264,L 2735 1370 1497,L 2740 2575 944,L 2749 2748 40688,L 2755 2754 22528,L 2760 2759 22528,L 2764 2763 40425,L 2767 2766 49290,L 2769 2604 397,L 2770 2769 22528,L 2773 2745 17495,L 2774 2773 559,L 2776 2748 11264,L 2783 2782 22528,L 2788 2787 11264,L 2789 2785 11030,L 2793 2790 11264,L 2796 2794 11264,L 2798 2797 20618,L 2801 2780 11264,L 2803 2782 11264,L 2805 2800 11264,L 2808 2787 614,L 2810 2806 33792,L 2813 2812 11264,L 2816 2815 33792,L 2818 2816 22528,L 2821 2806 11264,L 2823 2808 11264,L 2825 2810 22528,L 2829 2826 33792,L 2832 2830 11264,L 2834 2833 22528,L 2836 2826 11264,L 2838 2828 11264,L 2840 2837 4709,L 2841 2840 95739,L 2843 2842 11264,L 2845 2839 11264,L 2847 2841 90112,L 2849 2847 78848,L 2851 2848 22528,L 2853 2850 56320,L 2864 2744 7164,L 2866 2746 28672,L 2868 2748 33792,L 2871 2751 22528,L 2873 2753 11264,L 2875 2755 11264,L 2877 2757 9908,L 2879 2759 11264,L 2881 2761 11264,L 2882 2878 1575,L 2884 2764 29161,L 2886 2766 22528,L 2888 2886 11264,L 2889 2887 6633,L 2891 2771 7830,L 2894 2866 17408,L 2896 2868 22528,L 2903 2902 56320,L 2908 2907 22528,L 2912 2911 23317,L 2915 2914 58230,L 2917 2915 13174,L 2918 2917 1910,L 2921 2900 33792,L 2923 2902 33510,L 2925 2904 4096,L 2930 2926 45056,L 2934 2931 22961,L 2937 2935 11264,L 2939 2938 22528,L 2942 2927 11264,L 2944 2929 11264,L 2948 2933 6144,L 2949 2934 11697,L 2951 2948 11264,L 2953 2833 7264,L 2954 2939 11264,L 2956 2946 11264,L 2958 2948 22528,L 2960 2950 9312,L 2962 2960 67584,L 2964 2963 11264,L 2966 2960 11264,L 2968 2962 33792,L 2970 2969 33792,L 2972 2971 11264,L 2974 2854 33792,L 2976 2975 11264,L 2980 2896 11264,L 2983 2899 11264,L 2985 2901 11264,L 2987 2903 11264,L 2989 2905 11264,L 2991 2907 11264,L 2993 2909 11264]
private def c0_7 : List ZigzagEntry := [L 2995 2911 14198,L 2997 2913 11264,L 2998 2995 2934,L 3000 2998 11264,L 3002 3001 11264,L 3005 2921 22528,L 3007 2923 22246,L 3013 3012 56320,L 3017 2996 789,L 3018 3015 28155,L 3020 3019 73493,L 3022 3020 28099,L 3025 2941 45150,L 3027 3012 33792,L 3029 3025 33886,L 3032 3031 22528,L 3033 3030 41257,L 3036 3034 11264,L 3038 3023 5571,L 3039 2955 11264,L 3041 3031 11264,L 3043 3033 33792,L 3046 3044 90112,L 3048 3038 33792,L 3050 3044 22528,L 3052 3046 56320,L 3054 3048 22528,L 3056 3055 11264,L 3058 2974 22528,L 3062 3006 11546,L 3063 3062 282,L 3066 3010 33792,L 3068 3012 11264,L 3070 3014 44962,L 3072 3016 23552,L 3074 3018 16891,L 3076 3020 45056,L 3078 3076 33792,L 3081 3066 22528,L 3083 3027 22528,L 3085 3029 22622,L 3086 3030 3589,L 3088 3032 11264,L 3089 3086 73221,L 3091 3090 151552,L 3093 3078 11264,L 3095 3085 33792,L 3097 3087 67584,L 3099 3096 11264,L 3102 3092 11264,L 3104 3094 11264,L 3106 3100 22528,L 3108 3106 11264,L 3110 3054 11264,L 3112 3109 33792,L 3114 3058 11264,L 3116 3081 11264,L 3118 3083 11264,L 3120 3085 11264,L 3122 3087 22528,L 3124 3089 67584,L 3126 3091 154624,L 3128 3126 143360,L 3130 3095 22528,L 3132 3097 45056,L 3134 3124 56320,L 3136 3101 11264,L 3138 3137 45056,L 3140 3134 33792,L 3142 3107 11264,L 3144 3109 11264,L 3146 3143 101376,L 3148 3145 75776,L 3150 3130 11264,L 3152 3132 11264,L 3154 3134 11264,L 3156 3155 11264,L 3158 3138 33792,L 3160 3140 22528,L 3162 3161 22528,L 3164 3158 11264,L 3166 3146 90112,L 3168 3148 11264,L 3170 3160 11264,L 3172 3162 11264,L 3174 3173 11264,L 3176 3166 33792,L 3178 3177 22528,L 3180 3176 22528,L 3182 3178 11264,L 3184 1819 3072,L 3186 3185 144012,L 3188 3187 71319,L 3192 3191 12288,L 3196 3186 45056,L 3198 3188 60055,L 3199 3198 3735,L 3201 3191 47034,L 3203 3193 33792,L 3205 3195 34278,L 3209 3208 25851,L 3213 3212 7186,L 3216 3208 14032,L 3218 3210 15021,L 3220 3212 11264,L 3222 3214 22528,L 3226 3225 7599,L 3232 3231 11264,L 3235 3229 11264,L 3239 3238 4929,L 3242 3238 11264,L 3246 3245 11264,L 3251 3196 33792,L 3253 3198 45056,L 3255 3200 33792,L 3257 3202 11264,L 3260 3205 23014,L 3262 3261 57854,L 3264 3209 31090,L 3266 3211 6964,L 3268 3259 9972,L 3269 3260 486,L 3271 3216 6865,L 3272 3217 14003,L 3275 3267 11264,L 3278 3223 22528,L 3280 3225 11412,L 3284 3229 13312]
private def c0_8 : List ZigzagEntry := [L 3286 3231 22760,L 3291 3236 24251,L 3293 3238 8383,L 3300 3245 13167,L 3305 3250 23480,L 3309 3308 11264,L 3315 3307 20026,L 3317 3272 2739,L 3318 3310 16931,L 3320 3312 11264,L 3324 3323 12771,L 3330 3324 957,L 3335 3329 8348,L 3349 3347 1964,L 3351 3315 8762,L 3354 3318 5667,L 3360 3324 550,L 3363 3327 3072,L 3374 3338 3072,L 3381 3345 10240,L 3388 3387 35941,L 3394 3388 22528,L 3397 3391 3072,L 3401 3400 8985,L 3415 3394 11264,L 3421 3400 8423,L 3425 3404 11264,L 3432 3411 6144,L 3441 3437 5603,L 3444 3440 11264,L 3455 3445 8211,L 3472 3252 22528,L 3474 3254 11264,L 3476 3256 13242,L 3478 3258 11264,L 3481 3261 33382,L 3483 3263 11264,L 3486 3485 471,L 3489 3269 7641,L 3491 3271 10368,L 3498 3278 11264,L 3506 3286 232,L 3520 3300 1903,L 3525 3305 11264,L 3527 3526 24709,L 3529 3528 11264,L 3531 3311 1964,L 3532 3312 11264,L 3535 3527 13445,L 3549 3548 28277,L 3555 3554 45914,L 3560 3559 45056,L 3564 3563 33792,L 3567 3566 45056,L 3569 3567 11264,L 3572 3536 5437,L 3574 3538 11264,L 3576 3540 11264,L 3585 3584 45056,L 3591 3590 22528,L 3596 3595 22528,L 3600 3599 40503,L 3603 3602 49609,L 3605 3603 22528,L 3607 3387 22528,L 3608 3580 7380,L 3610 3582 11264,L 3612 3584 11264,L 3614 3608 344,L 3620 3615 33792,L 3625 3621 22528,L 3629 3626 22528,L 3632 3630 11264,L 3634 3633 11264,L 3637 3616 11264,L 3639 3618 11264,L 3641 3620 22528,L 3646 3642 33792,L 3650 3647 11264,L 3653 3651 11264,L 3655 3654 11264,L 3657 3642 11264,L 3659 3644 11264,L 3661 3646 22528,L 3664 3663 22528,L 3667 3666 21929,L 3669 3668 22528,L 3671 3661 11264,L 3673 3663 11264,L 3675 3665 22528,L 3677 3676 68183,L 3679 3677 67584,L 3681 3675 11264,L 3683 3682 11264,L 3685 3679 11264,L 3687 3684 22528,L 3689 3686 22528,L 3692 3691 42640,L 3696 3695 2675,L 3700 3692 31376,L 3702 3694 11264,L 3703 3695 3469,L 3705 3540 26624,L 3707 3699 12503,L 3709 3708 10400,L 3711 3546 11264,L 3713 3548 33792,L 3717 3552 11264,L 3719 3554 11264,L 3722 3557 11264,L 3724 3559 11264,L 3726 3561 11264,L 3728 3563 24217,L 3730 3727 11264,L 3731 3728 12953,L 3734 3732 2001,L 3741 3705 8741,L 3743 3707 1239,L 3750 3749 35101,L 3756 3755 22528,L 3761 3760 23304,L 3765 3761 776,L 3766 3763 11264,L 3769 3767 11264,L 3771 3770 11264,L 3773 3772 463,L 3775 3747 11264,L 3777 3749 68513]
private def c0_9 : List ZigzagEntry := [L 3784 3783 42086,L 3790 3786 20241,L 3802 3781 11264,L 3804 3783 11264,L 3806 3801 20566,L 3811 3807 24815,L 3822 3807 11264,L 3836 3826 11264,L 3865 3745 11264,L 3867 3747 54808,L 3869 3749 11264,L 3871 3751 8075,L 3873 3753 11264,L 3875 3755 11264,L 3877 3872 11264,L 3879 3759 11264,L 3881 3761 11264,L 3883 3763 22528,L 3885 3765 53173,L 3887 3767 55221,L 3889 3887 43957,L 3890 3888 30645,L 3892 3772 11490,L 3894 3866 11264,L 3896 3868 22528,L 3898 3897 11264,L 3905 3900 67584,L 3921 3900 33792,L 3923 3803 6144,L 3924 3903 45056,L 3926 3905 22528,L 3941 3926 11264,L 3946 3931 22528,L 3977 3976 19101,L 3980 3896 11264,L 3983 3977 7837,L 3985 3901 11264,L 3987 3903 11264,L 3989 3905 33792,L 3994 3910 11264,L 4006 3922 22528,L 4008 3924 33792,L 4009 3988 3864,L 4015 4011 67584,L 4026 4011 20305,L 4040 4030 11264,L 4062 4006 11264,L 4064 4008 22528,L 4066 4010 11264,L 4071 4015 56320,L 4082 4026 33792,L 4096 4086 33792,L 4121 4117 11264,L 4151 4131 11264,L 4187 3472 11264,L 4189 4188 11264,L 4191 3476 438,L 4197 4196 32421,L 4199 3484 8562,L 4205 4197 11940,L 4226 3511 1723,L 4242 4241 31798,L 4245 3530 3864,L 4252 3537 9216,L 4254 3539 18330,L 4256 3541 22528,L 4260 3545 12288,L 4262 3547 22528,L 4264 3549 17013,L 4267 3552 33792,L 4269 3554 29708,L 4271 3556 11264,L 4273 3558 33792,L 4275 3560 22528,L 4277 3562 33792,L 4279 4278 11264,L 4281 3566 19011,L 4283 4281 7747,L 4288 4252 364,L 4290 4254 7066,L 4292 4256 11264,L 4296 3581 22528,L 4298 3583 22528,L 4300 3585 22528,L 4302 3587 62015,L 4304 3589 12692,L 4306 3591 11264,L 4308 3593 11264,L 4310 3595 11264,L 4312 3597 11264,L 4314 3599 11264,L 4316 3601 11264,L 4318 3603 15817,L 4319 4317 11264,L 4321 4320 11264,L 4324 4296 11264,L 4326 4298 11264,L 4328 4300 11264,L 4330 4302 39487,L 4332 3617 22890,L 4333 3618 20738,L 4335 4330 28449,L 4337 3622 11264,L 4339 3624 11264,L 4341 3626 11264,L 4343 3628 24873,L 4345 3630 22528,L 4346 4343 13609,L 4348 4346 33792,L 4351 4330 11264,L 4353 4332 13054,L 4354 4353 1790,L 4356 4335 17185,L 4358 3643 22528,L 4360 3645 22528,L 4362 3647 22528,L 4364 3649 22528,L 4366 3651 33792,L 4368 4366 22528,L 4370 4349 11264,L 4372 4357 11264,L 4374 4359 11264,L 4376 4361 22528,L 4378 3663 63488,L 4380 4377 33792,L 4381 4378 18432,L 4383 3668 11264,L 4385 4384 33792]
private def c0_10 : List ZigzagEntry := [L 4387 4377 11264,L 4389 4388 11264,L 4391 3676 45056,L 4393 4391 33792,L 4395 4385 22528,L 4397 3682 11264,L 4399 4393 22528,L 4401 4395 11264,L 4403 4400 33792,L 4405 4404 11264,L 4407 4406 31203,L 4410 3695 11264,L 4414 3699 11264,L 4416 4415 2426,L 4420 3705 6619,L 4421 3706 3029,L 4425 4260 1024,L 4427 4262 11264,L 4429 3714 5515,L 4432 4267 22528,L 4434 4269 18444,L 4436 3721 11264,L 4438 4273 22528,L 4440 4275 11264,L 4442 4277 22528,L 4444 3729 11264,L 4446 3731 22812,L 4448 3733 22528,L 4452 4416 1203,L 4465 4464 34995,L 4470 4469 1024,L 4472 4467 22528,L 4477 4473 56320,L 4481 4478 56320,L 4483 4482 111229,L 4485 4484 22528,L 4487 3772 12622,L 4489 4461 27648,L 4491 4463 11264,L 4493 3778 11264,L 4500 4495 33792,L 4516 4495 11264,L 4518 4497 14837,L 4519 4518 3573,L 4521 4500 22528,L 4526 4522 30410,L 4537 4522 22528,L 4551 4541 11264,L 4581 4461 11264,L 4583 4463 33792,L 4585 4465 22528,L 4587 4467 11264,L 4589 4469 45056,L 4591 4471 33792,L 4593 4473 30650,L 4594 4474 56320,L 4596 4476 33792,L 4598 4478 11264,L 4600 4480 45056,L 4602 4482 23627,L 4604 3889 32693,L 4605 4604 11264,L 4607 4487 1358,L 4609 4489 16384,L 4610 4582 1512,L 4612 4492 22528,L 4619 4618 11264,L 4625 4621 22528,L 4637 4616 49152,L 4639 4618 113142,L 4640 4639 10370,L 4646 4642 56320,L 4657 4642 11264,L 4671 4661 11264,L 4693 3978 11264,L 4695 4611 11264,L 4697 3982 11264,L 4700 4616 11264,L 4702 4618 22528,L 4704 4620 33792,L 4709 4625 11264,L 4721 4637 33792,L 4723 4639 67584,L 4725 4704 22528,L 4740 4025 21202,L 4745 4741 22528,L 4776 4720 11264,L 4778 4722 22528,L 4780 4779 11264,L 4782 4726 33792,L 4796 4740 9938,L 4801 4786 63304,L 4832 4797 11264,L 4846 4811 22528,L 4902 4901 45807,L 4906 4905 6144,L 4910 4902 34543,L 4912 4904 11264,L 4915 4907 14621,L 4919 4918 11264,L 4923 4428 11264,L 4927 4432 11264,L 4929 4434 11264,L 4930 4924 10406,L 4933 4438 11264,L 4936 4441 11264,L 4938 4443 11967,L 4939 4938 703,L 4941 4446 11548,L 4943 4448 11264,L 4947 4911 9000,L 4953 4917 21712,L 4955 4460 11264,L 4957 4462 45056,L 4959 4464 27759,L 4960 4465 11264,L 4963 4468 11264,L 4965 4470 22528,L 4967 4931 622,L 4968 4473 11264,L 4970 4475 11264,L 4972 4477 11264,L 4974 4479 20081,L 4975 4974 8817,L 4977 4482 11264,L 4979 4484 11264,L 4981 4980 22528,L 4985 4490 56320]
private def c0_11 : List ZigzagEntry := [L 4987 4492 45056,L 4991 4496 34816,L 4993 4498 22528,L 4995 4990 22528,L 5000 4996 45056,L 5012 4991 23552,L 5014 5013 11264,L 5016 4995 11264,L 5021 5000 33792,L 5036 5021 22528,L 5066 4946 12015,L 5070 5069 838,L 5074 4954 2048,L 5077 4957 33792,L 5079 4959 22949,L 5082 4962 22528,L 5084 4589 33792,L 5086 4591 22528,L 5088 4593 22528,L 5090 4595 22528,L 5092 4597 22528,L 5094 4599 45056,L 5096 4601 22528,L 5098 4603 45056,L 5100 5098 33792,L 5102 4982 11264,L 5104 4984 17408,L 5106 4986 53633,L 5108 4988 11264,L 5115 5110 33792,L 5131 5110 22528,L 5132 5012 12288,L 5133 5013 11787,L 5134 4639 23924,L 5135 5114 90112,L 5137 4642 36909,L 5151 5031 10064,L 5156 4661 22528,L 5187 5186 11264,L 5190 5106 42369,L 5192 5191 929,L 5195 5111 22528,L 5197 5113 11264,L 5200 5116 33792,L 5215 5194 22528,L 5217 5196 11264,L 5219 5135 67584,L 5225 5141 56541,L 5236 5221 33792,L 5250 5240 11264,L 5272 4777 11264,L 5274 5218 11264,L 5277 5221 38183,L 5291 5235 7540,L 5296 5281 128184,L 5327 5292 11264,L 5331 5296 71864,L 5361 5341 22528,L 5407 5077 22528,L 5409 5079 11685,L 5412 5082 11264,L 5414 5084 22528,L 5416 5086 11264,L 5418 5088 11264,L 5420 5090 11264,L 5422 5092 11264,L 5424 5094 11264,L 5426 5096 11264,L 5428 5425 11264,L 5430 5100 22528,L 5434 5104 11264,L 5436 5408 11264,L 5440 5110 11264,L 5442 5112 11264,L 5444 5443 11264,L 5446 5116 22528,L 5461 5131 11264,L 5463 5133 56320,L 5465 5135 11264,L 5471 5467 11264,L 5486 5482 33792,L 5516 5186 7523,L 5518 5188 11264,L 5520 5190 31105,L 5524 5194 17877,L 5526 5196 33792,L 5528 5198 22528,L 5530 5200 22528,L 5545 5524 1845,L 5547 5463 45056,L 5549 5219 45056,L 5565 5235 9528,L 5570 5555 157696,L 5602 5546 54272,L 5604 5548 33792,L 5607 5277 4391,L 5611 5281 11264,L 5626 5570 33792,L 5657 5622 45056,L 5671 5636 11264,L 5727 5726 12755,L 5730 5520 19841,L 5733 5727 1491,L 5734 5728 3072,L 5736 5526 22528,L 5738 5528 11264,L 5744 5534 11264,L 5757 5736 11264,L 5759 5758 11264,L 5761 5551 33792,L 5776 5761 11264,L 5790 5780 90112,L 5813 5603 22528,L 5815 5605 22528,L 5817 5812 20480,L 5832 5622 11264,L 5846 5790 78848,L 5871 5661 56320,L 5901 5881 45056,L 5939 5813 11264,L 5941 5815 11264,L 5947 5821 11264,L 5962 5958 11264,L 5993 5867 22528,L 6007 5997 22528,L 6063 5993 11264,L 6077 6007 11264,L 6132 6097 11264]
private def s0 : List ZigzagEntry := (((c0_0 ++ (c0_1 ++ c0_2)) ++ (c0_3 ++ (c0_4 ++ c0_5))) ++ ((c0_6 ++ (c0_7 ++ c0_8)) ++ (c0_9 ++ (c0_10 ++ c0_11))))
private def c1_0 : List ZigzagEntry := [L 3 2 58829,L 7 6 166348,L 11 10 57675,L 14 13 41897,L 15 14 30633,L 17 5 183366,L 19 7 155084,L 21 9 91136,L 23 11 46411,L 26 15 21878,L 28 17 47654,L 30 19 115239,L 33 22 4638,L 36 26 110966,L 38 28 36390,L 40 39 11264,L 42 41 11264,L 45 35 45056,L 47 46 53722,L 51 50 11264,L 53 52 21273,L 56 48 64818,L 58 50 70656,L 59 58 6055,L 61 53 19494,L 62 61 10,L 66 65 28271,L 70 64 11264,L 72 66 17007,L 74 73 2514,L 77 76 22528,L 81 77 11264,L 84 80 33775,L 86 85 22528,L 89 87 38458,L 92 91 45056,L 94 16 45056,L 96 95 23072,L 98 20 51915,L 100 22 51351,L 102 24 33792,L 104 93 11264,L 106 105 33792,L 108 30 103975,L 110 32 78848,L 112 101 7423,L 114 36 99702,L 116 115 112640,L 118 117 11264,L 120 110 67584,L 122 121 11264,L 124 46 152102,L 126 48 11264,L 128 127 11264,L 130 52 43138,L 131 130 11264,L 133 55 22528,L 135 134 31026,L 137 136 22528,L 139 61 20186,L 141 63 144532,L 143 65 24376,L 145 67 19660,L 147 69 33792,L 149 148 10723,L 151 73 27417,L 153 75 33792,L 155 154 72148,L 157 79 22528,L 159 155 25277,L 161 83 22293,L 163 85 112325,L 165 87 22528,L 167 89 27194,L 170 169 56320,L 173 107 544,L 176 175 11264,L 180 170 45056,L 182 116 101376,L 184 183 22528,L 186 120 33792,L 188 178 39609,L 191 190 33792,L 195 194 27895,L 198 132 274,L 199 191 22528,L 201 135 19762,L 203 195 16631,L 205 197 11264,L 208 207 11264,L 211 204 25005,L 214 148 11264,L 216 210 27064,L 218 212 9543,L 221 220 22528,L 223 222 22657,L 226 160 9804,L 228 224 11264,L 231 230 44,L 233 231 11264,L 236 235 11264,L 238 237 11264,L 240 185 11264,L 243 188 11264,L 245 190 11264,L 247 246 11264,L 249 194 42425,L 251 196 36537,L 252 251 5817,L 254 199 11264,L 256 248 11264,L 258 257 8633,L 260 259 11264,L 262 207 45056,L 264 209 11264,L 266 211 11264,L 268 213 22528,L 270 269 11264,L 272 217 16384,L 274 268 11264,L 276 221 11264,L 278 223 11393,L 280 225 11264,L 282 278 129,L 284 229 22843,L 286 231 22528,L 287 285 315,L 289 234 11438]
private def c1_1 : List ZigzagEntry := [L 292 291 2283,L 295 294 28726,L 299 291 33792,L 301 293 22528,L 303 295 17462,L 305 297 20240,L 308 307 42301,L 314 308 23486,L 316 271 6179,L 317 311 11264,L 319 313 11264,L 323 322 6169,L 326 322 263,L 330 329 22528,L 333 331 11371,L 335 299 22528,L 337 301 11264,L 339 303 10480,L 341 340 2288,L 343 307 11264,L 345 309 6852,L 346 310 7519,L 348 312 5429,L 349 313 22528,L 351 345 11264,L 355 349 11264,L 357 356 20247,L 358 353 56,L 359 354 2023,L 361 357 11264,L 364 360 11264,L 366 365 22548,L 368 366 11284,L 370 334 11264,L 374 373 25034,L 378 372 22528,L 380 374 13770,L 382 354 85,L 383 377 22528,L 387 386 6075,L 390 362 38,L 391 363 7843,L 392 388 11264,L 396 368 20,L 397 395 22528,L 400 379 11264,L 402 381 7398,L 404 383 11264,L 408 407 10418,L 410 406 8868,L 412 408 8497,L 414 393 33792,L 416 395 11264,L 418 397 11264,L 421 420 33792,L 425 421 22528,L 427 423 22528,L 430 429 45056,L 433 431 22528,L 436 426 11264,L 438 428 11264,L 440 430 22528,L 442 440 11264,L 444 434 11264,L 448 446 22528,L 451 448 11264,L 453 450 11264,L 456 92 33792,L 458 94 33792,L 460 459 33792,L 462 98 22528,L 464 100 40087,L 466 102 22528,L 468 467 45056,L 470 459 33792,L 472 108 92711,L 474 463 6126,L 476 112 11264,L 478 114 88438,L 480 479 61814,L 482 481 22528,L 484 483 23121,L 486 485 12806,L 488 124 140838,L 490 489 11264,L 492 483 11264,L 494 130 33792,L 496 132 22528,L 498 134 11264,L 500 136 11264,L 502 494 22528,L 504 140 22528,L 506 142 8132,L 507 506 4096,L 509 145 8396,L 511 147 22528,L 513 512 11264,L 515 151 12057,L 517 153 22528,L 519 155 35607,L 521 157 11264,L 523 519 25455,L 525 161 10980,L 527 163 33792,L 529 165 11264,L 531 167 15930,L 533 169 157216,L 535 171 102256,L 537 173 90112,L 539 175 56857,L 541 177 33792,L 543 179 67584,L 545 535 90992,L 546 545 79728,L 548 538 67584,L 550 484 11857,L 552 542 30143,L 554 190 186974,L 556 192 4096,L 557 548 11264,L 560 196 41530,L 562 198 22528,L 564 556 35456,L 566 202 11264,L 568 502 11264,L 571 207 19920,L 572 565 11264,L 574 573 34320]
private def c1_2 : List ZigzagEntry := [L 576 569 3072,L 577 213 47065,L 579 573 21649,L 581 575 11264,L 584 220 40960,L 586 222 21038,L 588 224 33960,L 589 585 1419,L 591 227 3070,L 593 229 54938,L 595 231 22528,L 597 531 4666,L 599 544 33792,L 601 237 11264,L 603 548 22528,L 605 241 11264,L 607 552 19249,L 609 554 164446,L 611 610 98869,L 613 558 69905,L 614 613 19149,L 616 607 7985,L 618 563 11264,L 620 619 36591,L 622 614 14962,L 625 617 11264,L 627 626 33792,L 629 574 11792,L 632 577 22528,L 634 579 10385,L 639 584 22528,L 641 586 11264,L 644 589 8839,L 647 643 581,L 649 594 10445,L 653 598 11264,L 655 654 48611,L 657 656 24300,L 659 658 11264,L 661 660 29,L 663 655 37888,L 665 657 15066,L 666 658 734,L 670 662 22528,L 672 671 13459,L 674 667 404,L 677 313 32814,L 679 634 695,L 683 677 11264,L 685 684 16070,L 688 324 11264,L 693 329 21362,L 695 331 11264,L 698 334 22528,L 700 699 4096,L 702 666 11915,L 706 670 11264,L 708 672 6974,L 710 346 412,L 714 708 1187,L 719 713 583,L 721 685 4806,L 729 693 9894,L 734 698 11264,L 736 735 34642,L 738 737 22528,L 741 377 11906,L 743 737 22791,L 745 739 6364,L 748 384 38914,L 750 386 7160,L 753 749 11264,L 762 398 22643,L 764 743 11527,L 766 402 33,L 770 749 4740,L 773 752 219,L 780 759 273,L 784 420 57088,L 786 422 30579,L 788 424 19241,L 790 786 11264,L 793 429 11264,L 799 789 11264,L 808 798 11264,L 810 809 10009,L 813 811 11264,L 817 814 81,L 820 819 96692,L 824 823 33792,L 828 827 28704,L 831 821 19155,L 833 823 40960,L 834 833 1779,L 836 550 593,L 837 827 33921,L 839 829 37222,L 841 840 48551,L 845 844 22528,L 849 841 52050,L 851 843 3555,L 853 845 11264,L 856 848 34798,L 860 859 8491,L 865 859 8917,L 866 865 348,L 869 863 22246,L 873 868 98,L 874 588 111,L 877 876 491,L 880 879 33792,L 883 881 11264,L 886 831 7891,L 887 832 22528,L 889 888 18915,L 891 836 20879,L 893 838 6176,L 895 840 26201,L 897 842 25717,L 898 843 32760,L 899 898 21496,L 901 846 22528,L 903 617 1449,L 903 894 3430,L 905 897 21280,L 907 899 11264,L 909 854 11078,L 911 856 23534]
private def c1_3 : List ZigzagEntry := [L 913 912 23246,L 916 861 6144,L 918 863 23222,L 920 919 718,L 924 869 12440,L 926 925 11264,L 929 874 10699,L 931 927 490,L 934 879 19674,L 936 881 11770,L 940 895 14937,L 943 942 10781,L 947 946 11264,L 950 942 32428,L 952 666 2100,L 954 946 13312,L 958 957 14690,L 964 958 3426,L 965 964 909,L 969 924 1176,L 971 970 8867,L 980 979 64,L 985 949 22528,L 987 986 6223,L 989 703 301,L 992 956 10345,L 997 961 2428,L 1008 972 3072,L 1015 979 11492,L 1017 981 11264,L 1022 1021 34547,L 1026 1025 5706,L 1029 1023 11264,L 1033 1027 18492,L 1035 1034 13405,L 1047 1045 5624,L 1052 1031 438,L 1056 1035 2141,L 1057 1036 2237,L 1061 775 681,L 1065 779 515,L 1069 1048 11870,L 1075 789 396,L 1076 1072 7325,L 1083 1081 397,L 1089 1079 11264,L 1094 1084 11971,L 1098 1096 8155,L 1105 885 11264,L 1107 1106 37000,L 1109 889 7651,L 1111 1110 1024,L 1113 1112 129,L 1116 1107 14472,L 1117 1116 15360,L 1119 899 18424,L 1121 901 11264,L 1124 1116 9441,L 1126 906 7652,L 1131 911 12270,L 1134 1127 250,L 1138 918 11958,L 1145 925 12146,L 1147 927 3726,L 1156 936 506,L 1161 941 20624,L 1162 1161 17918,L 1164 944 4096,L 1169 949 5919,L 1172 1171 125,L 1174 1166 8487,L 1176 1168 11204,L 1179 1134 129,L 1183 963 615,L 1199 979 6837,L 1204 984 22528,L 1206 986 2611,L 1209 1208 315,L 1214 994 86,L 1226 1006 3072,L 1240 1204 11264,L 1242 1241 21208,L 1247 1027 11264,L 1254 1034 4384,L 1256 1036 782,L 1268 1048 22528,L 1270 1249 366,L 1275 1055 1776,L 1289 1268 11264,L 1291 1290 11264,L 1294 1074 7027,L 1301 1081 2879,L 1309 1299 236,L 1316 1096 11264,L 1320 1100 669,L 1328 1327 45056,L 1332 1331 22528,L 1335 1327 33792,L 1337 1329 32240,L 1339 1331 33096,L 1341 1333 33792,L 1347 1182 592,L 1350 1344 11264,L 1354 1348 11264,L 1358 1357 875,L 1361 1357 5612,L 1365 1364 11264,L 1370 1334 24025,L 1372 1336 22528,L 1374 1338 2083,L 1377 1341 22528,L 1379 1378 24854,L 1382 1346 8267,L 1385 1379 9477,L 1391 1355 22528,L 1393 1357 11264,L 1400 1364 16014,L 1404 1402 246,L 1407 1406 34389,L 1413 1407 23125,L 1416 1410 6666,L 1420 1419 102,L 1434 1413 11861,L 1440 1419 6042,L 1444 1423 11678,L 1454 1433 9148,L 1460 1456 5030,L 1465 1464 5954]
private def c1_4 : List ZigzagEntry := [L 1481 1480 11264,L 1491 1371 11264,L 1493 1373 9712,L 1497 1377 11264,L 1499 1379 9494,L 1515 1395 2048,L 1522 1402 11264,L 1525 1405 11264,L 1527 1526 19456,L 1532 1412 22528,L 1534 1528 3072,L 1539 1419 11264,L 1541 1421 2983,L 1548 1428 11264,L 1553 1433 11264,L 1564 1444 414,L 1576 1575 11354,L 1579 1459 11264,L 1584 1464 7148,L 1600 1480 11264,L 1611 1610 48805,L 1615 1614 10044,L 1618 1612 17452,L 1620 1614 18916,L 1622 1616 34355,L 1631 1627 11264,L 1636 1634 11264,L 1639 1618 6188,L 1641 1620 6568,L 1644 1623 16384,L 1646 1625 10240,L 1652 1648 1126,L 1655 1634 12209,L 1664 1660 2083,L 1669 1668 3899,L 1676 1592 698,L 1678 1668 8777,L 1694 1638 11264,L 1700 1644 5120,L 1704 1699 563,L 1711 1655 945,L 1716 1660 7397,L 1719 1663 9579,L 1723 1667 2758,L 1740 1684 11264,L 1742 1736 639,L 1751 1750 23313,L 1755 1751 12049,L 1758 1754 10240,L 1766 1756 11264,L 1787 1767 415,L 1814 1813 1024,L 1820 455 11264,L 1822 457 11264,L 1824 459 11264,L 1826 461 6053,L 1828 463 58071,L 1831 466 11264,L 1833 468 22528,L 1835 470 22528,L 1837 472 81447,L 1839 1828 46807,L 1841 1830 3926,L 1843 1833 11264,L 1845 480 11264,L 1847 482 11264,L 1849 1839 35543,L 1851 1841 6655,L 1852 487 11264,L 1854 1853 118310,L 1856 1855 61990,L 1858 1849 24279,L 1861 496 11264,L 1863 1862 11264,L 1865 1864 11264,L 1867 1866 1751,L 1870 505 34273,L 1872 1871 8556,L 1876 511 11264,L 1878 1877 4698,L 1883 518 17097,L 1887 522 11264,L 1897 532 11264,L 1899 1898 71680,L 1901 1900 45056,L 1903 1837 58919,L 1905 540 34644,L 1908 543 56320,L 1910 1900 4096,L 1912 1846 11054,L 1914 1904 31579,L 1916 1906 8832,L 1919 554 11264,L 1921 1855 11264,L 1923 1922 11264,L 1925 1859 1028,L 1927 1918 22528,L 1929 564 24192,L 1931 1930 4096,L 1936 1870 4994,L 1942 577 2009,L 1949 1883 4809,L 1955 1889 567,L 1963 598 11264,L 1965 600 11264,L 1967 602 11264,L 1969 1914 20315,L 1971 1916 310,L 1974 609 43050,L 1976 611 17222,L 1978 1969 9051,L 1983 1928 5316,L 1985 620 6411,L 1991 626 5852,L 2003 1997 702,L 2006 2001 331,L 2020 2019 43222,L 2027 662 11264,L 2029 2021 9430,L 2037 2030 457,L 2078 713 1387,L 2101 2100 11264,L 2107 742 850,L 2149 784 11636,L 2184 819 142924,L 2186 2185 112524,L 2188 2187 22528,L 2190 1904 4813]
private def c1_5 : List ZigzagEntry := [L 2194 829 55221,L 2196 2186 81360,L 2198 2188 11264,L 2200 2190 21176,L 2203 2193 7437,L 2205 2196 45056,L 2207 2206 22528,L 2209 2200 9912,L 2211 2202 11264,L 2214 849 18258,L 2221 2213 11264,L 2235 870 4620,L 2249 884 20119,L 2251 2196 38660,L 2253 2252 36270,L 2255 2254 2030,L 2257 2202 165,L 2260 1974 31786,L 2262 897 11264,L 2268 903 9405,L 2283 2282 5581,L 2290 2285 3072,L 2295 2291 6144,L 2299 2296 23414,L 2301 2300 3597,L 2304 2249 8855,L 2306 2305 22476,L 2308 2022 416,L 2314 2306 11212,L 2329 2323 3072,L 2335 2330 11264,L 2340 2336 11264,L 2344 2341 11264,L 2346 2345 29673,L 2348 2346 21867,L 2354 2318 11264,L 2356 2320 11264,L 2364 2363 11264,L 2366 2080 1327,L 2371 2366 11264,L 2376 2372 11264,L 2380 2377 11264,L 2383 2381 11264,L 2385 2384 11264,L 2388 2360 11020,L 2390 2362 11264,L 2398 2397 22528,L 2403 2402 11264,L 2407 2406 11264,L 2410 2409 33792,L 2412 2410 22528,L 2415 2394 12591,L 2417 2396 11264,L 2419 2398 11264,L 2424 2423 22528,L 2428 2427 17408,L 2431 2430 45909,L 2433 2431 33792,L 2435 1070 2862,L 2437 2422 11264,L 2439 2424 11264,L 2443 2428 6144,L 2444 2429 14882,L 2446 2431 853,L 2447 2445 19194,L 2449 2434 11264,L 2451 2441 11264,L 2453 2443 11264,L 2455 2445 65278,L 2457 2455 33792,L 2459 1094 1603,L 2460 2454 11264,L 2462 2456 11264,L 2464 2458 15680,L 2466 2463 11264,L 2470 2250 4096,L 2474 1109 4096,L 2480 2471 5562,L 2487 2267 4436,L 2489 2269 2898,L 2494 2274 11264,L 2499 2279 517,L 2501 2281 10240,L 2506 2286 10240,L 2508 2288 11264,L 2512 2292 11264,L 2514 2294 5451,L 2517 1152 450,L 2518 2298 9161,L 2520 2300 11264,L 2525 2305 11264,L 2532 2312 115,L 2549 2543 5747,L 2555 2550 11691,L 2560 2556 11264,L 2564 2519 886,L 2565 2564 936,L 2567 2565 22528,L 2569 2568 5466,L 2573 2537 10608,L 2575 2539 13312,L 2576 2575 1104,L 2585 2579 11264,L 2591 2586 11264,L 2595 2594 11176,L 2599 2598 11264,L 2602 2601 34189,L 2604 2602 22925,L 2607 2579 6144,L 2609 2581 10240,L 2610 2582 3072,L 2612 2584 7189,L 2619 2614 11264,L 2624 2620 11264,L 2628 2625 11264,L 2631 2629 11264,L 2633 2632 11264,L 2636 2615 11264,L 2638 2617 11264,L 2640 2635 2048,L 2645 2641 33792,L 2649 2646 15838,L 2652 2650 11264,L 2654 2653 26624,L 2657 2642 11264,L 2659 2644 11264,L 2663 2662 22528,L 2664 2661 29218]
private def c1_6 : List ZigzagEntry := [L 2667 2665 86016,L 2669 2654 15360,L 2671 2661 11264,L 2673 2663 11264,L 2675 2665 4096,L 2677 2667 63488,L 2679 2669 4096,L 2680 2674 11264,L 2682 2676 56320,L 2684 2682 45056,L 2686 2683 22528,L 2688 2685 22528,L 2690 1325 73809,L 2692 2691 54450,L 2694 1329 7604,L 2698 1333 661,L 2700 2692 31922,L 2703 2538 10017,L 2705 2540 22528,L 2708 2543 4493,L 2710 2545 11264,L 2712 2547 11264,L 2716 2551 11264,L 2718 2553 11264,L 2720 2555 924,L 2722 2557 11264,L 2724 2559 11264,L 2727 2562 11264,L 2729 2564 11264,L 2731 2566 19085,L 2733 2731 11264,L 2736 2700 9394,L 2741 2705 11264,L 2750 2744 10009,L 2756 2751 11264,L 2761 2757 22762,L 2765 2762 22528,L 2768 2766 11264,L 2769 2767 38026,L 2772 2744 235,L 2774 2746 10705,L 2775 2747 11264,L 2777 2749 9563,L 2784 2779 9216,L 2789 2761 234,L 2792 2791 11264,L 2795 2794 43146,L 2797 2795 31882,L 2800 2779 22528,L 2802 2781 11264,L 2804 2783 11264,L 2806 2785 5948,L 2809 2808 22528,L 2811 2790 1988,L 2814 2811 11264,L 2817 2815 11264,L 2819 2818 11264,L 2822 2807 11264,L 2824 2809 11264,L 2828 2827 22528,L 2831 2830 57957,L 2833 2831 41056,L 2835 2825 11264,L 2837 2827 15973,L 2839 2829 22528,L 2841 2831 5637,L 2842 2840 56320,L 2844 2834 11264,L 2846 2840 11264,L 2848 2842 33792,L 2850 2849 67584,L 2852 2851 11264,L 2854 2853 45056,L 2865 2745 11264,L 2867 2747 22528,L 2869 2749 19861,L 2872 2752 11264,L 2874 2754 11264,L 2876 2871 11264,L 2878 2758 12839,L 2880 2760 11264,L 2882 2762 9689,L 2883 2763 11264,L 2885 2765 11264,L 2887 2884 17897,L 2889 2769 4631,L 2890 2770 11264,L 2893 2773 5671,L 2895 2867 11264,L 2897 2869 8597,L 2904 2899 26624,L 2909 2905 22528,L 2913 2910 22528,L 2916 2914 11264,L 2918 2798 9354,L 2920 2899 22528,L 2922 2901 34074,L 2924 2903 33792,L 2929 2928 22528,L 2933 2932 17408,L 2936 2935 55982,L 2938 2936 33792,L 2941 2926 56414,L 2943 2928 11264,L 2945 2930 33792,L 2948 2947 38912,L 2949 2946 25895,L 2952 2950 15264,L 2953 2952 4000,L 2955 2945 22528,L 2957 2947 11264,L 2959 2949 22528,L 2961 2960 67584,L 2963 2962 22528,L 2965 2959 11264,L 2967 2961 56320,L 2969 2967 45056,L 2971 2968 22528,L 2973 2970 22528,L 2975 1610 22528,L 2978 2894 11264,L 2981 1616 11264,L 2984 2900 11264,L 2986 2902 11264,L 2988 2904 11264,L 2990 2906 11264,L 2992 2908 11264,L 2994 2910 11264]
private def c1_7 : List ZigzagEntry := [L 2996 2912 12053,L 2998 2914 19594,L 2999 2915 33792,L 3001 2999 22528,L 3004 2920 11264,L 3006 2922 22810,L 3008 2924 22528,L 3014 3010 56226,L 3017 3016 21739,L 3020 2936 10926,L 3021 3019 22528,L 3023 3022 16835,L 3026 3011 33792,L 3028 3013 33792,L 3031 2947 3072,L 3033 2949 3799,L 3035 3034 110141,L 3037 3035 73277,L 3038 3037 62013,L 3040 3030 33792,L 3042 2958 11264,L 3045 3035 11264,L 3047 3046 22528,L 3049 3043 22528,L 3051 3050 11264,L 3053 3052 11264,L 3055 3052 33792,L 3057 2973 11264,L 3061 3005 11264,L 3063 3007 10982,L 3064 3008 11264,L 3067 3011 11264,L 3069 3013 11264,L 3071 3015 11264,L 3073 3017 11264,L 3075 3019 11264,L 3077 3021 11264,L 3079 3078 11264,L 3082 3026 22528,L 3084 3028 22528,L 3085 3070 33698,L 3087 3072 12288,L 3089 3074 5627,L 3091 3035 14336,L 3092 3090 22528,L 3094 3038 22528,L 3096 3040 22528,L 3098 3097 11264,L 3101 3100 101376,L 3103 3047 11264,L 3105 3049 11264,L 3107 3101 78848,L 3109 3107 56320,L 3111 3055 11264,L 3113 3112 11264,L 3115 1750 10198,L 3117 3082 11264,L 3119 3084 11264,L 3121 3086 33792,L 3123 3122 11264,L 3125 3090 22528,L 3127 3125 11264,L 3129 3128 132096,L 3131 3121 22528,L 3133 3132 22528,L 3135 3100 253952,L 3137 3135 168960,L 3139 3129 120832,L 3141 3135 90112,L 3143 3137 112640,L 3145 3139 109568,L 3147 3112 11264,L 3149 3148 53248,L 3151 3131 11264,L 3153 3133 11264,L 3155 3135 33792,L 3157 3155 11264,L 3159 3158 11264,L 3161 3141 78848,L 3163 3161 33792,L 3165 3145 22528,L 3167 3166 45056,L 3169 3149 41984,L 3171 3161 11264,L 3173 3163 22528,L 3175 3165 11264,L 3177 3167 33792,L 3179 3169 30720,L 3181 3180 11264,L 3183 3179 19456,L 3184 3183 8192,L 3187 3186 87692,L 3190 3189 30359,L 3194 3193 22528,L 3197 3187 45056,L 3199 3189 30057,L 3200 3190 43075,L 3202 3192 22528,L 3204 3194 11264,L 3207 3206 22528,L 3211 3210 23891,L 3215 3207 11264,L 3217 3209 14783,L 3219 3211 6305,L 3221 3213 4902,L 3224 3223 37888,L 3230 3224 7200,L 3233 3227 11264,L 3237 3236 33792,L 3241 3237 11264,L 3244 3240 11264,L 3249 3247 11264,L 3252 3197 33792,L 3254 3199 22528,L 3256 3201 35770,L 3258 3203 22528,L 3261 3206 100683,L 3263 3208 22528,L 3265 3256 11264,L 3267 3212 31726,L 3269 3214 18419,L 3270 3262 26031,L 3271 3270 14767,L 3273 3218 7168,L 3277 3222 11264,L 3279 3224 19424,L 3282 3227 6144,L 3285 3230 10392]
private def c1_8 : List ZigzagEntry := [L 3290 3284 2048,L 3292 3237 11264,L 3295 3240 11264,L 3302 3247 18691,L 3307 3306 31290,L 3313 3312 2048,L 3316 3308 3789,L 3317 3316 6799,L 3319 3311 4096,L 3322 3314 11264,L 3325 3280 148,L 3331 3286 11264,L 3337 3336 8517,L 3350 3305 952,L 3353 3352 8249,L 3359 3323 541,L 3361 3325 5268,L 3372 3336 11264,L 3376 3340 2978,L 3383 3347 11264,L 3390 3389 6144,L 3395 3389 11264,L 3399 3393 18759,L 3408 3404 5774,L 3420 3399 7495,L 3423 3402 3072,L 3430 3409 10240,L 3437 3436 16867,L 3442 3438 3072,L 3446 3445 725,L 3471 3251 22528,L 3473 3253 33792,L 3475 3255 22528,L 3477 3476 1540,L 3480 3260 11264,L 3482 3262 20559,L 3484 3264 19826,L 3487 3267 9198,L 3490 3482 9295,L 3496 3488 342,L 3499 3279 8160,L 3511 3291 12987,L 3522 3302 7427,L 3526 3306 42286,L 3528 3308 20422,L 3530 3310 477,L 3531 3486 743,L 3534 3314 10631,L 3543 3323 11264,L 3550 3544 11264,L 3556 3551 22528,L 3561 3557 56320,L 3565 3562 45056,L 3568 3566 11264,L 3571 3535 11264,L 3573 3537 11264,L 3575 3539 8192,L 3577 3541 11264,L 3586 3580 11264,L 3592 3587 11264,L 3597 3593 22528,L 3601 3598 22528,L 3604 3602 11264,L 3606 3605 11264,L 3608 3388 2149,L 3609 3581 11264,L 3611 3583 11264,L 3613 3585 11264,L 3619 3618 45056,L 3624 3623 22528,L 3628 3627 36137,L 3631 3630 65239,L 3633 3631 22528,L 3636 3615 11264,L 3638 3617 11264,L 3640 3619 11264,L 3645 3644 45056,L 3649 3648 33792,L 3652 3651 33792,L 3654 3652 22528,L 3656 3641 11264,L 3658 3643 11264,L 3660 3645 11264,L 3663 3648 8192,L 3665 3662 33792,L 3668 3666 56320,L 3670 3669 11264,L 3672 3662 11264,L 3674 3664 11264,L 3677 3667 10665,L 3678 3668 11264,L 3680 3679 45056,L 3682 3676 67584,L 3684 3682 33792,L 3686 3680 33792,L 3688 3687 11264,L 3690 3689 11264,L 3694 3693 20240,L 3698 3697 11264,L 3701 3693 11264,L 3703 3538 7795,L 3704 3539 11264,L 3706 3541 23001,L 3709 3544 864,L 3710 3545 5120,L 3712 3547 11264,L 3716 3551 11264,L 3718 3553 11264,L 3720 3555 11264,L 3723 3558 11264,L 3725 3560 11264,L 3727 3562 22528,L 3729 3564 22528,L 3731 3566 54915,L 3733 3731 33792,L 3736 3700 20112,L 3742 3706 8708,L 3744 3708 4096,L 3751 3745 19339,L 3757 3752 11264,L 3762 3758 22528,L 3765 3764 63661,L 3768 3767 36939,L 3770 3768 25675,L 3773 3745 10801,L 3774 3746 11264,L 3776 3748 11264,L 3778 3750 2512]
private def c1_9 : List ZigzagEntry := [L 3785 3780 11264,L 3801 3780 31830,L 3803 3782 17408,L 3805 3784 30822,L 3811 3790 8977,L 3821 3806 9302,L 3826 3811 22528,L 3856 3736 8848,L 3866 3746 22528,L 3868 3748 33792,L 3870 3750 11264,L 3872 3752 22528,L 3874 3754 11264,L 3876 3756 11264,L 3878 3758 11264,L 3880 3760 11264,L 3882 3762 11264,L 3884 3764 11264,L 3886 3883 11264,L 3888 3885 41909,L 3890 3770 3147,L 3891 3890 22528,L 3893 3892 226,L 3895 3867 43544,L 3897 3777 57249,L 3904 3903 26392,L 3910 3906 22528,L 3922 3901 33792,L 3923 3902 27648,L 3925 3805 19558,L 3931 3927 33792,L 3942 3927 58543,L 3956 3946 11264,L 3979 3895 22528,L 3981 3897 34721,L 3984 3900 11264,L 3986 3902 11264,L 3988 3904 15128,L 3990 3906 11264,L 4005 3921 22528,L 4007 3923 22528,L 4009 3925 7400,L 4010 3989 22528,L 4026 3942 47279,L 4030 4026 22528,L 4061 4005 11264,L 4063 4007 11264,L 4065 4064 11264,L 4067 4011 11264,L 4081 4025 11264,L 4086 4071 45056,L 4117 4082 22528,L 4131 4096 22528,L 4186 3471 11264,L 4188 3473 22528,L 4190 3475 11264,L 4196 3481 26310,L 4198 4197 11264,L 4200 3485 5248,L 4206 4205 676,L 4241 3526 20649,L 4243 4242 11264,L 4250 4242 9270,L 4253 3538 11891,L 4255 3540 22528,L 4259 3544 11264,L 4261 3546 31242,L 4263 3548 11264,L 4266 3551 11264,L 4268 3553 33792,L 4270 3555 23386,L 4272 3557 33792,L 4274 3559 33792,L 4276 3561 33792,L 4278 3563 45759,L 4280 3565 33792,L 4282 3567 22528,L 4284 4282 11264,L 4289 4253 627,L 4291 4255 11264,L 4295 3580 18252,L 4297 3582 22528,L 4299 3584 22528,L 4301 4295 6988,L 4303 3588 11264,L 4305 3590 11264,L 4307 4302 11264,L 4309 3594 11264,L 4311 3596 11264,L 4313 3598 11264,L 4315 3600 29239,L 4317 3602 22528,L 4318 4315 17975,L 4320 4318 22528,L 4322 3607 11264,L 4325 4297 11264,L 4327 4299 11264,L 4330 3615 11490,L 4331 3616 22528,L 4332 4304 1428,L 4334 3619 22528,L 4336 3621 11264,L 4338 3623 11264,L 4340 3625 11264,L 4342 3627 11264,L 4344 3629 11264,L 4346 3631 31447,L 4347 4345 11264,L 4349 4348 22528,L 4352 4331 11264,L 4354 4333 9474,L 4355 4334 11264,L 4357 3642 56320,L 4359 3644 22528,L 4361 4357 33792,L 4363 3648 11264,L 4365 4362 11264,L 4367 4364 11264,L 4369 4368 11264,L 4371 4356 5921,L 4373 4358 11264,L 4375 4360 11264,L 4377 3662 56320,L 4379 4378 11264,L 4381 3666 128000,L 4382 4381 135168,L 4384 4382 56320,L 4386 4376 11264]
private def c1_10 : List ZigzagEntry := [L 4388 4378 22528,L 4390 4380 22528,L 4392 4382 67584,L 4394 4384 11264,L 4396 4390 11264,L 4398 4392 56320,L 4400 4398 45056,L 4402 4399 11264,L 4404 4403 22528,L 4406 3691 19830,L 4408 4407 19939,L 4412 3697 12003,L 4416 4408 8675,L 4417 4409 7641,L 4420 4412 739,L 4423 3708 10080,L 4426 4261 19978,L 4428 3713 22528,L 4429 4264 5749,L 4433 4268 22528,L 4435 4270 12122,L 4437 4272 22528,L 4439 4274 22528,L 4441 4276 22528,L 4443 4278 23231,L 4445 4280 22528,L 4447 3732 11264,L 4451 4415 4096,L 4465 3750 10061,L 4466 4460 18835,L 4471 4470 56320,L 4476 4475 58767,L 4480 4479 57731,L 4483 4480 1411,L 4484 4482 45056,L 4486 4485 11264,L 4488 4460 11264,L 4490 4462 67584,L 4492 4464 78848,L 4499 4498 33792,L 4505 4501 14646,L 4517 4496 11264,L 4519 4498 7691,L 4520 4499 22528,L 4526 4505 3382,L 4536 4521 11264,L 4541 4526 22528,L 4580 4460 11885,L 4582 4462 12776,L 4584 4464 11264,L 4586 4466 7571,L 4588 4468 36934,L 4590 4470 11264,L 4592 4472 11264,L 4593 4588 3142,L 4595 4475 33792,L 4597 4477 33792,L 4599 4479 56320,L 4601 4481 33792,L 4603 4483 56320,L 4604 4602 12363,L 4606 3891 11264,L 4608 4580 621,L 4610 3895 9752,L 4611 4583 22528,L 4613 4612 11264,L 4620 4615 67584,L 4636 4615 11264,L 4638 4617 45056,L 4640 3925 894,L 4641 4620 22528,L 4656 4641 11264,L 4661 4646 45056,L 4691 3976 11264,L 4694 3979 11264,L 4696 3981 23457,L 4699 4615 33792,L 4701 4617 11264,L 4703 4702 11264,L 4705 4621 11264,L 4720 4699 22528,L 4722 4638 33792,L 4724 4723 11264,L 4730 4726 85832,L 4741 4726 33792,L 4755 4745 11264,L 4777 4721 22528,L 4779 4723 22528,L 4781 4725 11264,L 4786 4730 74568,L 4797 4782 22528,L 4811 4801 33792,L 4836 4801 18248,L 4866 4846 11264,L 4904 4903 22528,L 4908 4907 11264,L 4911 4903 20264,L 4913 4905 11264,L 4917 4909 32976,L 4921 4426 11264,L 4926 4920 11264,L 4928 4433 11264,L 4930 4435 858,L 4932 4437 11264,L 4934 4439 11264,L 4937 4442 11264,L 4939 4935 7120,L 4940 4445 11264,L 4942 4941 284,L 4946 4910 23279,L 4951 4915 3357,L 4954 4918 13312,L 4956 4461 33792,L 4958 4463 116407,L 4959 4958 6454,L 4962 4467 66232,L 4964 4469 11264,L 4966 4471 11264,L 4967 4962 32440,L 4969 4474 11264,L 4971 4476 13711,L 4973 4478 11264,L 4975 4971 2447,L 4976 4481 11264,L 4978 4483 45056,L 4980 4978 33792,L 4983 4982 11264,L 4986 4958 64897]
private def c1_11 : List ZigzagEntry := [L 4990 4495 45056,L 4992 4497 45579,L 4994 4993 11264,L 4996 4501 67584,L 5011 4990 11264,L 5013 4992 34315,L 5015 4520 11264,L 5017 4996 11264,L 5032 4537 11264,L 5046 5036 11264,L 5067 5066 751,L 5073 4953 10448,L 5076 4956 22528,L 5078 4958 33792,L 5080 4585 11264,L 5083 4588 22528,L 5085 4965 11264,L 5087 4967 21798,L 5089 4594 45056,L 5091 4596 22528,L 5093 5089 22528,L 5095 4600 33792,L 5097 5094 22528,L 5099 4604 22528,L 5101 4981 11264,L 5104 4609 5120,L 5105 4985 45056,L 5107 4987 33792,L 5114 5113 135168,L 5120 5116 45056,L 5132 4637 4096,L 5132 5111 82944,L 5133 5112 55797,L 5134 5113 66188,L 5136 5115 11264,L 5141 5137 67805,L 5152 5137 11264,L 5166 5156 11264,L 5189 5105 33792,L 5191 4696 12193,L 5194 5110 51669,L 5196 5112 56320,L 5198 5114 33792,L 5204 5120 33792,L 5216 5195 11264,L 5218 4723 22528,L 5220 5199 11264,L 5225 5221 105435,L 5240 5236 22528,L 5271 5215 11264,L 5273 4778 11264,L 5275 5219 11264,L 5281 5225 150712,L 5292 5277 22528,L 5306 5296 45056,L 5331 4836 6984,L 5341 5306 33792,L 5406 5076 11264,L 5408 5078 22528,L 5410 5409 421,L 5413 5083 11264,L 5415 5414 11264,L 5417 5087 10534,L 5419 5089 11264,L 5421 5091 11264,L 5423 5093 11264,L 5425 5095 22528,L 5427 5097 11264,L 5429 5099 11264,L 5431 5430 11264,L 5435 5407 11264,L 5437 5107 22528,L 5441 5111 33792,L 5443 5113 45056,L 5445 5115 11264,L 5450 5446 11264,L 5462 5132 88064,L 5464 5134 78848,L 5467 5137 146432,L 5482 5467 123904,L 5496 5486 22528,L 5517 5516 927,L 5519 5189 22528,L 5521 5437 11264,L 5525 5441 22528,L 5527 5443 22528,L 5529 5199 11264,L 5534 5204 22528,L 5546 5462 76800,L 5548 5464 67584,L 5555 5551 168960,L 5566 5482 78848,L 5580 5496 11264,L 5603 5547 33792,L 5605 5549 33792,L 5607 5551 53977,L 5622 5566 67584,L 5636 5626 22528,L 5661 5331 67584,L 5691 5361 11264,L 5729 5519 11264,L 5731 5730 8577,L 5734 5524 4769,L 5735 5525 11264,L 5737 5527 11264,L 5740 5530 11264,L 5756 5546 11264,L 5758 5548 22528,L 5760 5739 8525,L 5765 5761 11264,L 5780 5570 112640,L 5812 5602 43008,L 5814 5604 22528,L 5817 5607 47104,L 5821 5817 22528,L 5836 5780 11264,L 5867 5657 33792,L 5881 5846 56320,L 5938 5812 11264,L 5940 5814 11264,L 5943 5817 33792,L 5958 5943 22528,L 5972 5846 11264,L 5997 5871 45056,L 6027 5901 33792,L 6067 5997 11264,L 6097 6027 22528]
private def s1 : List ZigzagEntry := (((c1_0 ++ (c1_1 ++ c1_2)) ++ (c1_3 ++ (c1_4 ++ c1_5))) ++ ((c1_6 ++ (c1_7 ++ c1_8)) ++ (c1_9 ++ (c1_10 ++ c1_11))))
private def c2_0 : List ZigzagEntry := [M 75 76 232153,M 77 143 168418,M 241 242 14336,M 277 305 164016,M 318 322 14336,M 307 328 35840,M 341 342 7168,M 345 348 41790,M 352 353 71680,M 351 357 28672,M 361 362 73173,M 143 429 61922,M 482 527 35840,M 528 564 7168,M 307 593 7168,M 326 612 14336,M 340 626 7168,M 344 630 47912,M 631 634 157734,M 637 638 14336,M 356 642 35840,M 360 646 43008,M 702 703 100168,M 704 749 21320,M 592 812 35840,M 824 828 7168,M 833 834 21504,M 847 848 7168,M 634 854 119458,M 857 858 7168,M 642 862 28672,M 866 867 54955,M 899 904 50176,M 748 913 21504,M 940 944 28672,M 948 949 40422,M 963 968 35840,M 972 975 7168,M 963 984 71680,M 974 995 7168,M 834 999 14336,M 846 1011 7168,M 850 1015 43188,M 1016 1019 14336,M 1022 1023 7168,M 862 1027 21504,M 866 1031 14336,M 929 1049 43008,M 946 1066 43008,M 1049 1077 21504,M 1065 1093 28672,M 1096 1097 14336,M 1093 1114 14336,M 999 1119 7168,M 1129 1130 7168,M 1014 1134 14336,M 1019 1139 7168,M 1143 1144 14336,M 1142 1148 28672,M 1152 1153 28672,M 1088 1172 21504,M 1096 1180 14336,M 1172 1193 14336,M 1179 1200 14336,M 1193 1208 7168,M 1200 1215 7168,M 1135 1219 38912,M 1220 1223 14336,M 1226 1227 7168,M 1147 1231 7168,M 1151 1235 21504,M 1239 1240 121856,M 1241 1246 7168,M 1250 1251 14336,M 1253 1256 14336,M 1260 1261 21504,M 1250 1265 35840,M 1266 1269 7168,M 1258 1273 14336,M 1277 1278 43008,M 1282 1283 21504,M 1281 1287 7168,M 1291 1292 47160,M 1261 1296 14336,M 1296 1300 7168,M 1301 1304 7168,M 1273 1308 7168,M 1277 1312 21504,M 1313 1316 14336,M 1314 1320 7168,M 1323 1324 7168,M 1293 1328 8395,M 1331 1334 21504,M 1338 1339 21504,M 1337 1343 44650,M 1347 1348 28672,M 1342 1352 7168,M 1346 1356 26868,M 1360 1361 43008,M 427 1428 14336,M 483 1484 7168,M 1485 1530 7168,M 565 1566 13312,M 1599 1604 7168,M 627 1628 27070,M 632 1633 14336,M 1634 1637 5621,M 643 1644 14336,M 1649 1650 7168,M 747 1748 7168,M 783 1784 53831,M 1812 1813 7922,M 832 1833 14336,M 1628 1848 7168,M 1634 1854 7168,M 857 1858 14336,M 866 1867 47445,M 1899 1900 788,M 912 1913 7168,M 1899 1935 72391,M 1780 1945 908,M 1929 1957 7168,M 1943 1971 11364,M 1984 1989 711,M 1998 2013 7168,M 1855 2020 14336,M 1031 2032 7168,M 1923 2043 1395]
private def c2_1 : List ZigzagEntry := [M 1942 2062 28672,M 1068 2069 18608,M 2062 2090 21504,M 2110 2114 405,M 2136 2137 31527,M 2133 2143 310,M 2034 2154 6144,M 2090 2174 7168,M 2122 2206 7168,M 2221 2222 7168,M 1239 2240 73416,M 1243 2244 18432,M 2244 2249 11264,M 2252 2255 7567,M 2248 2263 17408,M 2266 2267 14336,M 2276 2277 7168,M 1291 2292 28288,M 1297 2298 13570,M 1307 2308 1978,M 1328 2329 1227,M 2332 2335 83722,M 2339 2340 4603,M 1346 2347 7168,M 1353 2354 7168,M 1361 2362 14336,M 2384 2392 25263,M 2404 2409 68955,M 2419 2420 21504,M 2392 2437 14336,M 2409 2454 35840,M 2418 2463 21504,M 2437 2473 7168,M 2456 2492 14336,M 2499 2500 22567,M 2490 2518 7168,M 2500 2528 7168,M 2531 2536 35840,M 2521 2542 7168,M 2552 2553 7168,M 2567 2570 7168,M 2571 2577 6844,M 2584 2585 7168,M 2449 2614 7168,M 2458 2623 4443,M 2472 2637 14336,M 2621 2657 60335,M 2500 2665 7168,M 2664 2692 14730,M 2697 2702 21504,M 2548 2713 9607,M 2566 2731 14336,M 2571 2736 7168,M 2582 2747 44557,M 2644 2764 7168,M 2777 2778 2991,M 2692 2812 2833,M 2816 2817 7168,M 2716 2836 7168,M 2851 2852 17366,M 2867 2868 14336,M 2900 2901 7168,M 2917 2932 1097,M 2936 2939 3030,M 2955 2956 21504,M 2958 2963 21504,M 2968 2971 5417,M 2964 2979 12798,M 2973 2988 20399,M 2293 3008 2926,M 2978 3013 7168,M 2991 3026 14336,M 3046 3047 21504,M 2341 3056 7168,M 3055 3061 5794,M 3062 3072 8229,M 3088 3096 71680,M 2621 3116 7168,M 3096 3132 14336,M 2657 3152 21504,M 3176 3177 654,M 3192 3193 1894,M 3188 3209 263,M 2732 3227 14336,M 2738 3233 14812,M 3132 3252 7168,M 3152 3272 7168,M 3295 3296 7168,M 3294 3315 752,M 2851 3346 25744,M 3233 3353 6481,M 3295 3379 8085,M 3311 3395 7168,M 3347 3431 4240,M 3362 3446 7168,M 2957 3452 28672,M 3456 3457 21504,M 2966 3461 17160,M 3456 3471 7168,M 3461 3476 7168,M 2993 3488 3615,M 3503 3504 4736,M 3529 3530 2539,M 3046 3541 75966,M 3542 3545 16189,M 3055 3550 2353,M 3549 3555 7168,M 3554 3564 7168,M 3559 3569 5802,M 3576 3577 120407,M 3577 3584 113239,M 3581 3588 35840,M 3591 3592 117335,M 3592 3597 7168,M 3600 3601 1582,M 3609 3610 3517,M 3587 3615 14336,M 3591 3619 21504,M 3595 3623 21504,M 3600 3628 21504,M 3631 3634 7168,M 3640 3641 21504,M 3643 3648 7168,M 3330 3660 594,M 3649 3664 7168,M 3339 3669 851,M 3678 3681 16416,M 3612 3696 28672]
private def c2_2 : List ZigzagEntry := [M 3616 3700 21504,M 3621 3705 22254,M 3709 3710 23400,M 3631 3715 14336,M 3640 3724 51396,M 3644 3728 14336,M 3649 3733 9216,M 3716 3737 634,M 3731 3746 7168,M 3677 3761 30978,M 3768 3774 1181,M 3782 3783 14336,M 3784 3789 16384,M 3787 3802 7168,M 3793 3808 4540,M 3823 3829 7168,M 3806 3841 5710,M 3819 3854 6905,M 3825 3860 4034,M 3832 3867 7168,M 3873 3876 23503,M 3554 3884 17550,M 3882 3892 1643,M 3888 3898 7168,M 3906 3907 7168,M 3701 3911 7168,M 3910 3916 7168,M 3920 3921 1896,M 3716 3926 7168,M 3726 3936 7918,M 3935 3940 7168,M 3924 3945 5712,M 3752 3962 899,M 3762 3972 14667,M 3978 3984 7168,M 3777 3987 94,M 3992 3993 7168,M 3994 3999 14336,M 3798 4008 7168,M 3997 4012 5687,M 3813 4023 3669,M 3819 4029 6666,M 4034 4035 5155,M 4044 4045 7168,M 3851 4061 7168,M 4036 4071 426,M 4043 4078 14336,M 3873 4083 7168,M 3878 4088 19488,M 3886 4096 7168,M 3894 4104 9607,M 3902 4112 7168,M 4117 4122 28672,M 4127 4128 63749,M 4123 4138 21504,M 4127 4142 21504,M 4131 4146 7168,M 4152 4153 64749,M 4159 4165 24432,M 4044 4170 5127,M 4139 4174 46765,M 4143 4178 24559,M 4180 4183 2910,M 4187 4188 4729,M 4157 4192 7168,M 4161 4196 10737,M 4166 4201 13247,M 4190 4210 745,M 4215 4216 7168,M 4218 4228 7168,M 4221 4231 7168,M 4172 4242 7168,M 4177 4247 7168,M 4187 4257 7168,M 4258 4261 616,M 4196 4266 3569,M 4201 4271 6079,M 4207 4277 21504,M 4278 4281 7168,M 4263 4283 1642,M 4218 4288 3952,M 4223 4293 7168,M 4237 4307 7168,M 4314 4317 35840,M 4316 4322 21504,M 4328 4329 7168,M 4328 4338 14943,M 4333 4348 7168,M 4362 4363 2365,M 4388 4397 81471,M 4405 4412 21055,M 4418 4423 6719,M 1429 4432 27895,M 4442 4451 28672,M 4459 4466 7168,M 4426 4481 21504,M 4432 4487 20727,M 4459 4504 43008,M 4477 4522 14336,M 4483 4528 7168,M 4511 4547 14336,M 4525 4561 14336,M 4553 4581 16420,M 4567 4595 22832,M 4581 4602 7168,M 4595 4616 14336,M 1631 4634 26408,M 1636 4639 7168,M 4650 4651 7168,M 4452 4672 14336,M 4686 4692 21504,M 4481 4701 7168,M 4496 4716 14336,M 4686 4731 23775,M 4696 4741 21504,M 4745 4748 676,M 4731 4767 16607,M 4741 4777 14336,M 4751 4787 28672,M 4776 4804 14336,M 4819 4820 14336,M 4616 4836 7168,M 1851 4854 36162,M 1867 4870 33109,M 4895 4896 1520,M 4739 4904 7168,M 4895 4931 7168,M 4905 4941 9325]
private def c2_3 : List ZigzagEntry := [M 4956 4957 25718,M 4936 4964 532,M 4815 4980 7168,M 1998 5001 1920,M 5020 5023 322,M 5049 5050 14336,M 5050 5056 7168,M 2070 5073 491,M 5060 5088 7168,M 2136 5139 7168,M 5161 5162 4096,M 5198 5199 1519,M 5155 5239 7168,M 5245 5246 14336,M 2251 5254 7168,M 5258 5273 467,M 5309 5319 1134,M 5335 5338 7818,M 5347 5350 7168,M 2361 5364 7168,M 5377 5386 110780,M 5407 5408 1169,M 5421 5422 5140,M 5446 5452 7168,M 5459 5460 2510,M 5446 5482 9260,M 5456 5492 7168,M 5490 5518 7168,M 5534 5535 7168,M 2548 5551 6439,M 2568 5571 7168,M 4871 5586 2358,M 4898 5613 21504,M 5619 5620 22849,M 5610 5646 4075,M 5650 5651 14336,M 5502 5667 17861,M 5672 5673 7168,M 4971 5686 106,M 4984 5699 3282,M 5569 5734 7168,M 5585 5750 14336,M 5049 5764 21504,M 2784 5787 7168,M 5078 5793 7168,M 5797 5818 7168,M 5868 5869 15715,M 5159 5874 7168,M 5807 5891 1064,M 5946 5947 7168,M 5952 5955 2986,M 5244 5959 21504,M 5960 5965 7341,M 5944 6000 12883,M 5990 6025 5569,M 6043 6044 20827,M 6047 6048 7168,M 6035 6055 7709,M 6056 6062 8060,M 6067 6068 7168,M 6064 6074 7168,M 6077 6078 1143,M 5596 6091 7168,M 6110 6111 184,M 5631 6126 7168,M 5655 6150 7168,M 6166 6167 13829,M 6153 6181 1335,M 6227 6228 11776,M 6257 6258 14336,M 5790 6285 44488,M 6300 6321 827,M 6357 6358 4480,M 6363 6366 7168,M 6285 6369 7168,M 6431 6432 7516,M 6447 6448 21504,M 6451 6452 7168,M 6454 6459 7168,M 6432 6488 348,M 6496 6502 7473,M 6507 6508 7168,M 6488 6523 1372,M 6500 6535 5589,M 6538 6539 28432,M 6542 6543 7168,M 6530 6550 7168,M 6551 6557 14021,M 6542 6562 6928,M 6071 6566 1309,M 6559 6569 23318,M 6572 6573 1814,M 6083 6578 1166,M 6581 6582 78476,M 6580 6587 50176,M 6584 6591 14336,M 6590 6596 7168,M 6600 6601 7168,M 6587 6615 43008,M 6618 6619 4041,M 6618 6624 5092,M 6605 6633 5552,M 6332 6662 846,M 6355 6685 5099,M 6688 6694 7168,M 6615 6699 28672,M 6622 6706 14336,M 6745 6760 7168,M 6684 6768 6107,M 6770 6776 10193,M 6781 6782 7168,M 6734 6790 980,M 6764 6820 268,M 6824 6826 5276,M 6833 6834 21504,M 6837 6838 7168,M 6816 6851 8035,M 6858 6864 238,M 6861 6867 5395,M 6869 6872 14336,M 6857 6877 6793,M 6862 6882 7168,M 6881 6887 1769,M 6888 6891 7168,M 6887 6897 7168,M 6898 6901 14336,M 6901 6905 7168,M 6909 6910 7168]
private def c2_4 : List ZigzagEntry := [M 6706 6916 7168,M 6741 6951 13031,M 6749 6959 1115,M 6761 6971 7168,M 6771 6981 7168,M 6777 6987 7168,M 6781 6991 14336,M 6794 7004 1439,M 7027 7028 35840,M 7037 7038 14336,M 6835 7045 53887,M 7047 7048 7168,M 7024 7059 18093,M 6852 7062 2373,M 7032 7067 8014,M 7070 7076 35840,M 7079 7082 35840,M 7067 7087 846,M 7070 7090 7168,M 7076 7096 28672,M 7098 7101 66901,M 7095 7105 5859,M 7108 7109 7168,M 7103 7113 14336,M 7113 7117 7168,M 7121 7122 21504,M 7122 7127 14336,M 7125 7140 21504,M 7141 7145 3577,M 7025 7151 21504,M 4152 7155 7168,M 7037 7163 7168,M 7044 7170 21504,M 7173 7174 7168,M 7057 7183 7023,M 7151 7186 14336,M 7156 7191 8980,M 7195 7197 7478,M 7196 7202 43008,M 7205 7208 14336,M 7193 7213 8488,M 7196 7216 7168,M 7201 7221 14336,M 7224 7225 28672,M 7228 7229 14336,M 7224 7234 14336,M 7237 7238 14336,M 7238 7242 7168,M 7185 7255 7168,M 7189 7259 7168,M 7198 7268 7168,M 7203 7273 6862,M 7274 7277 7168,M 7213 7283 1320,M 7217 7287 22599,M 7272 7292 28672,M 7294 7297 50603,M 7233 7303 8712,M 7303 7306 1544,M 7241 7311 16725,M 7315 7316 17881,M 7317 7320 7168,M 7289 7324 9485,M 7322 7328 13255,M 4328 7331 12935,M 7328 7338 7168,M 7332 7342 36267,M 4342 7345 10240,M 7342 7357 7168,M 7347 7362 6741,M 7361 7366 7168,M 7373 7374 246629,M 7372 7381 35840,M 7376 7385 150528,M 7380 7389 64512,M 7387 7395 28672,M 7399 7400 184893,M 7396 7403 46894,M 7404 7410 7168,M 7409 7414 21504,M 7418 7421 21504,M 7382 7427 128155,M 7430 7431 57344,M 7427 7435 7168,M 7394 7439 7168,M 7436 7443 66446,M 7446 7447 25304,M 7406 7451 97045,M 7454 7455 984,M 7413 7458 21504,M 7417 7462 28672,M 7423 7468 35840,M 7473 7474 21504,M 7472 7479 48242,M 7482 7483 7168,M 7488 7489 14336,M 7490 7495 7168,M 7469 7505 14336,M 7481 7509 50176,M 7486 7514 27569,M 7490 7518 12721,M 7518 7523 5553,M 7526 7527 1394,M 7535 7536 21504,M 7538 7543 7168,M 7548 7551 7168,M 7546 7561 7168,M 7571 7572 71538,M 7578 7584 4387,M 7426 7591 21504,M 7430 7595 71680,M 7434 7599 14336,M 7438 7603 7168,M 7443 7608 43008,M 7605 7612 7168,M 7611 7617 7168,M 7457 7622 7168,M 7463 7628 13312,M 7469 7634 8098,M 7473 7638 7168,M 7477 7642 18013,M 7611 7647 24576,M 7646 7652 7168,M 7492 7657 17408,M 7626 7662 19456,M 7663 7666 5384,M 7509 7674 21504,M 7514 7679 20401]
private def c2_5 : List ZigzagEntry := [M 7657 7685 7168,M 7535 7700 71680,M 7539 7704 23552,M 7546 7711 16384,M 7697 7718 39741,M 7565 7730 1408,M 7573 7738 42266,M 7744 7750 6367,M 7756 7757 35840,M 7764 7765 21504,M 7762 7769 21504,M 7773 7778 7168,M 7668 7788 880,M 7769 7797 14336,M 7801 7802 3327,M 7801 7806 7168,M 7811 7814 1088,M 7821 7826 7168,M 7718 7838 37181,M 7839 7854 3146,M 7738 7858 28863,M 7864 7865 17439,M 7792 7876 7168,M 7797 7881 7168,M 7809 7893 296,M 7822 7906 7168,M 7840 7924 8343,M 7940 7941 7168,M 7945 7951 14021,M 7962 7963 14336,M 7963 7968 7168,M 7966 7981 22666,M 7973 7988 1625,M 7994 7995 7168,M 8001 8007 315,M 8013 8014 9216,M 7986 8021 7168,M 8029 8030 4537,M 8036 8038 4749,M 8037 8043 7936,M 8013 8048 7168,M 8036 8056 6733,M 8057 8059 6784,M 8057 8063 15755,M 8061 8071 3756,M 8065 8075 4981,M 7591 8086 14336,M 7595 8090 64512,M 7599 8094 7168,M 8090 8098 50176,M 7608 8103 35840,M 8106 8107 7168,M 8111 8112 7168,M 8116 8117 7168,M 7633 8128 21504,M 8133 8134 7168,M 8103 8139 7168,M 7648 8143 7168,M 8142 8148 7168,M 7669 8164 37333,M 8169 8170 7168,M 8164 8192 30165,M 7704 8199 7245,M 7736 8231 14336,M 7743 8238 21504,M 8251 8252 66064,M 8255 8256 11382,M 8260 8261 10240,M 7771 8266 19490,M 7775 8270 4056,M 7782 8277 14336,M 8287 8288 23056,M 8264 8292 3032,M 8277 8305 7168,M 7822 8317 1024,M 8334 8335 14336,M 8333 8348 17117,M 8235 8355 864,M 8358 8364 983,M 8366 8369 25253,M 8289 8373 7168,M 8308 8392 7168,M 8315 8399 8330,M 8418 8419 21504,M 8433 8434 14336,M 8428 8438 7168,M 8443 8444 14336,M 8446 8448 1822,M 8453 8454 7168,M 8457 8458 7168,M 8409 8465 12288,M 8412 8468 7168,M 8416 8472 2316,M 8466 8481 7168,M 8483 8493 14336,M 8496 8502 7168,M 8505 8508 26143,M 8480 8515 6004,M 8487 8522 7168,M 8492 8527 7168,M 8534 8535 25752,M 8539 8542 5885,M 8544 8545 14336,M 8054 8549 4294,M 8535 8555 7168,M 8542 8562 1374,M 8564 8565 37060,M 8560 8570 28672,M 8571 8574 21504,M 8574 8578 7168,M 8583 8584 34463,M 8584 8591 20127,M 8596 8597 21504,M 8607 8608 7168,M 8591 8619 12959,M 8597 8625 7168,M 8635 8636 3437,M 8313 8643 7168,M 8649 8654 7168,M 8656 8671 7168,M 8681 8682 1717,M 8359 8689 7168,M 8688 8694 7168,M 8369 8699 3749,M 8622 8706 7168,M 8645 8729 21504,M 8649 8733 4173,M 8739 8754 9812]
private def c2_6 : List ZigzagEntry := [M 8756 8766 29384,M 8773 8774 26898,M 8774 8780 12562,M 8780 8783 27376,M 8786 8791 6144,M 8741 8797 9418,M 8749 8805 14336,M 8821 8822 7168,M 8826 8832 7168,M 8835 8838 7168,M 8810 8845 5515,M 8815 8850 4557,M 8820 8855 7843,M 8861 8863 14336,M 8862 8868 21504,M 8870 8873 14336,M 8549 8879 11462,M 8865 8885 7168,M 8883 8889 14336,M 8894 8895 43008,M 8889 8899 7168,M 8900 8903 14336,M 8904 8908 7168,M 8702 8912 7168,M 8946 8947 232,M 8742 8952 13889,M 8748 8958 14336,M 8757 8967 7168,M 8762 8972 6850,M 8769 8979 1779,M 8772 8982 7168,M 8777 8987 7168,M 8781 8991 7168,M 8785 8995 21901,M 8796 9006 7168,M 8801 9011 12547,M 9001 9016 956,M 9026 9028 3396,M 9022 9032 14284,M 9036 9038 28494,M 9037 9043 14336,M 9045 9048 14336,M 8845 9055 3632,M 9024 9059 55229,M 9029 9064 21504,M 9058 9068 1446,M 9060 9070 3531,M 9072 9078 35840,M 9079 9082 1436,M 9084 9085 64512,M 9069 9089 2874,M 9073 9093 21504,M 9091 9097 14336,M 8892 9102 5910,M 9085 9105 57344,M 9100 9110 7168,M 9105 9115 21504,M 9115 9119 14336,M 9122 9127 39563,M 9138 9140 4090,M 9128 9143 2698,M 9132 9147 14336,M 9024 9150 7168,M 9029 9155 7168,M 9035 9161 2878,M 9039 9165 7168,M 9043 9169 7168,M 9048 9174 7168,M 9143 9178 6422,M 9153 9188 14336,M 9159 9194 2764,M 9072 9198 15234,M 9076 9202 1156,M 9206 9207 43008,M 9210 9211 7168,M 9198 9218 7168,M 9203 9223 14336,M 9207 9227 7168,M 9105 9231 28672,M 9225 9235 7168,M 9229 9239 64512,M 9118 9244 7168,M 9180 9250 11620,M 9186 9256 7168,M 9190 9260 7168,M 9194 9264 7433,M 9199 9269 6839,M 9203 9273 21504,M 9276 9277 7168,M 9280 9281 7168,M 9265 9285 7168,M 9268 9288 14336,M 9273 9293 14336,M 9228 9298 4141,M 9293 9303 7168,M 9306 9309 14336,M 9243 9313 28672,M 9317 9318 16307,M 9288 9323 7168,M 9322 9328 7168,M 9297 9332 28672,M 9304 9339 14336,M 9333 9343 7536,M 9313 9348 21504,M 9339 9354 7168,M 9356 9359 7168,M 9348 9363 14336,M 9363 9368 7168,M 9371 9372 7168,M 9375 9376 42139,M 8093 9380 7168,M 9377 9385 20635,M 8103 9390 7168,M 8110 9397 7168,M 8128 9415 14336,M 9420 9421 28462,M 9420 9427 7168,M 9443 9447 911,M 8174 9461 6065,M 9478 9499 2301,M 8231 9518 7168,M 9538 9539 46471,M 8256 9543 4214,M 8266 9553 7168,M 8288 9575 7168,M 8315 9602 7168,M 8329 9616 17222,M 8335 9622 7168]
private def c2_7 : List ZigzagEntry := [M 8347 9634 7168,M 8350 9637 7168,M 8356 9643 31412,M 8360 9647 15404,M 8367 9654 7168,M 8372 9659 1552,M 8412 9699 7494,M 9682 9703 743,M 8427 9714 16014,M 9717 9719 7168,M 9723 9724 851,M 8441 9728 14336,M 8446 9733 12019,M 8449 9736 12662,M 9736 9739 7168,M 9742 9743 21504,M 8466 9753 897,M 9705 9761 7168,M 8486 9773 7168,M 8492 9779 5120,M 8499 9786 7168,M 8505 9792 7168,M 9796 9797 7168,M 9774 9809 7168,M 9806 9816 7168,M 9784 9819 2123,M 9819 9825 21504,M 9794 9829 6559,M 8546 9833 7168,M 9838 9840 3064,M 9824 9844 2756,M 9826 9846 1561,M 9828 9848 14336,M 9850 9851 14336,M 9846 9856 7168,M 9850 9860 21504,M 9864 9865 7168,M 9868 9869 35840,M 9872 9873 266,M 9877 9878 12217,M 8596 9883 21504,M 8607 9894 12947,M 8615 9902 6144,M 9881 9909 7168,M 9930 9931 14336,M 8649 9936 4019,M 9960 9963 12833,M 8684 9971 7168,M 8692 9979 8443,M 9980 9982 15455,M 9982 9985 7168,M 9682 10012 7168,M 9996 10017 746,M 10024 10039 7168,M 10043 10053 14030,M 10060 10061 74173,M 10063 10065 647,M 10066 10069 14336,M 8785 10072 14336,M 10024 10080 6685,M 10028 10084 2754,M 10033 10089 7168,M 10099 10102 2032,M 10099 10109 6910,M 10056 10112 3251,M 10114 10120 7168,M 10122 10125 7168,M 10099 10134 17825,M 10104 10139 7168,M 10107 10142 7168,M 10110 10145 23322,M 10151 10152 32255,M 10157 10158 60929,M 10158 10161 7168,M 10146 10166 7168,M 10150 10170 21504,M 10154 10174 9171,M 8892 10179 2625,M 10181 10182 50176,M 10176 10186 7168,M 10180 10190 35840,M 10190 10194 14336,M 9988 10198 7168,M 10024 10234 7168,M 10028 10238 35134,M 8956 10243 1181,M 10043 10253 7168,M 10048 10258 7168,M 8976 10263 12201,M 10058 10268 7168,M 10063 10273 9669,M 10276 10277 7168,M 10071 10281 7168,M 10240 10296 14336,M 10246 10302 7168,M 10313 10315 7168,M 10323 10325 21504,M 10324 10330 7168,M 10332 10335 14336,M 10309 10344 15936,M 10313 10348 180,M 10351 10352 7168,M 10347 10357 1600,M 10358 10364 7168,M 10366 10369 7168,M 9087 10374 3389,M 10374 10377 4745,M 10361 10381 148416,M 10380 10386 28672,M 10371 10391 7168,M 10386 10396 7168,M 10400 10401 35840,M 10404 10405 7168,M 10408 10409 30824,M 9126 10413 3458,M 9132 10419 7495,M 10299 10425 7168,M 10414 10429 16488,M 10310 10436 38868,M 10439 10441 7168,M 9159 10446 7168,M 10323 10449 35324,M 10327 10453 101228,M 10332 10458 14336,M 10336 10462 28672,M 10341 10467 8257,M 10346 10472 14336,M 10351 10477 43008]
private def c2_8 : List ZigzagEntry := [M 10447 10482 28672,M 10484 10490 34878,M 10486 10492 12378,M 10370 10496 7168,M 10499 10500 5120,M 10484 10504 28672,M 10487 10507 57881,M 10491 10511 7168,M 10513 10514 265216,M 10517 10518 28672,M 10514 10524 193536,M 9242 10529 7168,M 10532 10533 71680,M 10471 10541 1781,M 10477 10547 14336,M 10482 10552 14336,M 10554 10556 7168,M 10491 10561 47069,M 10563 10566 61920,M 9283 10570 6691,M 10503 10573 7168,M 10507 10577 54184,M 10564 10584 21504,M 10518 10588 21504,M 10523 10593 14336,M 10588 10598 7168,M 10602 10603 21504,M 10605 10608 6140,M 10577 10612 7168,M 10611 10617 7168,M 10586 10621 164864,M 10618 10628 50176,M 10632 10633 7168,M 10602 10637 14336,M 10629 10644 21504,M 10635 10650 143360,M 9367 10654 4096,M 9371 10658 57344,M 10664 10665 21504,M 10662 10669 35840,M 10666 10673 28672,M 10677 10682 7168,M 10688 10691 7168,M 10671 10699 4757,M 10675 10703 32597,M 10681 10709 14336,M 10688 10716 8192,M 10726 10727 196,M 10728 10733 7168,M 10738 10753 7168,M 10760 10761 30720,M 10763 10766 38105,M 10767 10773 7168,M 10697 10781 21504,M 10703 10787 25429,M 10714 10798 7168,M 10725 10809 14336,M 10024 10816 7168,M 10029 10821 12130,M 10035 10827 22762,M 10044 10836 13866,M 10050 10842 22530,M 10055 10847 3052,M 10058 10850 43008,M 10848 10854 7168,M 10067 10859 50176,M 10071 10863 7168,M 10866 10871 7168,M 10825 10881 33794,M 10870 10885 8560,M 10101 10893 53126,M 10105 10897 10414,M 10893 10903 38790,M 10113 10905 43886,M 10116 10908 28672,M 10121 10913 5313,M 10860 10916 6447,M 10885 10920 1392,M 10893 10928 7168,M 10898 10933 7168,M 10903 10938 21504,M 10905 10940 27502,M 10152 10944 25087,M 10941 10947 20072,M 10944 10950 17919,M 10953 10954 21504,M 10938 10958 14336,M 10943 10963 14336,M 10947 10967 17948,M 10969 10972 28672,M 10967 10977 10780,M 10971 10981 7948,M 10982 10986 14336,M 10780 10990 14336,M 10785 10995 7168,M 10805 11015 7168,M 10819 11029 1024,M 10244 11036 2676,M 10833 11043 7168,M 10257 11049 22254,M 11037 11052 747,M 10265 11057 14336,M 10270 11062 12564,M 11061 11067 625,M 10860 11070 14336,M 10864 11074 26256,M 11075 11080 4752,M 11086 11087 2387,M 10880 11090 4096,M 10890 11100 3091,M 10900 11110 5345,M 11102 11112 8744,M 10326 11118 10841,M 11116 11122 43008,M 10917 11127 7168,M 11101 11136 14336,M 11106 11141 7168,M 11109 11144 34738,M 10356 11148 7168,M 11151 11157 7168,M 11159 11162 14336,M 10956 11166 9733,M 11151 11171 32228,M 11156 11176 14336,M 10971 11181 7168,M 11176 11186 7168,M 11189 11190 7168,M 10402 11194 7168]
private def c2_9 : List ZigzagEntry := [M 10988 11198 14336,M 11201 11206 14336,M 11087 11213 5758,M 11218 11219 1612,M 11211 11226 7168,M 11103 11229 43008,M 11107 11233 2361,M 10445 11237 11967,M 11241 11243 3072,M 11122 11248 35840,M 11245 11251 79724,M 11132 11258 1533,M 11229 11264 35840,M 11144 11270 50176,M 10483 11275 748,M 11247 11282 2500,M 11285 11286 71680,M 11289 11290 35840,M 11273 11293 7292,M 11277 11297 7168,M 11177 11303 7168,M 10517 11309 28672,M 11305 11315 28672,M 11310 11320 14336,M 10533 11325 64512,M 11265 11335 767,M 11269 11339 7168,M 11276 11346 35268,M 11349 11350 7168,M 10564 11356 7168,M 11290 11360 7168,M 11298 11368 4480,M 11352 11372 7168,M 11308 11378 35840,M 11373 11383 3853,M 11319 11389 14336,M 11323 11393 21504,M 11397 11400 1024,M 11404 11405 7168,M 11375 11410 50176,M 11414 11415 21504,M 11412 11422 4096,M 11392 11427 7168,M 10641 11433 14336,M 11435 11438 7168,M 10650 11442 100352,M 11442 11447 7168,M 11450 11451 21504,M 11018 11480 7168,M 11032 11494 7168,M 11497 11499 7168,M 11050 11512 7168,M 11057 11519 7168,M 11514 11524 1772,M 11527 11529 5922,M 11071 11533 7168,M 11087 11549 7168,M 11092 11554 9185,M 11103 11565 84556,M 11513 11569 5192,M 11563 11573 1413,M 11116 11578 64962,M 11577 11583 22552,M 11125 11587 86016,M 11564 11599 7645,M 11143 11605 35840,M 11151 11613 71230,M 11154 11616 57344,M 11159 11621 189752,M 11625 11626 57344,M 11612 11632 9517,M 11615 11635 7168,M 11179 11641 50176,M 11645 11646 35840,M 11651 11654 35840,M 11197 11659 14336,M 11662 11663 16361,M 11209 11671 5801,M 11215 11677 1112,M 11668 11683 2025,M 11567 11693 14336,M 11694 11696 11028,M 11577 11703 21504,M 11706 11707 14336,M 11706 11712 21504,M 11254 11716 71680,M 11603 11729 28672,M 11698 11733 1024,M 11701 11736 3553,M 11738 11744 7168,M 11747 11750 78848,M 11293 11755 11388,M 11636 11762 7168,M 11750 11770 21504,M 11767 11777 14336,M 11772 11782 100352,M 11661 11787 7168,M 11728 11798 5211,M 11732 11802 21504,M 11347 11809 35840,M 11811 11817 14336,M 11752 11822 43008,M 11809 11829 21504,M 11818 11838 216627,M 11822 11842 28672,M 11388 11850 7168,M 11393 11855 14336,M 11398 11860 7168,M 11404 11866 7168,M 11411 11873 21504,M 11418 11880 21504,M 11883 11886 7168,M 11856 11891 50176,M 11436 11898 14336,M 11889 11904 78848,M 11904 11909 21504,M 11451 11913 14336,M 11915 11920 33812,M 11925 11926 13642,M 11922 11937 7168,M 11927 11942 8192,M 11932 11947 21504,M 11701 11953 7168,M 11707 11959 7168,M 11712 11964 14336,M 11717 11969 57344,M 11940 11975 9668,M 11947 11982 14336]
private def c2_10 : List ZigzagEntry := [M 11985 11986 3769,M 11957 11992 7168,M 11962 11997 14336,M 11750 12002 50176,M 12007 12010 7168,M 11765 12017 7168,M 12002 12022 7168,M 12019 12029 75846,M 12033 12034 7168,M 12038 12039 7168,M 11980 12050 7168,M 11802 12054 14336,M 11991 12061 28672,M 11999 12069 7168,M 11822 12074 7168,M 12012 12082 7168,M 12083 12089 151836,M 12023 12093 7168,M 12089 12099 105669,M 12094 12104 21504,M 11857 12109 14336,M 12083 12118 35840,M 12090 12125 14336,M 11880 12132 14336,M 12103 12138 78848,M 11891 12143 35840,M 11898 12150 7168,M 12152 12156 43008,M 11909 12161 7168,M 11913 12165 7168,M 12057 12183 1024,M 12187 12193 14336,M 12073 12199 21504,M 12189 12209 7168,M 12089 12215 100352,M 12200 12220 7168,M 12225 12228 7168,M 12107 12233 7168,M 12236 12237 1024,M 12117 12243 7168,M 12244 12250 14336,M 12254 12255 28672,M 12260 12263 7168,M 12267 12268 21504,M 12260 12275 21504,M 12154 12280 50176,M 12284 12285 21504,M 12289 12290 28672,M 12294 12297 7168,M 12298 12304 7168,M 12253 12309 7168,M 12260 12316 23819,M 12311 12321 14336,M 12268 12324 7168,M 12275 12331 14336,M 12332 12335 93184,M 12335 12339 78848,M 12337 12342 14336,M 12290 12346 14336,M 12332 12353 7168,M 12336 12357 7168,M 12340 12361 57344,M 12344 12365 14336,M 12363 12369 7168,M 12372 12373 7168]
private def s2 : List ZigzagEntry := (((c2_0 ++ c2_1) ++ (c2_2 ++ (c2_3 ++ c2_4))) ++ ((c2_5 ++ (c2_6 ++ c2_7)) ++ (c2_8 ++ (c2_9 ++ c2_10))))
private def c3_0 : List ZigzagEntry := [M 76 77 175586,M 196 197 57344,M 198 243 92160,M 305 306 29118,M 322 325 7168,M 333 337 21504,M 328 343 21504,M 346 349 7168,M 348 354 34622,M 352 358 7168,M 362 363 7168,M 196 482 102658,M 483 528 28672,M 279 565 20480,M 313 599 14336,M 327 613 50176,M 341 627 41406,M 345 631 164902,M 632 635 7168,M 353 639 21504,M 357 643 21504,M 646 647 7168,M 703 704 28488,M 783 784 7168,M 812 813 14336,M 611 831 14336,M 619 839 14336,M 629 849 7168,M 852 855 9566,M 639 859 14336,M 857 863 14336,M 648 868 25771,M 904 908 7168,M 913 914 14336,M 910 946 71680,M 914 950 7168,M 944 972 21504,M 811 976 7168,M 984 989 64512,M 831 996 7168,M 989 1004 14336,M 847 1012 35840,M 851 1016 21504,M 855 1020 7168,M 859 1024 7168,M 1022 1028 14336,M 867 1032 21504,M 1049 1055 14336,M 949 1069 33254,M 963 1083 7168,M 1066 1094 35840,M 1070 1098 21504,M 1094 1115 21504,M 1109 1124 7168,M 1116 1131 7168,M 1015 1135 36020,M 1137 1140 43008,M 1025 1145 7168,M 1148 1149 7168,M 1153 1154 14336,M 1092 1176 7168,M 1180 1181 7168,M 1113 1197 14336,M 1117 1201 14336,M 1197 1212 7168,M 1132 1216 28672,M 1219 1220 31744,M 1140 1224 21504,M 1144 1228 7168,M 1148 1232 14336,M 1235 1236 7168,M 1241 1242 49410,M 1242 1247 35074,M 1252 1253 43008,M 1257 1258 57344,M 1247 1262 27906,M 1265 1266 28672,M 1255 1270 14336,M 1259 1274 28672,M 1276 1279 28672,M 1283 1284 14336,M 1282 1288 28672,M 1292 1293 29899,M 1262 1297 20738,M 1266 1301 14336,M 1270 1305 7168,M 1274 1309 21504,M 1278 1313 21504,M 1307 1317 14336,M 1315 1321 7168,M 1319 1325 7168,M 1294 1329 7168,M 1332 1335 21504,M 1334 1340 14336,M 1338 1344 14336,M 1348 1349 14336,M 1343 1353 14336,M 1356 1357 7168,M 1361 1362 21504,M 428 1429 35063,M 1430 1485 33740,M 1524 1560 908,M 591 1592 29426,M 612 1613 7168,M 1614 1629 7168,M 633 1634 19957,M 637 1638 7168,M 646 1647 28672,M 702 1703 57344,M 1704 1749 28672,M 1565 1785 7168,M 1813 1814 754,M 1833 1834 7168,M 850 1851 79170,M 854 1855 57344,M 1855 1861 35840,M 1867 1868 7168,M 1899 1904 7168,M 1749 1914 21504,M 1935 1940 14336,M 1784 1949 46663,M 1935 1963 15047,M 1949 1977 37760,M 1970 1991 7168,M 1851 2016 28672,M 1856 2021 14336,M 1032 2033 7168,M 1929 2049 7168]
private def c3_1 : List ZigzagEntry := [M 1943 2063 8493,M 2069 2070 4272,M 1977 2097 14336,M 1117 2118 28982,M 1137 2138 7168,M 2026 2146 7168,M 2153 2154 1024,M 2097 2181 7168,M 2133 2217 7168,M 2221 2224 10023,M 1240 2241 7168,M 1245 2246 28672,M 1250 2251 57743,M 1257 2258 14336,M 2249 2264 4096,M 2267 2270 7168,M 2269 2279 275,M 1292 2293 10094,M 2264 2299 7168,M 2276 2311 14336,M 1330 2331 128290,M 2333 2336 75669,M 2335 2341 38510,M 1347 2348 6924,M 2345 2355 2305,M 2362 2363 7168,M 2391 2398 83291,M 2409 2413 25947,M 2383 2428 142924,M 2436 2443 71244,M 2413 2458 18779,M 2419 2464 19260,M 2443 2479 21504,M 2457 2493 21504,M 2465 2501 7168,M 2492 2520 7168,M 2531 2532 28672,M 2532 2537 14336,M 2548 2549 338,M 2541 2556 7168,M 2568 2571 21180,M 2573 2579 12836,M 2428 2593 7168,M 2454 2619 7168,M 2463 2628 14336,M 2608 2644 14336,M 2622 2658 7168,M 2507 2672 7168,M 2695 2696 35840,M 2702 2703 7168,M 2692 2713 4729,M 2567 2732 35840,M 2573 2738 21980,M 2583 2748 17193,M 2650 2770 7168,M 2077 2792 7168,M 2784 2812 11503,M 2698 2818 7168,M 2832 2847 636,M 2735 2855 7168,M 2812 2896 7168,M 2900 2905 7905,M 2851 2935 7168,M 2858 2942 7168,M 2957 2958 28672,M 2959 2964 19966,M 2961 2976 7168,M 2966 2981 7168,M 2991 2992 16384,M 3007 3008 4242,M 2979 3014 5630,M 2992 3027 7168,M 2335 3050 36040,M 3051 3057 19180,M 3062 3063 1302,M 3072 3073 1061,M 3096 3103 50176,M 2622 3117 7168,M 3103 3139 28672,M 2664 3159 14336,M 3152 3180 7168,M 3191 3196 7168,M 2716 3211 1770,M 2733 3228 7492,M 3233 3239 1163,M 3139 3259 7168,M 2784 3279 21504,M 3279 3307 14336,M 3311 3316 7168,M 3346 3347 11408,M 3242 3362 30221,M 3379 3380 917,M 2916 3411 688,M 3353 3437 337,M 3447 3448 8136,M 3452 3453 21504,M 3453 3458 14336,M 3461 3462 2824,M 3457 3472 14336,M 3468 3483 5496,M 3494 3500 7061,M 3011 3506 7168,M 3535 3536 6661,M 3541 3542 68798,M 3543 3546 8783,M 3549 3550 4815,M 3062 3557 14336,M 3556 3566 7168,M 3076 3571 7168,M 3578 3579 43008,M 3584 3585 63063,M 3582 3589 42542,M 3593 3594 43008,M 3593 3598 14336,M 3602 3603 43008,M 3584 3612 43008,M 3588 3616 28672,M 3592 3620 102999,M 3620 3625 44904,M 3602 3630 27216,M 3607 3635 8582,M 3642 3643 21504,M 3644 3649 23552,M 3646 3661 7168,M 3651 3666 14336,M 3658 3673 12574,M 3680 3686 7168,M 3696 3697 7168]
private def c3_2 : List ZigzagEntry := [M 3617 3701 14336,M 3622 3706 7168,M 3627 3711 7168,M 3632 3716 14970,M 3724 3725 37060,M 3725 3730 15556,M 3651 3735 10460,M 3658 3742 5152,M 3666 3750 7168,M 3678 3762 21835,M 3692 3776 49278,M 3781 3786 21504,M 3791 3792 14336,M 3789 3804 9216,M 3798 3813 13192,M 3833 3834 5752,M 3849 3850 6605,M 3853 3854 263,M 3859 3860 3134,M 3868 3869 5185,M 3874 3877 2290,M 3878 3884 4780,M 3884 3894 16775,M 3901 3902 19488,M 3698 3908 14336,M 3703 3913 7168,M 3707 3917 7168,M 3712 3922 7168,M 3721 3931 7168,M 3936 3937 750,M 3920 3941 7168,M 3742 3952 12574,M 3758 3968 682,M 3764 3974 6400,M 3775 3985 1915,M 3780 3990 35840,M 3784 3994 21504,M 3791 4001 14336,M 3799 4009 8882,M 3999 4014 7168,M 3816 4026 5122,M 3823 4033 7770,M 4033 4039 602,M 4011 4046 7168,M 4029 4064 522,M 4068 4074 7902,M 4044 4079 7168,M 3874 4084 1390,M 4089 4090 2948,M 3887 4097 7168,M 3897 4107 7168,M 4116 4117 35840,M 4118 4123 28672,M 4128 4131 14336,M 4124 4139 64857,M 4128 4143 42245,M 4132 4147 7168,M 4153 4156 8107,M 4161 4167 3026,M 4169 4170 2041,M 4140 4175 1723,M 4144 4179 8323,M 4149 4184 17552,M 4154 4189 14336,M 4158 4193 788,M 4163 4198 10384,M 4168 4203 32775,M 4208 4211 7168,M 4214 4220 8439,M 4219 4229 12970,M 4223 4233 14336,M 4173 4243 7168,M 4180 4250 7168,M 4188 4258 7784,M 4193 4263 8810,M 4198 4268 10384,M 4269 4271 1089,M 4277 4278 14336,M 4212 4282 5194,M 4214 4284 12161,M 4219 4289 7168,M 4224 4294 2490,M 4312 4313 35840,M 4315 4318 7168,M 4317 4323 28672,M 4322 4332 14336,M 4338 4339 607,M 4335 4350 7168,M 4366 4367 7168,M 4396 4404 201764,M 4411 4417 130084,M 4422 4426 41984,M 1430 4433 13846,M 4397 4452 31744,M 4417 4472 37924,M 4428 4483 14336,M 4433 4488 6678,M 4460 4505 7168,M 4479 4524 21504,M 4486 4531 38146,M 4517 4553 23588,M 4531 4567 30978,M 4581 4586 2084,M 4595 4596 1328,M 4604 4605 28672,M 4604 4619 7168,M 4634 4635 19240,M 4631 4641 4629,M 1649 4652 6529,M 4671 4679 85048,M 4694 4695 7168,M 4700 4703 7168,M 4497 4717 7168,M 4725 4732 982,M 4697 4742 7168,M 4706 4751 43008,M 4737 4773 7168,M 4744 4780 14336,M 4767 4795 9439,M 4777 4805 7168,M 4820 4821 7168,M 4824 4839 7434,M 4854 4855 28994,M 4870 4871 9526,M 4898 4899 22036,M 4740 4905 14854,M 4934 4935 28672,M 4941 4942 2157]
private def c3_3 : List ZigzagEntry := [M 4957 4958 7168,M 4964 4965 532,M 4962 4983 7168,M 5001 5016 1309,M 4870 5035 16416,M 4931 5051 7168,M 4937 5057 3800,M 5048 5076 7168,M 5082 5103 7168,M 2152 5155 14336,M 5082 5166 10240,M 2197 5200 1250,M 2240 5243 66248,M 5244 5249 30408,M 5249 5264 23240,M 2292 5295 14336,M 2331 5334 31933,M 5342 5343 5699,M 5345 5355 7168,M 5363 5367 180,M 5386 5394 82108,M 5409 5410 28672,M 5386 5431 21504,M 5410 5455 21504,M 5421 5466 21504,M 5482 5488 2092,M 5459 5495 8992,M 5491 5519 7168,M 5534 5539 12590,M 5539 5554 5422,M 5570 5573 792,M 5585 5586 2295,M 5613 5614 14336,M 5620 5621 1345,M 5646 5647 1043,M 5619 5655 14336,M 4955 5670 7168,M 5677 5678 13628,M 5660 5688 831,M 5695 5716 962,M 5028 5743 903,M 5748 5751 7168,M 5645 5765 7168,M 5075 5790 95696,M 5791 5797 29704,M 5845 5848 914,M 2867 5870 7168,M 5791 5875 7168,M 5881 5902 7168,M 5233 5948 2119,M 5953 5956 3872,M 2957 5960 21677,M 5965 5966 173,M 6008 6009 11679,M 6034 6036 1416,M 6010 6045 6236,M 3046 6049 21504,M 6037 6057 1574,M 6043 6063 18893,M 6060 6070 15645,M 6065 6075 6853,M 3076 6079 14336,M 5610 6105 7168,M 5619 6114 7168,M 6108 6144 18143,M 6146 6151 2145,M 6167 6168 1263,M 6158 6186 179,M 6228 6238 1942,M 6258 6259 7168,M 6285 6286 30152,M 6335 6339 501,M 5864 6359 446,M 5872 6367 1379,M 6286 6370 8914,M 6441 6442 3712,M 6365 6449 14336,M 5958 6453 28672,M 6472 6473 7709,M 6487 6488 7168,M 6503 6504 21504,M 6484 6519 2496,M 6492 6527 4096,M 6530 6536 20195,M 6505 6540 18148,M 6049 6544 7168,M 6532 6552 7168,M 6558 6559 37894,M 6559 6562 7408,M 6556 6566 5859,M 6560 6570 5842,M 6079 6574 7168,M 3576 6579 64512,M 3580 6583 28672,M 6581 6588 81694,M 6585 6592 29468,M 6591 6597 7168,M 6598 6603 5995,M 6615 6616 7168,M 6592 6620 7168,M 6598 6626 1968,M 3640 6643 30227,M 6662 6663 10101,M 6687 6688 13933,M 6365 6695 4652,M 6699 6700 7168,M 6623 6707 8270,M 6761 6762 14336,M 6771 6772 14336,M 6777 6778 43008,M 3780 6783 22985,M 6745 6801 7970,M 6812 6822 7168,M 6827 6828 7168,M 6779 6835 23107,M 6810 6845 765,M 6817 6852 9541,M 6859 6865 7168,M 6868 6869 32404,M 6872 6873 7168,M 6859 6879 6260,M 6863 6883 7168,M 6869 6889 10900,M 6889 6892 21504,M 6888 6898 21504,M 6899 6902 15132,M 6902 6906 7964,M 6701 6911 11998]
private def c3_4 : List ZigzagEntry := [M 6707 6917 1102,M 6744 6954 7168,M 6756 6966 7168,M 6762 6972 7168,M 6772 6982 7168,M 6778 6988 7168,M 6991 6992 7168,M 7010 7012 7168,M 6821 7031 5088,M 7034 7040 14336,M 6989 7045 2719,M 6846 7056 3869,M 7025 7060 7168,M 7027 7062 4795,M 7069 7071 7168,M 7078 7079 43008,M 7082 7083 28672,M 7085 7088 22333,M 7072 7092 28672,M 7091 7097 14336,M 7101 7102 7168,M 7096 7106 14336,M 7100 7110 7168,M 6904 7114 7168,M 4116 7119 98502,M 4120 7123 10626,M 4127 7130 8955,M 7126 7141 19654,M 7021 7147 7168,M 7137 7152 195,M 7149 7159 2058,M 7038 7164 7168,M 7045 7171 7168,M 7140 7175 14336,M 7058 7184 1812,M 7153 7188 14336,M 7157 7192 2716,M 7198 7199 38157,M 7204 7205 43008,M 7208 7209 7168,M 7211 7214 991,M 7091 7217 23595,M 7096 7222 7168,M 7206 7226 23256,M 7221 7231 7168,M 7234 7235 7168,M 7229 7239 7168,M 7175 7245 7168,M 7186 7256 7168,M 7195 7265 7168,M 7199 7269 7168,M 7204 7274 14336,M 7275 7278 14336,M 7263 7283 11173,M 7218 7288 14336,M 7223 7293 7168,M 7295 7298 21504,M 7294 7304 14336,M 7304 7307 7168,M 7311 7312 9557,M 4314 7317 14336,M 7286 7321 7168,M 7319 7325 7168,M 7294 7329 26355,M 7297 7332 43435,M 7329 7339 14336,M 7340 7343 8301,M 7342 7346 21931,M 7343 7358 7168,M 7361 7362 427,M 7363 7368 7168,M 7375 7376 157696,M 7373 7382 135323,M 7377 7386 7168,M 7390 7391 116736,M 7389 7397 21504,M 7394 7401 27648,M 7397 7404 14336,M 7406 7411 7168,M 7416 7417 57344,M 7423 7424 58274,M 7383 7428 232293,M 7387 7432 31744,M 7428 7436 167781,M 7395 7440 21504,M 7437 7444 14336,M 7403 7448 39726,M 7446 7452 7168,M 7451 7456 46869,M 7414 7459 14336,M 7418 7463 20480,M 7424 7469 29602,M 7475 7476 57344,M 7479 7480 7168,M 7477 7484 16073,M 7456 7492 31744,M 7497 7498 20478,M 7470 7506 7168,M 7482 7510 14336,M 7509 7515 21504,M 7515 7520 14336,M 7497 7525 7168,M 7526 7529 8192,M 7537 7538 14336,M 7539 7544 14336,M 7541 7556 7168,M 7547 7562 7168,M 7572 7575 14336,M 7587 7588 43008,M 7427 7592 113819,M 7431 7596 50176,M 7592 7600 14336,M 7596 7604 43008,M 7602 7609 14336,M 7448 7613 32558,M 7453 7618 10968,M 7459 7624 7168,M 7627 7630 7168,M 7634 7635 930,M 7474 7639 14336,M 7637 7644 79831,M 7641 7648 43008,M 7647 7653 17408,M 7657 7658 3072,M 7662 7663 12552,M 7504 7669 98398,M 7674 7675 7168,M 7674 7680 7168]
private def c3_5 : List ZigzagEntry := [M 7681 7686 3072,M 7700 7701 43008,M 7701 7706 14336,M 7548 7713 1024,M 7706 7721 7168,M 7568 7733 13072,M 7737 7740 9916,M 7587 7752 21504,M 7758 7759 59647,M 7759 7766 45311,M 7771 7772 5177,M 7775 7780 4861,M 7672 7792 14336,M 7771 7799 24485,M 7775 7803 4455,M 7782 7810 15770,M 7789 7817 21504,M 7822 7827 7168,M 7839 7840 22679,M 7840 7855 7168,M 7857 7860 13472,M 7862 7868 473,M 7793 7877 7168,M 7799 7883 7168,M 7810 7894 7168,M 7824 7908 10180,M 7924 7939 1175,M 7864 7948 5070,M 7954 7955 7168,M 7908 7964 3012,M 7964 7969 22040,M 7967 7982 14336,M 7974 7989 3158,M 7996 7997 12886,M 8002 8008 7168,M 7981 8016 8330,M 7989 8024 2914,M 7996 8031 7168,M 8004 8039 24586,M 8039 8045 7168,M 8014 8049 6481,M 8053 8056 976,M 8059 8060 7168,M 8058 8064 40124,M 8062 8072 7168,M 8073 8075 2187,M 7592 8087 92315,M 8090 8091 7168,M 7600 8095 7168,M 7604 8099 35840,M 8103 8104 21504,M 7613 8108 11054,M 7618 8113 3800,M 7626 8121 14336,M 7636 8131 78638,M 8099 8135 7168,M 7645 8140 65495,M 8137 8144 3677,M 8113 8149 427,M 7672 8167 7168,M 7679 8174 13233,M 7700 8195 21504,M 8196 8201 7168,M 7737 8232 12309,M 7752 8247 14336,M 7758 8253 13670,M 7762 8257 27648,M 8255 8262 19898,M 8146 8266 10390,M 8264 8270 3112,M 7784 8279 7168,M 8169 8289 14336,M 8266 8294 21844,M 8313 8314 7168,M 8199 8319 77,M 8337 8338 706,M 8349 8350 21504,M 8353 8356 4475,M 8365 8366 39589,M 8369 8370 7168,M 8294 8378 7168,M 8310 8394 4900,M 8399 8400 1162,M 8408 8423 7168,M 8351 8435 7892,M 7947 8442 1714,M 8440 8446 21009,M 8449 8450 43008,M 7960 8455 35840,M 7964 8459 17284,M 8460 8465 8052,M 7974 8469 4010,M 8418 8474 7168,M 8486 8488 7168,M 7999 8494 14336,M 8497 8503 7168,M 8506 8509 14336,M 8483 8518 7168,M 8521 8523 1374,M 8493 8528 7168,M 8531 8537 9760,M 8508 8543 11807,M 8051 8546 57413,M 8547 8550 960,M 8552 8558 14336,M 8560 8563 7168,M 8557 8567 2450,M 8561 8571 28672,M 8565 8575 29892,M 8575 8579 22724,M 8585 8586 11260,M 8585 8592 14336,M 8597 8602 7168,M 8609 8612 7168,M 8592 8620 7168,M 8598 8626 3405,M 8609 8637 7168,M 8645 8646 13312,M 8329 8659 7168,M 8347 8677 7168,M 8673 8683 13896,M 8360 8690 7168,M 8365 8695 7168,M 8617 8701 14336,M 8624 8708 14336,M 8729 8730 7168,M 8656 8740 7168,M 8747 8762 5751]
private def c3_6 : List ZigzagEntry := [M 8757 8767 9116,M 8770 8776 14336,M 8779 8780 50654,M 8783 8784 20208,M 8787 8792 5158,M 8743 8799 7168,M 8796 8811 7168,M 8814 8824 15320,M 8827 8833 7168,M 8836 8839 17583,M 8812 8847 30720,M 8816 8851 13288,M 8821 8856 5570,M 8864 8865 14336,M 8863 8869 7168,M 8871 8874 31225,M 8861 8881 26669,M 8880 8886 2991,M 8890 8891 78848,M 8886 8896 2450,M 8890 8900 21504,M 8894 8904 14336,M 8905 8909 28672,M 8708 8918 7168,M 8738 8948 1083,M 8743 8953 14336,M 8749 8959 7168,M 8758 8968 7168,M 8957 8972 318,M 8976 8979 5389,M 8773 8983 7168,M 8986 8988 7168,M 8989 8992 7168,M 8995 8996 4590,M 8798 9008 1912,M 8956 9012 7168,M 8809 9019 9982,M 9029 9030 35165,M 8977 9033 518,M 9039 9040 14336,M 9038 9044 21326,M 9046 9049 11089,M 9020 9055 3536,M 9026 9061 12306,M 8855 9065 675,M 8859 9069 984,M 9071 9073 37276,M 9073 9079 8604,M 9080 9083 7168,M 8876 9086 7168,M 8880 9090 14336,M 9074 9094 7168,M 9078 9098 28672,M 9082 9102 1258,M 9097 9107 7168,M 9101 9111 14336,M 8906 9116 7168,M 9119 9120 7168,M 9123 9128 9866,M 9139 9140 11890,M 9142 9143 10891,M 9022 9148 15333,M 9026 9152 10246,M 9030 9156 7168,M 9151 9161 6973,M 9040 9166 7168,M 9164 9170 7168,M 9172 9175 20016,M 9147 9182 7168,M 9064 9190 14336,M 9160 9195 4005,M 9164 9199 8192,M 9197 9203 43008,M 9173 9208 14336,M 9087 9213 16955,M 9200 9220 57344,M 9098 9224 14336,M 9225 9228 2716,M 9222 9232 4597,M 9226 9236 35840,M 9239 9240 21504,M 9241 9245 14336,M 9181 9251 2716,M 9187 9257 7168,M 9191 9261 7168,M 9195 9265 14336,M 9259 9269 329,M 9204 9274 46115,M 9208 9278 7168,M 9212 9282 7168,M 9216 9286 7168,M 9219 9289 14336,M 9274 9294 38947,M 9279 9299 7168,M 9294 9304 24611,M 9240 9310 14336,M 9310 9314 7168,M 9319 9320 7168,M 9290 9325 43008,M 9294 9329 7168,M 9331 9334 7168,M 9330 9340 3873,M 9309 9344 7168,M 9345 9349 21504,M 9341 9356 14336,M 9357 9360 14336,M 9349 9364 14336,M 9364 9369 7168,M 8086 9373 7168,M 9376 9377 34971,M 9374 9382 7168,M 8099 9386 7168,M 9384 9391 7168,M 9392 9398 6299,M 8131 9418 71470,M 9421 9422 16334,M 9421 9428 4959,M 9415 9451 7168,M 9468 9469 1453,M 8213 9500 5872,M 8232 9519 5141,M 9539 9540 39303,M 8257 9544 7168,M 9548 9554 10631,M 8308 9595 8192,M 9582 9603 727,M 8332 9619 7168,M 8342 9629 4096]
private def c3_7 : List ZigzagEntry := [M 8348 9635 2781,M 8351 9638 7168,M 8357 9644 14336,M 9644 9650 7168,M 9652 9655 7168,M 9682 9684 11503,M 8413 9700 11450,M 8418 9705 14336,M 8428 9715 7168,M 8433 9720 7168,M 8438 9725 2886,M 9727 9729 4744,M 9728 9734 7168,M 9730 9736 1674,M 9737 9740 14336,M 9743 9744 7168,M 9699 9755 326,M 8477 9764 61,M 8487 9774 14336,M 8494 9781 7168,M 8500 9787 10088,M 8506 9793 28672,M 9766 9801 13921,M 8524 9811 7168,M 8531 9818 13521,M 8534 9821 32891,M 9791 9826 8729,M 8543 9830 7168,M 8548 9835 694,M 9821 9841 25723,M 9838 9844 4656,M 9840 9846 1323,M 8562 9849 5557,M 9851 9852 7168,M 8570 9857 7168,M 8574 9861 7168,M 8579 9866 7168,M 8583 9870 42337,M 8587 9874 23074,M 9872 9879 4858,M 9883 9884 7168,M 9564 9894 1389,M 9876 9904 21504,M 9883 9911 7168,M 8645 9932 14336,M 8656 9943 1024,M 9961 9964 7168,M 9974 9976 7168,M 9973 9979 8409,M 9977 9983 2167,M 9904 9988 14336,M 9930 10014 11547,M 8747 10034 360,M 10026 10041 4524,M 10044 10054 7168,M 10057 10063 10316,M 10061 10067 45501,M 10067 10070 22800,M 10072 10073 7168,M 10025 10081 5791,M 10029 10085 7615,M 10035 10091 14336,M 10103 10105 17582,M 10100 10110 30490,M 10113 10115 7168,M 10119 10121 12481,M 10123 10126 56247,M 10100 10135 7168,M 8853 10140 4090,M 10108 10143 1355,M 10111 10146 14336,M 10148 10154 16339,M 8872 10159 1024,M 8875 10162 8265,M 8880 10167 15531,M 10151 10171 14336,M 10155 10175 14336,M 9849 10179 4948,M 8897 10184 5165,M 10177 10187 21504,M 10190 10191 14336,M 10194 10195 7168,M 10014 10224 4379,M 10025 10235 36826,M 10029 10239 17150,M 10033 10243 20323,M 10044 10254 26264,M 10244 10259 7168,M 8977 10264 9696,M 10059 10269 7168,M 10064 10274 7168,M 10275 10278 7168,M 8995 10282 10143,M 10243 10299 14336,M 10291 10306 6158,M 10316 10317 7168,M 10326 10327 108396,M 10325 10331 14336,M 10333 10336 44496,M 10310 10345 7168,M 10314 10349 7168,M 10320 10355 7168,M 10358 10360 57344,M 10359 10365 74995,M 10367 10370 14336,M 10165 10375 7168,M 10358 10378 28672,M 10381 10382 7168,M 10368 10388 7168,M 10372 10392 7168,M 10387 10397 7168,M 10401 10402 28672,M 10402 10406 14336,M 9123 10410 20854,M 10409 10414 23656,M 10294 10420 6061,M 9139 10426 7168,M 10429 10430 2152,M 10311 10437 43008,M 10316 10442 14336,M 10437 10447 35840,M 10324 10450 23173,M 10329 10455 7168,M 10458 10459 7168,M 9176 10463 5680,M 10432 10467 3710,M 10438 10473 7168,M 10477 10478 7168]
private def c3_8 : List ZigzagEntry := [M 10484 10486 41050,M 10456 10491 8837,M 10368 10494 7168,M 10462 10497 21504,M 10482 10502 7168,M 10485 10505 43008,M 10507 10508 7168,M 10506 10512 7168,M 9228 10515 7168,M 10394 10520 7168,M 10523 10526 7168,M 10404 10530 28672,M 10468 10538 7168,M 10472 10542 7168,M 10547 10548 7168,M 10550 10553 393,M 10487 10557 14336,M 10492 10562 7168,M 10497 10567 14336,M 10501 10571 6144,M 10504 10574 14336,M 10577 10578 7168,M 10566 10586 54752,M 10580 10590 7168,M 10584 10594 7168,M 10530 10600 14336,M 9317 10604 20476,M 10574 10609 7168,M 9326 10613 7168,M 10583 10618 57344,M 10587 10622 35840,M 10628 10629 28672,M 9347 10634 3699,M 10603 10638 14336,M 10643 10646 7168,M 10636 10651 14336,M 10650 10655 35840,M 10658 10659 7168,M 9874 10666 1570,M 10663 10670 55970,M 10675 10676 28672,M 10679 10684 10280,M 10668 10696 28672,M 10698 10699 9579,M 10698 10704 14336,M 10684 10712 4173,M 10693 10721 49152,M 10725 10730 7378,M 10743 10744 7168,M 10742 10757 8966,M 9970 10762 1590,M 10766 10768 28672,M 10768 10774 14336,M 10698 10782 17718,M 10704 10788 7168,M 10721 10805 14336,M 10726 10810 8207,M 10025 10817 4351,M 10030 10822 43008,M 10743 10827 6657,M 10045 10837 21504,M 10051 10843 21504,M 10763 10847 4116,M 10767 10851 8192,M 10849 10855 1953,M 10776 10860 27951,M 10864 10865 22896,M 10868 10873 8192,M 10090 10882 993,M 10832 10888 3833,M 10838 10894 13267,M 10841 10897 3922,M 10112 10904 2440,M 10114 10906 19380,M 10117 10909 21504,M 10857 10913 1855,M 10914 10917 14336,M 10132 10924 1173,M 10895 10930 7168,M 10899 10934 36942,M 10147 10939 563,M 10149 10941 34408,M 10910 10945 5183,M 10946 10948 7168,M 10916 10951 7168,M 10164 10956 11781,M 10956 10959 7168,M 10963 10964 7168,M 10962 10968 14336,M 10953 10973 14336,M 10968 10978 7168,M 10972 10982 21504,M 10986 10987 7168,M 10781 10991 14336,M 10787 10997 18261,M 10806 11016 7168,M 10239 11031 9982,M 10826 11036 3952,M 10254 11046 19096,M 11034 11049 520,M 10843 11053 14336,M 10266 11058 5568,M 10853 11063 14336,M 11065 11067 1871,M 10279 11071 14336,M 11074 11075 11920,M 10291 11083 2407,M 10878 11088 14336,M 10881 11091 26626,M 10894 11104 2808,M 10901 11111 6832,M 10903 11113 10118,M 11118 11119 7168,M 11121 11123 7168,M 11125 11128 21504,M 11102 11137 23726,M 11107 11142 7168,M 11111 11146 6326,M 11150 11152 21504,M 11152 11158 7168,M 10371 11163 14336,M 10957 11167 7168,M 11152 11172 7168,M 11171 11177 17892,M 11179 11182 66560,M 10977 11187 3612,M 10981 11191 780,M 10985 11195 7168]
private def c3_9 : List ZigzagEntry := [M 11198 11199 7168,M 11202 11207 7168,M 10422 11214 2030,M 11206 11221 7168,M 11101 11227 7168,M 10439 11231 35829,M 11218 11233 6580,M 11113 11239 7168,M 11118 11244 57344,M 11243 11249 7168,M 11250 11253 28672,M 10468 11260 19325,M 11231 11266 28672,M 11236 11271 7168,M 11265 11275 4032,M 11276 11282 19004,M 11252 11287 8192,M 11166 11292 2565,M 11274 11294 7168,M 11279 11299 7168,M 11286 11306 14336,M 11290 11310 21504,M 11315 11316 21504,M 11318 11322 157696,M 11260 11330 7168,M 11266 11336 9125,M 11270 11340 7168,M 11277 11347 53336,M 11346 11352 14336,M 11287 11357 1024,M 11291 11361 7168,M 10577 11369 32680,M 11353 11373 11021,M 11378 11379 28672,M 11375 11385 121856,M 11380 11390 14336,M 11390 11394 7168,M 11398 11401 8192,M 10615 11407 769,M 11410 11411 28672,M 11383 11418 28672,M 11413 11423 7168,M 10636 11428 7168,M 11420 11435 71680,M 11436 11439 28672,M 11442 11443 86016,M 10656 11448 14336,M 10990 11452 7168,M 11462 11483 626,M 11033 11495 7168,M 11046 11508 11928,M 11052 11514 8940,M 11060 11522 7168,M 11063 11525 7168,M 11068 11530 7168,M 11072 11534 7168,M 11088 11550 7168,M 11500 11556 704,M 11105 11567 42431,M 11554 11569 2017,M 11564 11574 7168,M 11577 11579 14336,M 11578 11584 7168,M 11586 11589 7168,M 11565 11600 21504,M 11144 11606 7168,M 11578 11613 36290,M 11612 11618 16346,M 11587 11622 71680,M 11165 11627 7168,M 11171 11633 7168,M 11616 11636 14336,M 11180 11642 71680,M 11639 11649 35840,M 11654 11655 21504,M 11656 11660 21504,M 11202 11664 4482,M 11666 11671 1367,M 11216 11678 14336,M 11563 11689 6609,M 11568 11694 25364,M 11235 11697 14336,M 11578 11704 14336,M 11583 11709 15384,M 11587 11713 7168,M 11716 11717 64512,M 11268 11730 4905,M 11273 11735 2948,M 11738 11740 7168,M 11619 11745 50176,M 11289 11751 7168,M 11738 11758 8616,M 11758 11764 1448,M 11768 11771 114688,M 11652 11778 14336,M 11322 11784 107520,M 11725 11795 3780,M 11337 11799 7168,M 11343 11805 5264,M 11741 11811 21504,M 11748 11818 223795,M 11755 11825 4220,M 11369 11831 7168,M 11837 11838 19917,M 11383 11845 7168,M 11781 11851 7168,M 11786 11856 71680,M 11401 11863 1024,M 11832 11867 43008,M 11872 11875 35840,M 11420 11882 21504,M 11852 11887 14336,M 11891 11892 7168,M 11885 11900 7168,M 11904 11905 50176,M 11909 11910 7168,M 11914 11915 40980,M 11916 11921 14336,M 11678 11930 7168,M 11923 11938 14336,M 11691 11943 14336,M 11696 11948 14336,M 11703 11955 7168,M 11709 11961 7168,M 11964 11965 7168,M 11935 11970 19476,M 11942 11977 1024,M 11948 11983 7168]
private def c3_10 : List ZigzagEntry := [M 11952 11987 15360,M 11741 11993 50176,M 11747 11999 14336,M 12000 12003 7168,M 11759 12011 86016,M 12012 12018 7168,M 12020 12023 28672,M 11778 12030 7168,M 12032 12036 14336,M 11970 12040 7168,M 11981 12051 14336,M 11985 12055 7168,M 11993 12063 35840,M 12000 12070 50176,M 12005 12075 13773,M 12013 12083 194844,M 12070 12090 35840,M 12024 12094 35840,M 11848 12100 222208,M 12102 12106 64512,M 12110 12111 7168,M 11867 12119 35840,M 11875 12127 14336,M 12124 12134 86016,M 11887 12139 7168,M 12143 12144 21504,M 12149 12152 71680,M 11905 12157 43008,M 12157 12162 35840,M 12051 12177 7168,M 12061 12187 21504,M 12189 12195 14336,M 12199 12200 14336,M 12190 12210 7168,M 12090 12216 14336,M 12097 12223 7168,M 12219 12229 21504,M 12108 12234 7168,M 12112 12238 7168,M 12118 12244 28672,M 12216 12251 7168,M 12248 12258 35840,M 12229 12264 14336,M 12143 12269 7168,M 12261 12276 114688,M 12156 12282 35840,M 12282 12287 28672,M 12290 12291 7168,M 12242 12298 14336,M 12299 12305 1746,M 12254 12310 7168,M 12307 12317 7168,M 12266 12322 4853,M 12321 12325 7168,M 12276 12332 107520,M 12280 12336 14336,M 12339 12340 64512,M 12287 12343 21504,M 12346 12347 7168,M 12333 12354 14336,M 12354 12358 14336,M 12341 12362 7168,M 12361 12366 50176,M 12364 12370 7168,M 12368 12374 14336]
private def s3 : List ZigzagEntry := (((c3_0 ++ c3_1) ++ (c3_2 ++ (c3_3 ++ c3_4))) ++ ((c3_5 ++ (c3_6 ++ c3_7)) ++ (c3_8 ++ (c3_9 ++ c3_10))))
private def c4_0 : List ZigzagEntry := [M 75 141 28672,M 143 198 99328,M 242 278 7168,M 279 307 50176,M 306 327 21950,M 337 340 14336,M 344 345 213860,M 347 350 50176,M 354 355 27454,M 353 359 43008,M 141 427 21504,M 197 483 50176,M 243 529 7168,M 305 591 127730,M 604 608 28672,M 328 614 7168,M 627 628 7168,M 346 632 28672,M 633 636 7168,M 634 640 14336,M 638 644 7168,M 362 648 58837,M 527 747 28672,M 749 785 14152,M 599 819 7168,M 811 832 33792,M 839 843 7168,M 850 851 28672,M 854 855 26274,M 854 860 28672,M 863 864 7168,M 867 868 26283,M 910 911 7168,M 899 935 129024,M 946 947 7168,M 929 957 7168,M 945 973 14336,M 812 977 14336,M 972 993 7168,M 832 997 7168,M 1004 1008 7168,M 1012 1013 28672,M 852 1017 7168,M 856 1021 7168,M 860 1025 21504,M 1028 1029 7168,M 1032 1033 7168,M 1055 1060 7168,M 1068 1069 2586,M 968 1088 28672,M 1067 1095 21504,M 989 1109 43008,M 1095 1116 14336,M 1113 1128 7168,M 1117 1132 43008,M 1135 1136 7168,M 1140 1141 7168,M 1140 1146 7168,M 1030 1150 14336,M 1077 1161 14336,M 1093 1177 7168,M 1098 1182 14336,M 1114 1198 7168,M 1201 1202 7168,M 1129 1213 7168,M 1216 1217 7168,M 1220 1221 10240,M 1224 1225 7168,M 1223 1229 7168,M 1232 1233 7168,M 1153 1237 7168,M 1243 1244 28672,M 1243 1248 35840,M 1251 1254 7168,M 1258 1259 35840,M 1248 1263 28672,M 1263 1267 14336,M 1256 1271 7168,M 1275 1276 35840,M 1279 1280 14336,M 1279 1285 7168,M 1288 1289 7168,M 1293 1294 14336,M 1263 1298 7168,M 1267 1302 7168,M 1303 1306 7168,M 1275 1310 28672,M 1311 1314 14336,M 1317 1318 7168,M 1316 1322 7168,M 1291 1326 28672,M 1330 1331 28672,M 1333 1336 21504,M 1335 1341 14336,M 1339 1345 14336,M 1340 1350 7168,M 1344 1354 7168,M 1348 1358 7168,M 1362 1363 14336,M 429 1430 54754,M 1483 1528 7168,M 563 1564 21504,M 1592 1593 7168,M 613 1614 14336,M 630 1631 40744,M 634 1635 16772,M 640 1641 7168,M 1647 1648 7168,M 703 1704 35840,M 1705 1750 12236,M 785 1786 6984,M 1819 1824 10329,M 1824 1839 3161,M 1851 1852 7168,M 1853 1856 22178,M 1642 1862 5950,M 868 1869 30550,M 1907 1910 7168,M 1750 1915 5068,M 1907 1943 27025,M 1914 1950 14336,M 1940 1968 7168,M 1950 1978 7168,M 1971 1992 4196,M 2016 2017 14336,M 1858 2023 7168,M 1869 2034 13312,M 1935 2055 14336]
private def c4_1 : List ZigzagEntry := [M 2063 2064 1325,M 2077 2083 14336,M 2109 2110 477,M 2118 2133 14646,M 2020 2140 7168,M 1151 2152 21504,M 2077 2161 7168,M 2113 2197 1250,M 2136 2220 12184,M 1235 2236 7168,M 1241 2242 81650,M 2242 2247 46080,M 2251 2252 14735,M 2246 2261 21504,M 2263 2264 10240,M 2258 2273 7168,M 2224 2280 2855,M 1295 2296 35840,M 2266 2301 7168,M 2311 2312 7168,M 2331 2332 89190,M 1337 2338 41854,M 2341 2342 9838,M 2341 2351 14336,M 1356 2357 12532,M 2375 2384 39599,M 2392 2399 3759,M 2412 2415 21504,M 2384 2429 7168,M 2399 2444 7168,M 2415 2460 14336,M 2420 2465 14336,M 2449 2485 28236,M 2458 2494 7168,M 2479 2507 14336,M 2493 2521 14336,M 2532 2533 7168,M 2537 2538 7168,M 2536 2551 21504,M 2548 2563 21504,M 2573 2574 7168,M 2582 2583 45865,M 2436 2601 28672,M 2456 2621 74671,M 2464 2629 12092,M 1935 2650 21504,M 1949 2664 1734,M 2650 2678 7168,M 2696 2697 28672,M 2539 2704 632,M 2717 2721 305,M 2568 2733 14660,M 2576 2741 7168,M 2584 2749 7168,M 2774 2775 423,M 2774 2802 7168,M 2695 2815 58081,M 2816 2821 7168,M 2833 2848 7168,M 2853 2856 7168,M 2815 2899 29409,M 2905 2906 737,M 2852 2936 10198,M 2867 2951 25686,M 2956 2961 14336,M 2966 2967 14336,M 2962 2977 7168,M 2967 2982 7168,M 2993 2996 4577,M 2296 3011 28672,M 3012 3016 7168,M 2993 3028 7168,M 3048 3051 33201,M 3053 3059 7168,M 2351 3066 7168,M 3076 3077 23995,M 3103 3109 14336,M 2628 3123 7168,M 3139 3145 7168,M 3139 3167 7168,M 3159 3187 7168,M 3176 3197 1102,M 2728 3223 7168,M 3227 3230 7168,M 2747 3242 37389,M 3147 3267 7168,M 3168 3288 858,M 3310 3311 21504,M 2833 3328 8904,M 2853 3348 7168,M 3243 3363 7168,M 3307 3391 7168,M 3345 3429 268,M 3441 3443 209,M 2955 3450 50176,M 2959 3454 17922,M 3454 3459 10754,M 2968 3463 2775,M 3458 3473 7168,M 2991 3486 7168,M 3007 3502 14336,M 3472 3507 7168,M 3502 3537 370,M 3048 3543 8783,M 3053 3548 38802,M 3545 3551 9021,M 3556 3559 12970,M 3557 3567 7168,M 3077 3572 9659,M 3580 3581 43008,M 3579 3586 35840,M 3583 3590 19126,M 3589 3595 13870,M 3594 3599 21504,M 3603 3606 7168,M 3612 3613 7168,M 3589 3617 21504,M 3620 3621 29422,M 3598 3626 7168,M 3603 3631 28672,M 3609 3637 94787,M 3641 3646 14336,M 3651 3652 13092,M 3647 3662 8132,M 3652 3667 5924,M 3676 3677 52482,M 3692 3693 11364,M 3614 3698 21504]
private def c4_2 : List ZigzagEntry := [M 3619 3703 14336,M 3623 3707 14336,M 3628 3712 14336,M 3635 3719 1414,M 3705 3726 15086,M 3647 3731 14693,M 3735 3736 1836,M 3721 3742 69636,M 3742 3757 1540,M 3761 3764 13568,M 3777 3778 7168,M 3782 3787 14336,M 3793 3796 3652,M 3791 3806 12966,M 3816 3817 18430,M 3801 3836 7168,M 3816 3851 14336,M 3821 3856 739,M 3858 3864 537,M 3871 3872 41968,M 3879 3880 7168,M 3887 3888 16384,M 3886 3896 358,M 3902 3903 5152,M 3908 3909 7168,M 3704 3914 14336,M 3709 3919 7168,M 3714 3924 12880,M 3724 3934 7168,M 3728 3938 7168,M 3733 3943 3432,M 3743 3953 1478,M 3760 3970 7168,M 3978 3979 12981,M 3979 3985 5253,M 3990 3991 28672,M 3991 3996 21504,M 3792 4002 7168,M 3954 4010 780,M 4001 4016 7168,M 3817 4027 4094,M 3825 4035 813,M 3832 4042 10755,M 3848 4058 2305,M 4031 4066 6176,M 4042 4077 3587,M 3871 4081 26640,M 4082 4085 7168,M 3883 4093 12161,M 4078 4098 7168,M 4105 4108 2505,M 4118 4119 79193,M 4119 4124 72025,M 4129 4132 14336,M 4125 4140 73548,M 4129 4144 7966,M 4134 4149 94893,M 4154 4157 14336,M 4166 4167 3565,M 4137 4172 14336,M 4174 4175 30673,M 4179 4182 1155,M 4150 4185 14336,M 4155 4190 8768,M 4159 4194 24720,M 4164 4199 15425,M 4169 4204 7168,M 4210 4213 10700,M 4215 4221 15308,M 4104 4230 5897,M 4224 4234 7168,M 4174 4244 8923,M 4183 4253 7168,M 4189 4259 7168,M 4194 4264 7168,M 4199 4269 8257,M 4203 4273 8781,M 4209 4279 9142,M 4279 4282 1974,M 4215 4285 6743,M 4270 4290 7168,M 4229 4299 5802,M 4314 4315 14336,M 4319 4320 19297,M 4319 4325 22585,M 4323 4333 14336,M 4342 4343 7168,M 4338 4353 7168,M 4377 4378 7168,M 4397 4405 42559,M 4412 4418 13887,M 4426 4429 13312,M 4387 4442 32106,M 4404 4459 57344,M 4422 4477 35840,M 4429 4484 6144,M 4451 4496 21504,M 4504 4511 21504,M 4480 4525 21504,M 1529 4532 7168,M 4522 4558 7168,M 4567 4568 978,M 4560 4588 7168,M 4599 4600 14336,M 4605 4606 7168,M 4605 4620 7168,M 1633 4636 7168,M 4638 4644 4904,M 4443 4663 7168,M 4672 4680 7168,M 4477 4697 14336,M 1703 4706 50176,M 4679 4724 25433,M 4692 4737 14336,M 4699 4744 21504,M 4707 4752 6391,M 4739 4775 14336,M 4745 4781 7168,M 4795 4801 2271,M 4780 4808 7168,M 4603 4823 1392,M 4839 4840 266,M 4855 4856 7168,M 4716 4881 7168,M 4899 4900 14868,M 4751 4916 7168,M 4900 4936 7700,M 4909 4945 7168]
private def c4_3 : List ZigzagEntry := [M 4934 4962 38912,M 4963 4968 4214,M 4984 4985 7168,M 2016 5019 7168,M 4925 5045 7168,M 4934 5054 7168,M 4940 5060 14336,M 4962 5082 24576,M 5013 5133 1362,M 5036 5156 3364,M 5182 5184 2053,M 5198 5213 904,M 5243 5244 59080,M 5245 5250 7168,M 5264 5265 8118,M 5264 5299 7954,M 5334 5335 24765,M 5338 5344 650,M 5346 5356 5395,M 4662 5377 120507,M 5394 5401 46268,M 5407 5412 7168,M 5394 5439 28672,M 5411 5456 14336,M 5467 5468 830,M 5454 5490 14336,M 2499 5502 32197,M 5502 5530 7168,M 5521 5542 796,M 2566 5569 22296,M 2573 5576 7168,M 5431 5596 14336,M 5614 5615 7168,M 5466 5631 14336,M 4934 5649 28672,M 5620 5656 7168,M 4956 5671 21504,M 5678 5679 3816,M 5667 5695 6966,M 5716 5731 2192,M 5030 5745 1083,M 5047 5762 7168,M 5769 5770 7168,M 5790 5791 44040,M 5792 5798 7168,M 2851 5854 7168,M 5868 5871 7168,M 5797 5881 15368,M 5210 5925 1028,M 5944 5950 6617,M 5956 5957 2049,M 5960 5961 7168,M 5964 5979 7168,M 6008 6011 16993,M 6037 6038 14336,M 6043 6046 7168,M 6049 6050 7168,M 6038 6058 7168,M 6063 6064 14336,M 6062 6072 7483,M 6066 6076 14336,M 6076 6080 7168,M 6108 6109 14520,M 5620 6115 7168,M 6144 6145 10975,M 5667 6162 3727,M 5677 6172 11430,M 6172 6193 4262,M 5748 6243 7168,M 5769 6264 14336,M 6286 6287 6902,M 6228 6348 3646,M 6355 6361 7168,M 6364 6367 5789,M 6370 6376 1746,M 6439 6445 7168,M 6447 6450 7168,M 6453 6454 21504,M 5990 6485 882,M 6006 6501 1042,M 6503 6506 7168,M 6517 6520 1024,M 6517 6527 3072,M 6502 6537 1954,M 6538 6541 7168,M 6053 6548 766,M 6533 6553 7168,M 6540 6560 10980,M 6562 6563 7168,M 6557 6567 6853,M 6561 6571 14336,M 6571 6575 7168,M 6579 6580 57344,M 6583 6584 21504,M 6582 6589 71308,M 6588 6594 74526,M 6592 6598 15132,M 3602 6605 12720,M 6589 6617 26334,M 6594 6622 45854,M 6623 6628 8912,M 6643 6644 8723,M 6677 6678 7168,M 6686 6692 28640,M 6693 6696 7168,M 6617 6701 19166,M 6643 6727 14336,M 6679 6763 7168,M 6769 6775 7168,M 6777 6780 12389,M 6783 6784 8649,M 6800 6802 3216,M 6496 6826 489,M 6824 6830 7168,M 6833 6836 7168,M 6812 6847 7168,M 6818 6853 7168,M 6860 6866 21504,M 6835 6870 21504,M 3871 6874 14336,M 6876 6879 3990,M 6879 6885 3082,M 6888 6889 40073,M 6892 6893 14336,M 6889 6899 22300,M 6893 6903 7168,M 6906 6907 796,M 6911 6912 4830]
private def c4_4 : List ZigzagEntry := [M 6724 6934 3522,M 6745 6955 10579,M 6953 6968 370,M 6976 6979 14336,M 6979 6985 7168,M 6780 6990 5221,M 6783 6993 7168,M 7004 7019 1439,M 6976 7032 15182,M 7035 7041 14336,M 7043 7046 14336,M 7021 7056 3299,M 6851 7061 1769,M 7028 7063 21504,M 7072 7073 14336,M 7045 7080 42270,M 6874 7084 7168,M 7069 7089 23539,M 7073 7093 7168,M 7098 7099 7168,M 7083 7103 21504,M 7097 7107 7168,M 7101 7111 52565,M 7111 7115 38229,M 7119 7120 91334,M 7120 7125 28672,M 7132 7135 201,M 7141 7142 1741,M 7022 7148 14336,M 7027 7153 21504,M 7034 7160 7168,M 7041 7167 7168,M 7046 7172 7168,M 7141 7176 7168,M 7149 7184 19310,M 7063 7189 14336,M 7070 7196 11264,M 7166 7201 4946,M 7080 7206 20766,M 4207 7210 7168,M 7195 7215 873,M 7092 7218 21504,M 7217 7223 30216,M 7224 7227 28672,M 7106 7232 7168,M 7226 7236 7168,M 4237 7240 13152,M 7178 7248 7168,M 7187 7257 12161,M 7196 7266 21504,M 7201 7271 13464,M 7205 7275 21504,M 7278 7279 7168,M 7215 7285 7168,M 7219 7289 16653,M 7294 7295 56815,M 7298 7299 7168,M 7295 7305 28143,M 7308 7309 3795,M 7312 7313 2389,M 7283 7318 5325,M 7287 7322 20423,M 7292 7327 7168,M 7324 7330 2317,M 7298 7333 7168,M 7305 7340 20975,M 7334 7344 3020,M 7339 7354 7168,M 7345 7360 3072,M 7348 7363 8395,M 7364 7369 7168,M 7377 7378 74752,M 7374 7383 239461,M 7378 7387 67584,M 7391 7392 102400,M 7391 7398 7168,M 7400 7401 65240,M 7405 7406 111381,M 7407 7412 13547,M 7418 7419 7168,M 7424 7425 21504,M 7384 7429 35840,M 7388 7433 28672,M 7392 7437 35840,M 7396 7441 35840,M 7400 7445 112485,M 7442 7449 7168,M 7447 7453 18136,M 7412 7457 6379,M 7415 7460 530,M 7420 7465 14336,M 7425 7470 14336,M 7477 7478 7168,M 7445 7481 93184,M 7484 7485 1737,M 7492 7493 7168,M 7465 7501 7168,M 7479 7507 50176,M 7510 7511 7168,M 7488 7516 7168,M 7520 7521 7168,M 7498 7526 13310,M 7504 7532 7168,M 7536 7541 14336,M 7546 7547 14336,M 7542 7557 7168,M 7548 7563 7168,M 7573 7576 7168,M 7588 7589 21504,M 7428 7593 57344,M 7432 7597 24576,M 7436 7601 94167,M 7440 7605 14336,M 7445 7610 12133,M 7609 7615 7168,M 7454 7619 13859,M 7461 7626 40960,M 7466 7631 7168,M 7471 7636 85806,M 7639 7640 7168,M 7644 7645 72663,M 7613 7649 14336,M 7648 7654 7168,M 7658 7659 7168,M 7499 7664 3635,M 7507 7672 35840,M 7648 7676 14336,M 7653 7681 10240]
private def c4_5 : List ZigzagEntry := [M 7662 7690 7168,M 7537 7702 12939,M 7702 7707 5628,M 7695 7716 1028,M 7709 7724 1971,M 7571 7736 33652,M 7578 7743 44765,M 7588 7753 14336,M 7760 7761 7168,M 7766 7767 16639,M 7767 7773 9471,M 7782 7783 7168,M 7765 7793 14336,M 7799 7800 10149,M 7802 7803 2713,M 7810 7811 1434,M 7790 7818 7364,M 7824 7829 7168,M 7831 7846 7168,M 7736 7856 12148,M 7743 7863 1487,M 7864 7870 7168,M 7794 7878 14336,M 7884 7889 4096,M 7820 7904 14336,M 7831 7915 5510,M 7938 7939 1896,M 7946 7948 2098,M 7872 7956 14336,M 7961 7966 29834,M 7971 7972 7168,M 7971 7986 15487,M 7937 7993 3746,M 7945 8001 11596,M 8004 8010 7168,M 7982 8017 7168,M 7992 8027 10184,M 7999 8034 11634,M 8039 8040 11641,M 8040 8046 7168,M 8051 8052 32428,M 8054 8057 909,M 8042 8062 14336,M 8065 8066 6472,M 8063 8073 9355,M 8067 8077 7168,M 7593 8088 50176,M 7597 8092 17408,M 8088 8096 14336,M 8099 8100 14336,M 8098 8105 43008,M 8104 8110 14336,M 7619 8114 7168,M 7627 8122 7168,M 8096 8132 7168,M 8100 8136 7168,M 8105 8141 21504,M 7651 8146 36605,M 8147 8152 11878,M 8140 8168 58327,M 8169 8175 15319,M 7701 8196 21504,M 7711 8206 2048,M 7740 8235 2748,M 7753 8248 7168,M 7759 8254 7168,M 8252 8259 58896,M 8262 8263 4750,M 8261 8267 7168,M 8152 8272 4710,M 7789 8284 7168,M 8262 8290 7980,M 8294 8295 7508,M 7820 8315 29834,M 7831 8326 2404,M 8324 8339 1687,M 7856 8351 35700,M 8359 8360 29740,M 7872 8367 14336,M 8287 8371 14336,M 8295 8379 340,M 8311 8395 7168,M 8329 8413 483,M 8409 8424 7168,M 8427 8437 7168,M 8358 8442 5867,M 8441 8447 7168,M 8449 8452 7168,M 7961 8456 14336,M 8456 8461 7168,M 7971 8466 15233,M 8413 8469 17494,M 8419 8475 7168,M 8489 8490 28672,M 8496 8498 1246,M 8505 8506 50176,M 8509 8510 7168,M 8484 8519 9870,M 8489 8524 14336,M 8034 8529 4466,M 8532 8538 7168,M 8540 8543 2529,M 8546 8547 43077,M 8532 8552 21504,M 8560 8561 56997,M 8544 8564 23071,M 8558 8568 7168,M 8562 8572 14336,M 8081 8576 14336,M 8579 8580 8388,M 8582 8589 28672,M 8586 8593 4092,M 8598 8603 7168,M 8589 8617 21504,M 8594 8622 14336,M 8600 8628 7168,M 8638 8641 719,M 8646 8651 4044,M 8332 8662 7168,M 8349 8679 7168,M 8357 8687 11552,M 8686 8692 15611,M 8366 8696 7168,M 8618 8702 14336,M 8635 8719 7168,M 8647 8731 7168,M 8414 8744 1076,M 8763 8764 14336]
private def c4_6 : List ZigzagEntry := [M 8758 8768 7168,M 8771 8777 14336,M 8697 8781 14336,M 8785 8786 13312,M 8789 8794 2360,M 8746 8802 7168,M 8803 8818 7168,M 8826 8828 3072,M 8828 8834 7168,M 8839 8840 10415,M 8813 8848 21169,M 8817 8852 7168,M 8823 8858 4096,M 8860 8866 1485,M 8870 8871 38393,M 8874 8875 15433,M 8862 8882 7168,M 8881 8887 19501,M 8873 8893 7168,M 8887 8897 12333,M 8891 8901 7168,M 8895 8905 35840,M 8909 8910 21504,M 8729 8939 7168,M 8739 8949 19690,M 8745 8955 14654,M 8753 8963 1592,M 8760 8970 7168,M 8763 8973 7168,M 8770 8980 8066,M 8774 8984 7168,M 8779 8989 14336,M 8990 8993 21504,M 8787 8997 7168,M 8952 9008 6721,M 8958 9014 7168,M 8964 9020 10704,M 8821 9031 7472,M 9023 9033 6650,M 9035 9041 10609,M 9045 9046 45441,M 8840 9050 3247,M 9022 9057 17126,M 9027 9062 7168,M 9030 9065 20829,M 9059 9069 9058,M 9074 9075 50176,M 9080 9081 70224,M 8874 9084 8624,M 8878 9088 7168,M 9071 9091 21504,M 9075 9095 7168,M 9093 9099 14336,M 9100 9103 50176,M 9098 9108 7168,M 9103 9113 28672,M 9113 9117 21504,M 9121 9122 46731,M 9125 9130 19892,M 9140 9141 7168,M 9130 9145 3216,M 9023 9149 6144,M 9027 9153 21504,M 9157 9158 9216,M 9036 9162 14336,M 9041 9167 3441,M 9045 9171 7168,M 9175 9176 12848,M 9059 9185 39003,M 9065 9191 14336,M 9185 9195 24667,M 9197 9199 36179,M 9198 9204 53283,M 9206 9209 7168,M 9195 9215 7168,M 9201 9221 28672,M 9205 9225 16028,M 9226 9229 78848,M 9223 9233 7168,M 9236 9237 7168,M 9231 9241 21504,M 9245 9246 7168,M 9184 9254 8102,M 9188 9258 7168,M 9192 9262 343,M 9197 9267 10185,M 9200 9270 14336,M 9205 9275 7168,M 9276 9279 14336,M 9213 9283 6197,M 9267 9287 3017,M 9220 9290 50176,M 9289 9295 7168,M 9297 9300 143360,M 9236 9306 21504,M 9301 9311 129024,M 9311 9315 121856,M 9318 9321 9139,M 9291 9326 14336,M 9324 9330 11041,M 9332 9335 21504,M 9331 9341 21504,M 9342 9345 28672,M 9315 9350 21504,M 9342 9357 21504,M 9360 9361 7168,M 9350 9365 14336,M 9365 9370 7168,M 8087 9374 85147,M 9377 9378 7168,M 9375 9383 21504,M 9379 9387 3072,M 9385 9392 13467,M 9399 9404 505,M 9418 9419 64302,M 9388 9424 7168,M 9422 9429 9166,M 9426 9454 7168,M 8195 9482 14336,M 9499 9514 1670,M 8247 9534 7168,M 9540 9541 32135,M 9541 9548 17799,M 9554 9555 5602,M 8311 9598 30720,M 8325 9612 8192,M 8333 9620 14336,M 8344 9631 7168]
private def c4_7 : List ZigzagEntry := [M 9515 9635 1017,M 8353 9640 15926,M 8358 9645 11295,M 8365 9652 14336,M 8369 9656 7168,M 9684 9685 4335,M 8415 9702 7168,M 8419 9706 7168,M 8430 9717 15066,M 8434 9721 7168,M 8439 9726 851,M 8443 9730 8842,M 9651 9735 2599,M 8450 9737 21504,M 9740 9741 7168,M 8460 9747 6770,M 9703 9759 4537,M 8483 9770 14336,M 8489 9776 7168,M 8496 9783 17515,M 9783 9789 7168,M 8508 9795 7168,M 9770 9805 7168,M 8525 9812 7168,M 9783 9818 3179,M 8535 9822 11416,M 8540 9827 7168,M 9796 9831 7168,M 9819 9839 7168,M 9822 9842 7168,M 9825 9845 14336,M 8560 9847 31621,M 9829 9849 6559,M 9844 9854 7168,M 9848 9858 7168,M 8576 9863 7168,M 8580 9867 1220,M 8584 9871 7168,M 9869 9876 28672,M 9878 9879 2310,M 8598 9885 4787,M 8609 9896 1024,M 9877 9905 15784,M 9894 9922 7168,M 8646 9933 2100,M 9946 9949 2753,M 9636 9966 7168,M 9647 9977 1068,M 9974 9980 15455,M 9982 9983 1119,M 9905 9989 8616,M 9931 10015 7168,M 10033 10035 4990,M 8762 10049 7168,M 10045 10055 31724,M 10058 10064 14336,M 10066 10067 34642,M 8784 10071 13040,M 8787 10074 3034,M 10026 10082 22124,M 10030 10086 7168,M 10091 10092 7168,M 10106 10107 58446,M 10101 10111 21504,M 10116 10117 28672,M 10122 10123 63415,M 10126 10127 49079,M 10101 10136 7168,M 10138 10140 3078,M 10134 10144 5835,M 8860 10147 7731,M 10149 10155 21504,M 10156 10159 6144,M 10127 10162 20407,M 10148 10168 7168,M 10171 10172 7168,M 10170 10176 14336,M 10177 10180 43008,M 10174 10184 2003,M 10187 10188 7168,M 10182 10192 43008,M 10192 10196 7168,M 10222 10224 2789,M 10026 10236 12615,M 10030 10240 21504,M 10035 10245 19860,M 10045 10255 7168,M 10050 10260 7168,M 10055 10265 21504,M 10060 10270 26900,M 10273 10275 2501,M 10276 10279 21504,M 10282 10283 2975,M 10090 10300 7168,M 10097 10307 7168,M 10310 10320 14336,M 10322 10328 3087,M 10332 10333 51664,M 10336 10337 8656,M 10311 10346 21504,M 9063 10350 7168,M 10321 10356 21504,M 10361 10362 7168,M 10360 10366 14336,M 10368 10371 28672,M 10356 10376 7168,M 10359 10379 7168,M 10378 10384 21504,M 10386 10389 7168,M 10384 10394 14336,M 9111 10398 7168,M 10193 10403 7168,M 10406 10407 7168,M 10410 10411 6518,M 10410 10415 7168,M 10296 10422 7168,M 9140 10427 1644,M 10417 10432 3710,M 10313 10439 64501,M 10442 10443 7168,M 9161 10448 2684,M 10449 10451 17916,M 10450 10456 16005,M 9173 10460 12715,M 10337 10463 1488,M 9181 10468 16511,M 10439 10474 14336,M 10444 10479 7168]
private def c4_8 : List ZigzagEntry := [M 10453 10488 7168,M 10485 10491 52568,M 10460 10495 5547,M 10372 10498 7168,M 9216 10503 25188,M 10486 10506 21504,M 10503 10509 6177,M 10387 10513 78430,M 10390 10516 7168,M 10395 10521 53491,M 10524 10527 186368,M 10530 10531 7168,M 10470 10540 1600,M 10474 10544 7168,M 9264 10551 265,M 10484 10554 14336,M 10557 10558 7168,M 10493 10563 104928,M 10567 10568 7168,M 10551 10571 144,M 10505 10575 35840,M 10560 10580 20542,M 10583 10586 160288,M 9304 10591 3107,M 10593 10596 7168,M 10600 10601 7168,M 10604 10605 13308,M 10575 10610 28672,M 10580 10615 6206,M 10584 10619 7168,M 10588 10623 7168,M 10621 10631 157696,M 10631 10635 150528,M 10626 10641 21504,M 10644 10647 14336,M 10651 10652 7168,M 10655 10656 28672,M 10660 10661 43008,M 10666 10667 7168,M 10664 10671 10240,M 10677 10678 7168,M 10686 10687 27240,M 10669 10697 28672,M 10672 10700 7168,M 10677 10705 7168,M 10686 10714 10648,M 10722 10723 3540,M 10726 10731 6958,M 10735 10750 7168,M 10756 10758 9127,M 9973 10765 7168,M 10768 10769 7168,M 10774 10777 7168,M 10699 10783 7168,M 10707 10791 7168,M 10722 10806 9773,M 10810 10811 1039,M 10026 10818 18177,M 10033 10825 58514,M 10036 10828 21504,M 10047 10839 18258,M 10760 10844 7168,M 10838 10848 13003,M 10060 10852 7168,M 10850 10856 21504,M 10069 10861 7168,M 10866 10867 1024,M 10822 10878 21504,M 10827 10883 14336,M 10833 10889 4826,M 10103 10895 14336,M 10106 10898 14336,M 10894 10904 1553,M 10851 10907 1024,M 10905 10911 7168,M 10908 10914 21504,M 10915 10918 7168,M 10891 10926 2346,M 10896 10931 7168,M 10900 10935 7168,M 10929 10939 6605,M 10907 10942 7168,M 10940 10946 26523,M 10157 10949 7168,M 10160 10952 7168,M 10955 10956 12288,M 10957 10960 9317,M 10946 10966 12187,M 10177 10969 35840,M 10973 10974 7168,M 10187 10979 7168,M 10191 10983 7168,M 10984 10988 21504,M 10782 10992 10550,M 10997 10998 3925,M 10808 11018 14336,M 10822 11032 14336,M 10827 11037 7915,M 10837 11047 14336,M 10840 11050 14336,M 11045 11055 2469,M 10849 11059 6523,M 10856 11066 14336,M 10276 11068 14336,M 11069 11072 28672,M 10866 11076 7168,M 10292 11084 11085,M 10297 11089 4826,M 10882 11092 16353,M 11105 11107 22052,M 11101 11111 6662,M 11103 11113 4218,M 10329 11121 13789,M 11124 11125 120980,M 10919 11129 14336,M 11103 11138 7168,M 11108 11143 43008,M 10937 11147 5183,M 11153 11154 71680,M 11154 11160 7168,M 10954 11164 14336,M 10958 11168 7168,M 10381 11173 14336,M 10386 11178 7168,M 11163 11183 7168,M 11177 11187 3556,M 10400 11192 50176,M 11192 11196 14336]
private def c4_9 : List ZigzagEntry := [M 11200 11201 21504,M 11084 11210 5939,M 10424 11216 21504,M 11098 11224 602,M 10436 11228 11661,M 11105 11231 11,M 11108 11234 17644,M 10449 11241 10240,M 10453 11245 86892,M 11124 11250 35840,M 11251 11254 78848,M 11136 11262 7168,M 11232 11267 21504,M 11238 11273 4096,M 11276 11278 21504,M 11277 11283 25357,M 11285 11288 7168,M 11272 11292 1754,M 10503 11295 7168,M 11280 11300 64512,M 11182 11308 52224,M 11302 11312 7168,M 11308 11318 164864,M 11322 11323 28672,M 11263 11333 7168,M 11267 11337 14336,M 11272 11342 5599,M 11278 11348 7168,M 11283 11353 18189,M 11355 11358 28672,M 11346 11366 13764,M 11367 11369 3160,M 11306 11376 7168,M 11379 11380 21504,M 11316 11386 14336,M 11321 11391 7168,M 11325 11395 57344,M 10610 11402 14336,M 11402 11408 7168,M 11410 11413 14336,M 11385 11420 100352,M 11389 11424 7168,M 10637 11429 7168,M 11435 11436 50176,M 11439 11440 7168,M 11443 11444 78848,M 11448 11449 7168,M 10991 11453 7168,M 11468 11489 2691,M 11034 11496 7168,M 11047 11509 7168,M 11053 11515 7168,M 11061 11523 7168,M 11066 11528 7168,M 11069 11531 7168,M 11073 11535 7168,M 11090 11552 7168,M 11098 11560 3841,M 11106 11568 68372,M 11108 11570 14336,M 11565 11575 25057,M 11118 11580 14336,M 11579 11585 7168,M 11128 11590 14336,M 11567 11602 20927,M 11600 11610 14336,M 11604 11614 11987,M 11613 11619 100352,M 11162 11624 7168,M 11609 11629 7168,M 11614 11634 4819,M 11618 11638 7168,M 11182 11644 7168,M 11641 11651 43008,M 11646 11656 28672,M 11660 11661 14336,M 11204 11666 8535,M 11211 11673 7168,M 11553 11679 5122,M 11228 11690 4034,M 11233 11695 1773,M 11236 11698 8192,M 11703 11705 7168,M 11248 11710 28672,M 11252 11714 7168,M 11260 11722 4989,M 11605 11731 28672,M 11609 11735 5336,M 11279 11741 125521,M 11621 11747 182584,M 11626 11752 50176,M 11739 11759 93184,M 11745 11765 43008,M 11771 11772 107520,M 11654 11780 7168,M 11659 11785 7168,M 11726 11796 2155,M 11338 11800 7168,M 11735 11805 1904,M 11742 11812 28672,M 11817 11820 7168,M 11366 11828 6596,M 11370 11832 50176,M 11770 11840 14336,M 11777 11847 7168,M 11842 11852 21504,M 11395 11857 21504,M 11829 11864 14336,M 11835 11870 14336,M 11875 11876 14336,M 11873 11883 14336,M 11854 11889 93184,M 11433 11895 7168,M 11439 11901 14336,M 11444 11906 71680,M 11906 11911 57344,M 11916 11917 21504,M 11917 11922 14336,M 11920 11935 26644,M 11924 11939 6144,M 11693 11945 7168,M 11697 11949 7168,M 11704 11956 7168,M 11710 11962 21504,M 11715 11967 14336,M 11970 11971 5140,M 11943 11978 7168,M 11732 11984 7168]
private def c4_10 : List ZigzagEntry := [M 11738 11990 18460,M 11993 11994 7168,M 11748 12000 64512,M 11969 12004 50176,M 11761 12013 216348,M 11767 12019 83014,M 12004 12024 43008,M 12029 12032 21504,M 12036 12037 7168,M 11975 12045 2500,M 11982 12052 7168,M 11987 12057 8192,M 11812 12064 21504,M 12002 12072 35840,M 12007 12077 7168,M 12014 12084 7168,M 12021 12091 4613,M 12027 12097 14336,M 12099 12102 71680,M 12106 12107 21504,M 12112 12115 8192,M 11870 12122 7168,M 11876 12128 7168,M 12125 12135 7168,M 11889 12141 7168,M 12132 12147 7168,M 12138 12153 71680,M 11906 12158 7168,M 11911 12163 50176,M 12053 12179 7168,M 12063 12189 28672,M 12070 12196 7168,M 12075 12201 6605,M 12205 12211 3520,M 12215 12218 93184,M 12099 12225 73995,M 12104 12230 14336,M 12109 12235 7168,M 12115 12241 4189,M 12119 12245 28672,M 12218 12253 14336,M 12225 12260 59659,M 12230 12265 7168,M 12144 12270 14336,M 12152 12278 21504,M 12268 12283 7168,M 12162 12288 28672,M 12292 12293 8532,M 12244 12300 7168,M 12250 12306 7168,M 12255 12311 21504,M 12316 12319 16651,M 12319 12323 9483,M 12270 12326 7168,M 12318 12333 7168,M 12281 12337 2222,M 12285 12341 14336,M 12288 12344 21504,M 12329 12350 7168,M 12334 12355 7168,M 12358 12359 7168,M 12342 12363 14336,M 12366 12367 28672,M 12365 12371 7168,M 12374 12375 7168]
private def s4 : List ZigzagEntry := (((c4_0 ++ c4_1) ++ (c4_2 ++ (c4_3 ++ c4_4))) ++ ((c4_5 ++ (c4_6 ++ c4_7)) ++ (c4_8 ++ (c4_9 ++ c4_10))))
private def c5_0 : List ZigzagEntry := [M 76 142 49399,M 196 241 21504,M 243 279 77824,M 313 318 21504,M 326 327 35394,M 326 341 55742,M 346 347 91637,M 351 352 86016,M 350 356 43008,M 360 361 80341,M 142 428 42231,M 483 484 7168,M 277 563 28672,M 591 592 43008,M 608 611 21504,M 619 623 7168,M 343 629 14336,M 347 633 34293,M 351 637 28672,M 355 641 20286,M 359 645 35840,M 648 649 7168,M 703 748 28672,M 591 811 48128,M 604 824 15289,M 613 833 28672,M 832 847 50176,M 852 853 14336,M 855 856 14336,M 855 861 7168,M 645 865 28672,M 868 869 14336,M 747 912 14336,M 904 940 35840,M 783 948 47590,M 935 963 121856,M 946 974 14336,M 813 978 7168,M 973 994 7168,M 977 998 7168,M 1009 1010 7168,M 1013 1014 21504,M 853 1018 7168,M 857 1022 28672,M 1025 1026 7168,M 865 1030 21504,M 869 1034 7168,M 945 1065 35840,M 1069 1070 28672,M 1064 1092 14336,M 1068 1096 35840,M 1109 1113 28672,M 1097 1118 7168,M 1009 1129 21504,M 1132 1133 7168,M 1137 1138 14336,M 1142 1143 21504,M 1027 1147 14336,M 1151 1152 51200,M 1161 1167 7168,M 1094 1178 7168,M 1104 1188 7168,M 1115 1199 14336,M 1182 1203 7168,M 1199 1214 7168,M 1134 1218 7168,M 1138 1222 7168,M 1216 1226 14336,M 1224 1230 7168,M 1150 1234 7168,M 1154 1238 7168,M 1240 1245 107520,M 1244 1249 21504,M 1252 1255 21504,M 1245 1260 71680,M 1249 1264 14336,M 1253 1268 21504,M 1257 1272 30650,M 1221 1277 3072,M 1278 1281 14336,M 1280 1286 7168,M 1284 1290 7168,M 1260 1295 43008,M 1264 1299 7168,M 1268 1303 14336,M 1272 1307 23482,M 1310 1311 21504,M 1312 1315 14336,M 1309 1319 14336,M 1288 1323 14336,M 1326 1327 7168,M 1332 1333 28672,M 1337 1338 43008,M 1336 1342 14336,M 1346 1347 42764,M 1341 1351 7168,M 1345 1355 7168,M 1349 1359 7168,M 1363 1364 7168,M 482 1483 59650,M 528 1529 14336,M 1564 1565 14336,M 1566 1594 6144,M 1619 1623 2763,M 1631 1632 7168,M 1635 1636 9604,M 641 1642 13118,M 648 1649 18730,M 1485 1705 19404,M 1560 1780 908,M 1592 1812 15090,M 824 1825 953,M 1825 1840 953,M 852 1853 29346,M 1856 1857 674,M 1644 1864 7168,M 1869 1870 12999,M 1908 1911 7168,M 1893 1929 21504,M 1908 1944 7168,M 1786 1951 1586,M 1942 1970 14336,M 1963 1984 7879,M 1977 1998 16256,M 2017 2018 7168,M 1861 2026 14336,M 1870 2035 5831,M 2055 2060 7168]
private def c5_1 : List ZigzagEntry := [M 1946 2066 5458,M 2059 2087 7168,M 2090 2111 7168,M 1135 2136 58047,M 2021 2141 7168,M 1152 2153 15360,M 2083 2167 7168,M 2118 2202 7168,M 2137 2221 24359,M 2153 2237 7168,M 1242 2243 7168,M 2247 2248 24576,M 1252 2253 7168,M 2261 2262 14336,M 2251 2266 28672,M 1275 2276 28672,M 1282 2283 2118,M 2262 2297 7168,M 2298 2302 6402,M 1326 2327 14336,M 1332 2333 115383,M 2337 2339 11771,M 1343 2344 23146,M 2343 2353 4933,M 1360 2361 14336,M 2383 2391 90459,M 2398 2404 76123,M 2418 2419 47932,M 2428 2436 128588,M 2443 2449 42572,M 2416 2461 7168,M 2436 2472 21504,M 2454 2490 21504,M 2460 2496 7168,M 2485 2513 21068,M 2499 2527 7168,M 2513 2534 13900,M 2534 2539 7800,M 2551 2552 14336,M 2566 2567 50176,M 1861 2576 14336,M 2583 2584 21504,M 2601 2608 21504,M 2457 2622 21504,M 2629 2630 615,M 2490 2655 7168,M 2499 2664 34500,M 2657 2685 21504,M 2536 2701 7168,M 2685 2706 7168,M 2563 2728 14336,M 2732 2735 14336,M 2579 2744 5668,M 2637 2757 7168,M 2657 2777 10159,M 2685 2805 7168,M 2815 2816 21504,M 2702 2822 7168,M 2134 2849 769,M 2858 2864 7168,M 2899 2900 22241,M 2833 2917 8265,M 2853 2937 7168,M 2868 2952 7168,M 2247 2962 14336,M 2255 2970 399,M 2963 2978 14336,M 2968 2983 7168,M 2988 2998 9794,M 3011 3012 14336,M 2988 3023 3437,M 3007 3042 11757,M 3052 3054 12621,M 3054 3060 7168,M 3068 3070 2305,M 3077 3078 7168,M 3109 3114 7168,M 2629 3124 4310,M 3147 3148 7168,M 3175 3176 8924,M 3190 3191 14336,M 2713 3208 7168,M 2731 3226 7168,M 3228 3231 324,M 2748 3243 14336,M 3268 3269 7168,M 3286 3292 2101,M 3192 3312 1970,M 3328 3343 1736,M 2858 3353 1024,M 3286 3370 7168,M 3310 3394 7168,M 3346 3430 7168,M 3438 3444 5437,M 3450 3451 43008,M 3451 3456 35840,M 3404 3460 799,M 2973 3468 12664,M 3459 3474 3586,M 2992 3487 2048,M 3448 3504 968,M 3026 3521 7168,M 3503 3538 7686,M 3049 3544 7168,M 3547 3549 11004,M 3547 3553 41642,M 3553 3563 7168,M 3558 3568 7168,M 3572 3573 2491,M 3582 3583 26294,M 3580 3587 21504,M 3585 3591 55895,M 3590 3596 4790,M 3595 3600 30254,M 3604 3607 15750,M 3586 3614 28672,M 3590 3618 7168,M 3594 3622 14336,M 3599 3627 14336,M 3604 3632 22138,M 3611 3639 559,M 3642 3647 29993,M 3653 3656 1658,M 3662 3663 964,M 3653 3668 7168,M 3677 3680 14336,M 3693 3694 4196,M 3615 3699 7168]
private def c5_2 : List ZigzagEntry := [M 3620 3704 21504,M 3625 3709 37736,M 3630 3714 20048,M 3637 3721 83972,M 3643 3727 7168,M 3731 3732 357,M 3653 3737 6534,M 3730 3745 8388,M 3676 3760 14336,M 3768 3769 3199,M 3780 3781 28672,M 3783 3788 7168,M 3786 3801 14336,M 3806 3807 88,M 3819 3822 5564,M 3804 3839 2048,M 3817 3852 7168,M 3823 3858 7705,M 3859 3865 7168,M 3872 3875 7168,M 3877 3883 26497,M 3888 3889 2048,M 3887 3897 14336,M 3696 3906 14336,M 3700 3910 14336,M 3914 3915 7168,M 3710 3920 16232,M 3715 3925 7168,M 3725 3935 14336,M 3918 3939 180,M 3735 3945 1456,M 3745 3955 1220,M 3761 3971 10242,M 3977 3983 6176,M 3776 3986 7168,M 3782 3992 27191,M 3992 3997 12855,M 3793 4003 7168,M 3996 4011 14336,M 3962 4018 726,M 3971 4027 3074,M 3979 4035 560,M 4043 4044 26631,M 3849 4059 7168,M 4034 4069 8283,M 4074 4077 3581,M 4081 4082 19472,M 3877 4087 2976,M 3884 4094 6069,M 4092 4102 7168,M 3901 4111 7168,M 4120 4121 3206,M 4120 4125 91640,M 4122 4137 21504,M 4126 4141 3756,M 4130 4145 3350,M 4148 4150 21504,M 4156 4162 939,M 4168 4169 16377,M 4138 4173 14336,M 4142 4177 14336,M 4148 4183 9263,M 4152 4187 19065,M 4188 4191 7168,M 4160 4195 14336,M 4165 4200 17264,M 4207 4208 41932,M 4194 4214 10384,M 4221 4222 972,M 4220 4230 1271,M 4237 4238 7168,M 4244 4245 1755,M 4185 4255 7168,M 4190 4260 7168,M 4195 4265 7168,M 4200 4270 11120,M 4273 4274 1613,M 4210 4280 7168,M 4213 4283 5526,M 4285 4286 5500,M 4285 4291 7168,M 4233 4303 7168,M 4313 4316 28672,M 4320 4321 7168,M 4320 4326 4961,M 4325 4335 14336,M 4332 4347 7168,M 4342 4357 7168,M 4387 4396 208932,M 4404 4411 137252,M 4417 4422 84992,M 1428 4431 7168,M 4388 4443 14336,M 4405 4460 14336,M 4425 4480 28672,M 1483 4486 45314,M 4452 4497 10240,M 4472 4517 30756,M 4481 4526 7168,M 4504 4540 14336,M 4524 4560 14336,M 4547 4575 7168,M 4561 4589 7168,M 4600 4601 7168,M 4605 4609 7168,M 1628 4631 12734,M 4635 4638 12072,M 1647 4650 14336,M 4662 4671 92216,M 4679 4686 52447,M 4699 4700 29348,M 4487 4707 13559,M 4724 4725 2475,M 4694 4739 28672,M 4700 4745 15012,M 4540 4760 7168,M 4740 4776 21504,M 4564 4784 283,M 4775 4803 7168,M 4787 4815 14336,M 4830 4831 845,M 4631 4851 936,M 4855 4858 7168,M 4724 4889 15790,M 4895 4901 7168,M 4889 4925 8622,M 4935 4940 21504,M 4787 4952 7168]
private def c5_3 : List ZigzagEntry := [M 4957 4963 11382,M 4804 4969 7168,M 4968 4989 4214,M 4855 5020 7490,M 5048 5049 50176,M 5049 5055 7168,M 2069 5072 7168,M 5083 5084 7168,M 5133 5134 1210,M 5159 5160 7168,M 5166 5187 3072,M 2220 5223 5016,M 2242 5245 28402,M 5246 5251 7168,M 5265 5269 950,M 5299 5300 786,M 2333 5336 18210,M 5342 5348 7168,M 5347 5357 7168,M 5377 5378 2559,M 5401 5407 15505,M 2418 5421 33812,M 5401 5446 23596,M 5414 5459 18670,M 5439 5475 7168,M 5455 5491 14336,M 2500 5503 1063,M 5533 5534 26926,M 5545 5548 1185,M 5569 5570 7960,M 2582 5585 26314,M 5439 5604 14336,M 5454 5619 51521,M 5604 5640 7168,M 5649 5650 21504,M 5495 5660 1824,M 5671 5672 14336,M 5678 5683 5062,M 5677 5698 7168,M 5717 5732 4096,M 5748 5749 2515,M 5048 5763 7168,M 5651 5771 7168,M 5764 5792 14336,M 5785 5813 726,M 5862 5863 5138,M 5869 5872 8547,M 5881 5882 1032,M 5936 5937 1250,M 5952 5953 11040,M 2955 5958 35840,M 5959 5964 14336,M 5284 5999 994,M 6009 6012 4511,M 6035 6041 7168,M 6044 6047 13659,M 3049 6052 7168,M 6053 6059 1149,M 6063 6066 21504,M 6063 6073 7168,M 6067 6077 10520,M 6077 6081 3141,M 6109 6110 7352,M 5623 6118 1377,M 6145 6146 3807,M 6165 6166 20997,M 6167 6173 5398,M 3193 6196 788,M 5750 6245 7168,M 6264 6265 7168,M 6286 6292 7168,M 6347 6348 3522,M 6363 6364 12957,M 6248 6368 2514,M 6311 6395 4096,M 6440 6446 7168,M 6448 6451 14336,M 6454 6455 7168,M 6482 6485 905,M 6495 6501 3889,M 6504 6507 14336,M 6487 6522 7168,M 6532 6533 14336,M 6531 6537 3397,M 6539 6542 21264,M 6546 6549 628,M 6536 6556 13027,M 6558 6561 21504,M 6555 6565 7168,M 6558 6568 7168,M 6569 6572 16150,M 6572 6576 7168,M 3578 6581 167337,M 3582 6585 36636,M 6589 6590 37806,M 6594 6595 21504,M 6595 6600 14336,M 3609 6612 7168,M 6590 6618 23470,M 6622 6623 24350,M 6628 6629 1744,M 6644 6649 1555,M 3676 6679 14336,M 6363 6693 14336,M 6368 6698 1834,M 6618 6702 7168,M 6746 6747 7168,M 6756 6766 7168,M 6692 6776 18957,M 6778 6781 28672,M 6784 6789 571,M 6817 6818 14336,M 6816 6826 1403,M 6825 6831 7168,M 6834 6837 14336,M 6815 6850 7168,M 6862 6863 14336,M 6832 6867 1370,M 6868 6871 7168,M 3874 6877 1250,M 6860 6880 7168,M 6866 6886 14336,M 6870 6890 14336,M 6886 6896 7168,M 6890 6900 7168,M 3901 6904 14336,M 6699 6909 14336,M 6704 6914 2121]
private def c5_4 : List ZigzagEntry := [M 6727 6937 7168,M 6746 6956 13795,M 6759 6969 7168,M 6770 6980 9740,M 6980 6986 4175,M 6989 6990 1947,M 6784 6994 910,M 7024 7026 1363,M 7034 7036 7168,M 7043 7044 43008,M 7044 7047 14336,M 7022 7057 14191,M 7026 7061 15699,M 6856 7066 12890,M 7069 7075 14336,M 7078 7081 7168,M 6877 7087 6322,M 7086 7089 3824,M 7089 7095 13027,M 7080 7100 14336,M 6895 7105 1309,M 7098 7108 14336,M 7111 7112 7168,M 7115 7116 7168,M 7120 7121 55494,M 7121 7126 26822,M 7010 7136 7168,M 7130 7145 1787,M 7024 7150 7168,M 7028 7154 7168,M 7035 7161 7168,M 7043 7169 7168,M 7170 7173 14336,M 4180 7183 145,M 7059 7185 10925,M 7065 7191 74,M 7187 7197 6858,M 7195 7201 22855,M 7204 7207 7168,M 7085 7211 15530,M 7212 7215 13463,M 7199 7219 23821,M 7098 7224 38902,M 7225 7228 21504,M 7223 7233 15880,M 7227 7237 21504,M 7115 7241 23893,M 7179 7249 7168,M 7188 7258 7168,M 7197 7267 7168,M 7202 7272 35840,M 7206 7276 7168,M 7211 7281 14336,M 7266 7286 14336,M 7271 7291 7168,M 7226 7296 10812,M 7292 7302 14336,M 7296 7306 5624,M 7240 7310 5984,M 4312 7315 25049,M 7316 7319 10713,M 7288 7323 7168,M 4325 7328 1081,M 7329 7330 4851,M 7302 7337 7168,M 7331 7341 7168,M 7343 7344 1133,M 7340 7355 5506,M 7346 7361 14763,M 4362 7365 7168,M 7371 7372 43008,M 7379 7380 71680,M 7375 7384 43008,M 7379 7388 35840,M 7385 7393 7168,M 7392 7399 192061,M 7401 7402 7168,M 7407 7408 35840,M 7408 7413 28672,M 7417 7420 21504,M 7381 7426 28672,M 7385 7430 136192,M 7389 7434 35840,M 7437 7438 14336,M 7434 7442 14336,M 7401 7446 78552,M 7444 7450 7168,M 7409 7454 22011,M 7456 7457 7957,M 7416 7461 48128,M 7421 7466 14336,M 7471 7472 55410,M 7443 7479 16270,M 7481 7482 28672,M 7481 7487 7168,M 7458 7494 14336,M 7499 7502 5951,M 7507 7508 7168,M 7484 7512 7168,M 7489 7517 7168,M 7494 7522 7168,M 7499 7527 5774,M 7505 7533 7168,M 7537 7542 14336,M 7529 7550 1024,M 7544 7559 7168,M 7553 7568 20240,M 7575 7581 7168,M 7589 7590 7168,M 7429 7594 28672,M 7433 7598 21504,M 7594 7602 21504,M 7441 7606 28672,M 7446 7611 38912,M 7451 7616 43008,M 7616 7621 7168,M 7462 7627 21504,M 7468 7633 28672,M 7601 7637 86999,M 7476 7641 50176,M 7610 7646 4965,M 7486 7651 43773,M 7490 7655 7168,M 7497 7662 10242,M 7628 7664 3533,M 7672 7673 7168,M 7649 7677 7168,M 7676 7682 7168]
private def c5_5 : List ZigzagEntry := [M 7669 7697 50825,M 7702 7703 143,M 7704 7709 9139,M 7553 7718 17648,M 7711 7726 7168,M 7572 7737 50034,M 7743 7749 1071,M 7589 7754 7168,M 7757 7764 28672,M 7648 7768 7168,M 7772 7777 7168,M 7784 7787 1024,M 7766 7794 21504,M 7773 7801 10495,M 7800 7805 2981,M 7784 7812 7168,M 7820 7821 14336,M 7831 7832 891,M 7833 7848 4096,M 7737 7857 20640,M 7853 7863 13072,M 7865 7871 3103,M 7878 7879 7168,M 7807 7891 811,M 7904 7905 7168,M 7839 7923 3354,M 7856 7940 14336,M 7865 7949 7168,M 7960 7961 51338,M 7962 7967 21504,M 7979 7980 784,M 7986 7987 1151,M 7992 7994 12626,M 8004 8005 14336,M 8005 8011 7168,M 7984 8019 1180,M 7994 8029 5077,M 8003 8038 2419,M 8036 8042 21504,M 8012 8047 7168,M 8052 8055 25260,M 8039 8059 4204,M 8043 8063 768,M 8065 8068 7168,M 8064 8074 7168,M 8081 8082 7168,M 8088 8089 28672,M 7598 8093 14336,M 8089 8097 21504,M 7606 8101 21504,M 8105 8106 14336,M 7616 8111 28672,M 8111 8116 14336,M 7628 8123 2611,M 8097 8133 14336,M 7642 8137 10845,M 8141 8142 14336,M 8146 8147 19046,M 7662 8157 2810,M 8168 8169 43991,M 8175 8176 10853,M 8196 8197 7168,M 7734 8229 12784,M 7742 8237 5353,M 7756 8251 126871,M 7760 8255 35429,M 8253 8260 11467,M 8257 8264 13312,M 7773 8268 7168,M 8156 8276 641,M 8259 8287 51728,M 8290 8291 812,M 8176 8296 3685,M 8315 8316 7168,M 8328 8331 1885,M 8325 8340 7168,M 8351 8352 13472,M 8357 8363 7168,M 8365 8368 14336,M 8288 8372 8720,M 8304 8388 2059,M 8313 8397 13552,M 8415 8417 5120,M 8430 8432 7168,M 8354 8438 2886,M 8440 8442 5509,M 7953 8448 9812,M 8450 8453 14336,M 7962 8457 19945,M 8457 8462 7168,M 8411 8467 4096,M 7977 8472 4852,M 7981 8476 7168,M 7996 8491 4461,M 8499 8500 17256,M 8012 8507 7168,M 8016 8511 1162,M 8486 8521 14336,M 8490 8525 14336,M 8519 8529 2702,M 8540 8541 73247,M 8541 8544 44575,M 8053 8548 7862,M 8534 8554 7168,M 8067 8562 25687,M 8561 8564 21157,M 8559 8569 7168,M 8570 8573 14336,M 8573 8577 7168,M 8581 8582 35840,M 8583 8590 28672,M 8587 8594 21504,M 8600 8605 7168,M 8590 8618 21504,M 8596 8624 21504,M 8607 8635 17773,M 8614 8642 21504,M 8647 8652 7168,M 8334 8664 14336,M 8350 8680 7168,M 8684 8687 2784,M 8687 8693 7168,M 8368 8698 7168,M 8619 8703 5791,M 8642 8726 4772,M 8403 8733 2995,M 8748 8749 28672,M 8681 8765 7168]
private def c5_6 : List ZigzagEntry := [M 8688 8772 8192,M 8772 8778 2886,M 8779 8782 7168,M 8460 8790 1166,M 8739 8795 16541,M 8748 8804 7168,M 8819 8820 15011,M 8829 8830 7168,M 8835 8836 24751,M 8809 8844 7168,M 8814 8849 7168,M 8819 8854 7168,M 8824 8859 8152,M 8861 8867 7168,M 8837 8872 8192,M 8876 8877 12309,M 8864 8884 7168,M 8868 8888 14336,M 8891 8894 64512,M 8888 8898 7168,M 8892 8902 7168,M 8903 8907 7168,M 8701 8911 7168,M 8737 8947 4765,M 8741 8951 17307,M 8746 8956 15517,M 8756 8966 9110,M 8761 8971 7168,M 8764 8974 7168,M 8771 8981 7168,M 8980 8986 898,M 8780 8990 28672,M 8993 8994 7168,M 8789 8999 7168,M 8953 9009 7168,M 8805 9015 7168,M 9013 9028 3772,M 8976 9032 20054,M 8978 9034 18341,M 9036 9042 7168,M 9044 9047 14158,M 9049 9050 3921,M 9023 9058 14336,M 8853 9063 9198,M 9031 9066 5920,M 9035 9070 13682,M 9071 9077 7168,M 9047 9082 6990,M 9081 9084 63056,M 8879 9089 4294,M 9072 9092 7168,M 9090 9096 7168,M 9100 9101 21504,M 9103 9104 14336,M 9099 9109 7168,M 9104 9114 7168,M 9117 9118 14336,M 9123 9124 7168,M 9132 9133 16057,M 9127 9142 32395,M 9131 9146 21504,M 9134 9149 1024,M 9139 9154 7168,M 9034 9160 11173,M 9037 9163 7168,M 9162 9168 7168,M 9046 9172 27184,M 9142 9177 14336,M 9152 9187 3078,M 9157 9192 7511,M 9186 9196 1343,M 9075 9201 35840,M 9199 9205 30364,M 9207 9210 28672,M 9197 9217 7168,M 9216 9222 11765,M 9219 9225 1024,M 9229 9230 7168,M 9224 9234 7168,M 9228 9238 6767,M 9239 9243 35840,M 9177 9247 7168,M 9185 9255 7168,M 9189 9259 2505,M 9193 9263 12970,M 9198 9268 21504,M 9270 9271 7168,M 9206 9276 28672,M 9210 9280 14336,M 9214 9284 11319,M 9284 9287 4151,M 9221 9291 21504,M 9296 9297 243712,M 9300 9301 136192,M 9297 9307 64512,M 9242 9312 7168,M 9315 9316 93184,M 9319 9322 14336,M 9321 9327 1971,M 9325 9331 35840,M 9335 9336 14336,M 9307 9342 57344,M 9336 9346 7168,M 9316 9351 86016,M 9343 9358 368,M 9347 9362 7168,M 9351 9366 78848,M 9366 9371 71680,M 9374 9375 70811,M 8092 9379 10240,M 9383 9384 14336,M 8101 9388 14336,M 8108 9395 3886,M 8121 9408 7168,M 9419 9420 42798,M 9419 9426 14336,M 9404 9440 505,M 8168 9455 7168,M 9482 9483 7168,M 8228 9515 2789,M 8251 9538 53639,M 9541 9542 7168,M 9429 9549 6958,M 8287 9574 7168,M 8313 9600 7168,M 8328 9615 2211,M 8334 9621 7168,M 8346 9633 36952]
private def c5_7 : List ZigzagEntry := [M 8349 9636 14336,M 8354 9641 11450,M 8359 9646 7168,M 9647 9653 7168,M 8371 9658 7168,M 8409 9696 7168,M 8416 9703 10961,M 8426 9713 24508,M 8431 9718 7168,M 8435 9722 724,M 8440 9727 17810,M 8444 9731 7168,M 9733 9735 329,M 8451 9738 5345,M 8455 9742 28672,M 9743 9748 7168,M 8473 9760 7168,M 8484 9771 21504,M 8490 9777 7168,M 8497 9784 16459,M 9784 9790 7168,M 9793 9796 21504,M 9771 9806 14336,M 9780 9815 4119,M 8532 9819 33717,M 9787 9822 2920,M 8541 9828 21504,M 8545 9832 7168,M 9820 9840 1145,M 8556 9843 6144,M 8559 9846 11452,M 9841 9847 18555,M 9847 9850 43008,M 9845 9855 7168,M 8572 9859 7168,M 9860 9864 14336,M 8581 9868 43008,M 8585 9872 12292,M 9870 9877 35169,M 9874 9881 14336,M 8600 9887 5598,M 8614 9901 14336,M 9878 9906 2739,M 9901 9929 7168,M 8647 9934 1024,M 9951 9952 7168,M 8681 9968 7168,M 9967 9977 8266,M 9975 9981 11173,M 8697 9984 14336,M 9989 9995 1448,M 9932 10016 7168,M 10035 10036 43008,M 10050 10051 35840,M 10057 10059 14336,M 9981 10065 6521,M 9984 10068 7168,M 10070 10071 8464,M 8789 10076 5832,M 8796 10083 936,M 8801 10088 4537,M 9766 10096 7872,M 8821 10108 8523,M 8825 10112 3639,M 10113 10119 19649,M 8837 10124 7168,M 9802 10132 3868,M 10103 10138 17234,M 10106 10141 7168,M 8858 10145 525,M 10148 10150 41984,M 10150 10156 13312,M 10157 10160 14336,M 8876 10163 14336,M 10149 10169 7168,M 10167 10173 5939,M 10177 10178 64512,M 10178 10181 57344,M 10175 10185 7168,M 10179 10189 405,M 8906 10193 14336,M 8910 10197 14336,M 10023 10233 4528,M 8951 10238 2971,M 10032 10242 19205,M 10036 10246 14336,M 10047 10257 29422,M 10051 10261 7168,M 10057 10267 7168,M 10270 10271 7168,M 10066 10276 50176,M 8993 10280 7168,M 10077 10287 851,M 10245 10301 12692,M 9025 10312 5220,M 10311 10321 28672,M 10323 10329 28125,M 10331 10334 7168,M 10132 10342 1721,M 10138 10348 6988,M 10316 10351 57344,M 10322 10357 5568,M 9076 10363 7168,M 10367 10368 50176,M 10162 10372 21504,M 10167 10377 1195,M 10360 10380 35840,M 10365 10385 67827,M 10387 10390 150528,M 10385 10395 60659,M 10390 10400 136192,M 10400 10404 43008,M 9121 10408 37299,M 9125 10412 10878,M 9131 10418 9666,M 10297 10423 5097,M 10301 10427 5524,M 10419 10434 2410,M 10314 10440 50176,M 9157 10444 14336,M 10445 10448 14894,M 10326 10452 7168,M 10451 10457 10748,M 10335 10461 7168,M 10429 10464 7168,M 10436 10471 20039,M 10440 10475 14336,M 10445 10480 23605]
private def c5_8 : List ZigzagEntry := [M 10454 10489 3242,M 10457 10492 3580,M 10492 10495 1621,M 9212 10499 19456,M 10483 10503 2493,M 10381 10507 119744,M 10504 10510 7168,M 10507 10513 109105,M 10514 10517 64512,M 10513 10523 28672,M 10527 10528 129024,M 10528 10532 121856,M 9254 10541 5387,M 10475 10545 7168,M 10481 10551 7047,M 10485 10555 7168,M 10490 10560 27710,M 10563 10564 35840,M 10499 10569 7168,M 10552 10572 7168,M 10506 10576 7168,M 10561 10581 39901,M 10586 10587 43008,M 10581 10591 32733,M 10527 10597 50176,M 10532 10602 43008,M 9319 10606 7168,M 9324 10611 14336,M 10610 10616 7168,M 9333 10620 7168,M 10591 10626 28672,M 10597 10632 43008,M 10632 10636 28672,M 10628 10643 14336,M 10647 10648 7168,M 10638 10653 7168,M 10656 10657 7168,M 10662 10663 63138,M 10661 10668 35840,M 10665 10672 14336,M 10676 10681 21504,M 10687 10690 5736,M 10670 10698 48802,M 10673 10701 21504,M 10679 10707 17334,M 10687 10715 14336,M 10724 10725 28882,M 10730 10731 210,M 9960 10752 1916,M 10758 10759 1959,M 10756 10766 4903,M 10766 10772 7168,M 10696 10780 21504,M 10701 10785 14336,M 10709 10793 7168,M 10724 10808 20270,M 10728 10812 4886,M 10735 10819 8192,M 10741 10825 3952,M 10043 10835 8280,M 10048 10840 21504,M 10836 10846 6698,M 10057 10849 10992,M 10061 10853 21504,M 10066 10858 7168,M 10070 10862 7168,M 10865 10870 15728,M 10823 10879 7168,M 10828 10884 7168,M 10100 10892 14336,M 10104 10896 14336,M 10107 10899 44110,M 10901 10904 3175,M 10905 10907 2048,M 10906 10912 12212,M 10909 10915 14336,M 10127 10919 21504,M 10892 10927 7168,M 10897 10932 7168,M 10901 10936 7168,M 10148 10940 6189,M 10151 10943 21504,M 10912 10947 5044,M 10158 10950 46593,M 10950 10953 43008,M 10165 10957 2343,M 10941 10961 7168,M 10960 10966 2149,M 10950 10970 14336,M 10966 10976 7168,M 10970 10980 7168,M 10192 10984 28672,M 10197 10989 7168,M 10992 10993 3382,M 10804 11014 7168,M 10809 11019 7168,M 10825 11035 21504,M 10828 11038 7168,M 10838 11048 14052,M 10842 11052 15362,M 10264 11056 2528,M 10850 11060 14336,M 10857 11067 5917,M 10859 11069 43008,M 11072 11073 14336,M 10868 11078 7168,M 10874 11084 2022,M 11033 11089 2342,M 10883 11093 7168,M 11108 11109 63410,M 10902 11112 408,M 11115 11117 7168,M 11115 11121 10216,M 10916 11126 13312,M 10341 11133 7168,M 11105 11140 7168,M 10934 11144 29774,M 11112 11147 1985,M 11150 11156 21504,M 11126 11161 6144,M 10955 11165 14336,M 11150 11170 7168,M 11173 11174 7168,M 11179 11180 78848,M 11164 11184 7168,M 11179 11189 14336,M 11192 11193 28672,M 11193 11197 21504]
private def c5_9 : List ZigzagEntry := [M 11202 11203 7168,M 11211 11212 1024,M 11091 11217 7168,M 10433 11225 5375,M 11102 11228 10631,M 10440 11232 28672,M 11109 11235 21504,M 11116 11242 7168,M 11121 11247 9668,M 11125 11251 6292,M 11129 11255 7168,M 11137 11263 16558,M 10477 11269 14336,M 11264 11274 14336,M 11279 11280 71680,M 11278 11284 7168,M 11286 11289 50176,M 11291 11292 1024,M 11276 11296 7168,M 11282 11302 14336,M 11305 11308 155648,M 10521 11313 46323,M 11309 11319 21504,M 11320 11324 7168,M 11264 11334 14336,M 11268 11338 14336,M 11334 11344 7168,M 11279 11349 14336,M 11285 11355 35840,M 11358 11359 21504,M 11347 11367 10328,M 11300 11370 57344,M 11307 11377 4096,M 11313 11383 39155,M 11385 11388 14336,M 11322 11392 14336,M 11396 11397 8192,M 11369 11404 21504,M 11403 11409 7168,M 10622 11414 28672,M 11386 11421 7168,M 11415 11425 7168,M 11395 11430 28672,M 10645 11437 198,M 11426 11441 4253,M 11430 11445 21504,M 10658 11450 43008,M 10997 11459 7168,M 11028 11490 1819,M 11035 11497 14336,M 11048 11510 2615,M 11056 11518 2528,M 11062 11524 5396,M 11067 11529 1246,M 11070 11532 7168,M 11074 11536 7168,M 11091 11553 12290,M 11102 11564 21981,M 11107 11569 5355,M 11570 11571 7168,M 11115 11577 65560,M 11580 11581 7168,M 11124 11586 14336,M 11590 11591 7168,M 11568 11603 35840,M 11150 11612 33032,M 11153 11615 14336,M 11618 11620 2010,M 11622 11625 64512,M 11610 11630 7168,M 11632 11634 2349,M 11619 11639 43008,M 11642 11645 43008,M 11642 11652 21504,M 11196 11658 7168,M 11200 11662 23529,M 11663 11668 9193,M 11213 11675 7168,M 11218 11680 7168,M 11565 11691 30827,M 11234 11696 10476,M 11575 11701 17889,M 11244 11706 50176,M 11709 11711 1048,M 11253 11715 21504,M 11691 11726 9323,M 11270 11732 35840,M 11700 11735 788,M 11616 11742 35840,M 11747 11748 295475,M 11291 11753 7168,M 11741 11761 223516,M 11767 11768 157696,M 11649 11775 28672,M 11655 11781 14336,M 11782 11786 93184,M 11336 11798 1957,M 11731 11801 21504,M 11738 11808 7740,M 11809 11815 7168,M 11359 11821 14336,M 11808 11828 572,M 11765 11835 28672,M 11821 11841 7168,M 11838 11848 229376,M 11784 11854 100352,M 11396 11858 7168,M 11403 11865 7168,M 11837 11872 43008,M 11415 11877 7168,M 11882 11885 14336,M 11855 11890 7168,M 11435 11897 7168,M 11901 11902 7168,M 11445 11907 14336,M 11450 11912 14336,M 11918 11919 5594,M 11918 11923 34816,M 11921 11936 7168,M 11925 11940 15787,M 11694 11946 7168,M 11950 11951 7168,M 11706 11958 7168,M 11957 11963 7168,M 11967 11968 7168,M 11938 11973 7168,M 11729 11981 21504,M 11950 11985 18105]
private def c5_10 : List ZigzagEntry := [M 11739 11991 35840,M 11990 11996 4124,M 11966 12001 7168,M 12005 12006 7168,M 12013 12014 14336,M 11768 12020 35840,M 11775 12027 21504,M 12023 12033 14336,M 11786 12038 14336,M 11977 12047 577,M 11801 12053 14336,M 11990 12060 7168,M 11997 12067 7168,M 12072 12073 28672,M 12011 12081 78848,M 11835 12087 7168,M 11840 12092 7168,M 12029 12099 47174,M 12100 12103 86016,M 11856 12108 14336,M 11864 12116 7168,M 12089 12124 93184,M 12094 12129 7168,M 12127 12137 7168,M 12107 12142 7168,M 12134 12149 78848,M 12153 12154 57344,M 11907 12159 7168,M 11912 12164 7168,M 12054 12180 7168,M 12064 12190 14336,M 12195 12198 7168,M 12081 12207 71680,M 12193 12213 7168,M 12218 12219 71680,M 12100 12226 129024,M 12106 12232 35840,M 12110 12236 8192,M 12207 12242 64512,M 12242 12248 43008,M 12219 12254 43008,M 12226 12261 121856,M 12232 12267 28672,M 12258 12273 21504,M 12153 12279 7168,M 12280 12284 28672,M 12163 12289 43008,M 12293 12296 1364,M 12245 12301 21504,M 12301 12307 14336,M 12258 12314 7168,M 12264 12320 7168,M 12322 12323 4853,M 12273 12329 14336,M 12278 12334 14336,M 12323 12338 7168,M 12286 12342 7168,M 12289 12345 7168,M 12331 12352 7168,M 12335 12356 7168,M 12339 12360 7168,M 12343 12364 14336,M 12367 12368 21504,M 12366 12372 14336]
private def s5 : List ZigzagEntry := (((c5_0 ++ c5_1) ++ (c5_2 ++ (c5_3 ++ c5_4))) ++ ((c5_5 ++ (c5_6 ++ c5_7)) ++ (c5_8 ++ (c5_9 ++ c5_10))))
private def c6_0 : List ZigzagEntry := [B 0 12089 154537,B 27 11305 191488,B 52 11151 117794,B 80 11105 78831,B 177 10485 109912,B 209 10326 133573,B 234 10309 56494,B 311 10114 33716,B 371 10066 113490,B 395 10044 54466,B 445 10026 66329,B 827 9198 73888,B 859 9039 28672,B 884 9022 53911,B 961 8827 14336,B 1021 8779 79326,B 1045 8757 38886,B 1095 8739 53211,B 1333 8531 45717,B 1364 8484 38542,B 1421 8431 14336,B 1464 8413 35630,B 1614 8357 40224,B 1659 8334 43008,B 1689 8323 993,B 3185 7294 155276,B 3210 7072 50176,B 3238 7025 35840,B 3312 6860 35840,B 3340 6814 14242,B 3400 6761 28672,B 3440 6743 22528,B 3699 6529 35031,B 3778 6438 20016,B 4903 6043 54056,B 4931 5992 11886,B 5188 5862 22528,B 5775 5717 11264,A 2275 12110 22528,A 2287 11952 22528,A 2315 11446 7168,A 2325 11298 11648,A 2337 11213 8578,A 2362 10957 21310,A 2374 10875 22616,A 2400 10742 22528,A 2423 10686 45056,A 2535 9367 11264,A 2545 9219 22528,A 2557 9134 22528,A 2582 8878 14336,A 2594 8796 22440,A 2620 8663 22528,A 2643 8607 45056,A 2744 8081 28672,A 2754 7996 45056,A 2780 7863 22528,A 2794 7820 65674,A 2827 7760 49765,A 2906 7548 22528,A 2931 7490 34225,A 3011 7418 56320,A 3044 7390 123904,A 3538 4328 42214,A 3548 4207 84597,A 3562 4120 112640,A 3587 3832 84543,A 3599 3782 63031,A 3623 3651 45056,A 3648 3593 64512,A 3747 3053 77336,A 3759 2968 22528,A 3783 2851 64614,A 3927 2499 103599,A 4468 1282 59462,A 4482 1239 202440,A 4616 857 71680,A 5112 346 134645,P 544 6028 11843 571,P 597 5629 12166 1979,P 645 5465 12169 758,P 674 5583 11686 748,P 680 5582 11672 694,P 691 5418 12170 4647,P 710 5423 12076 2710,P 716 5582 11546 1129,P 722 5568 11547 2592,P 745 5504 11607 781,P 766 5532 11516 4556,P 778 5461 11687 4283,P 879 4911 12170 2521,P 955 4823 11773 374,P 968 4702 12185 375,P 991 4850 11608 2369,P 1003 4838 11572 3813,P 1010 4746 11797 694,P 1056 4845 11479 3407,P 1141 4569 12056 3606,P 1149 4562 12049 3555,P 1182 4482 12205 2368,P 1193 4482 12175 4800,P 1212 4614 11628 2460,P 1233 4518 11807 2254,P 1255 4648 11484 619,P 1306 4565 11541 1326,P 1383 4423 12085 449,P 1441 4625 11017 1663,P 1558 4427 11702 2169,P 1701 4625 10695 2412,P 1890 3122 12168 2039,P 1945 2666 12056 3562,P 1978 2835 11365 2213,P 2007 2495 12049 1702,P 2035 2561 11734 1507,P 2046 2581 11669 2046,P 2070 2559 11611 3850,P 2079 2550 11582 2135,P 2094 2459 11791 490,P 2114 2580 11484 2001,P 2138 2416 11941 694,P 2220 1990 12015 944,P 2236 2029 11919 961,P 2278 2071 11371 1076,P 2350 2025 11175 1247,P 2484 1615 12079 1582,P 2506 1594 11986 1024,P 2613 1915 10489 2100,P 2977 1640 10754 649]
private def c6_1 : List ZigzagEntry := [P 647 6033 11001 709,P 694 6022 10795 1547,P 761 5849 10814 1800,P 779 5572 11462 1240,P 795 5542 11471 3518,P 802 5549 11462 5001,P 815 5558 11454 2995,P 980 5305 10797 509,P 1088 4833 11463 1116,P 1144 5184 10353 4279,P 1155 5096 10466 1514,P 1158 5116 10430 1441,P 1196 5037 10408 693,P 1202 4997 10430 1339,P 1215 5296 9956 1507,P 1219 5146 10098 5112,P 1224 5031 10290 5350,P 1230 5029 10286 2538,P 1237 5011 10290 5116,P 1251 5123 10052 4143,P 1262 4999 10249 2924,P 1269 5029 10225 546,P 1312 4630 11454 2099,P 1376 4866 10340 1592,P 1388 4872 10288 1839,P 1401 4847 10290 7168,P 1429 4832 10249 1939,P 1470 4618 11000 1933,P 1501 4873 10093 2200,P 1509 4860 10084 929,P 1524 4801 10143 570,P 1544 4863 10019 1099,P 1573 4624 10796 1428,P 1629 4835 9956 3214,P 1717 4708 10237 1024,P 1912 4236 10083 210,P 1988 3355 10469 950,P 2008 3039 10999 1288,P 2032 3449 10128 4418,P 2045 3040 10796 850,P 2056 3030 10792 1024,P 2070 3238 10340 1280,P 2088 3036 10708 2196,P 2111 3029 10690 1432,P 2128 2746 11012 1185,P 2146 2572 11460 1361,P 2165 2711 11002 4384,P 2241 2306 11469 2428,P 2357 3236 9054 4509,P 2493 2330 10247 3023,P 2514 2131 10420 935,P 2610 2015 10262 1870,P 2706 2225 9804 3241,P 2720 2204 9772 6140,P 2778 2120 9732 1255,P 2863 2280 9533 2096,P 2982 2000 9648 5106,P 3313 3209 7280 343,P 718 7033 9496 5598,P 728 6511 9927 3803,P 757 6512 9897 1818,P 773 6239 10209 724,P 794 6203 10217 1809,P 803 6206 10210 2507,P 818 6183 10226 2843,P 978 6438 8788 7168,P 1002 7065 8194 7168,P 1009 6499 8650 1613,P 1037 6359 8734 2044,P 1043 6238 8940 1024,P 1052 6352 8724 5919,P 1061 6225 8927 3307,P 1080 6230 8917 3888,P 1085 6191 8943 518,P 1090 6184 8944 1951,P 1102 6170 8960 1781,P 1178 5352 10007 1849,P 1227 5312 9924 3186,P 1253 5325 9891 2462,P 1305 5016 10204 1307,P 1362 5229 9745 2824,P 1411 5337 9568 3087,P 1429 5206 9623 3403,P 1445 5138 9673 4449,P 1476 4846 10202 2896,P 1506 5284 9501 1810,P 1514 5257 9512 1900,P 1534 5229 9500 1075,P 1542 5199 9514 868,P 1565 4852 10004 5385,P 1593 4822 10010 1821,P 1615 5132 9522 1220,P 1640 5027 9594 861,P 1664 5003 9589 4663,P 1688 4822 9918 3959,P 1711 4842 9895 2105,P 1750 4788 9927 2551,P 1795 4698 10203 1950,P 2017 3509 10216 703,P 2057 3526 9998 2584,P 2077 3561 9916 3186,P 2086 3519 9924 7168,P 2095 3514 9919 4278,P 2108 3540 9890 2537,P 2124 3508 9896 2352,P 2141 3224 10212 2938,P 2154 3330 10003 1655,P 2174 3199 10210 1813,P 2218 3890 8945 1600,P 2294 3496 8943 2646,P 2468 3177 8940 4388,P 2541 3067 8732 3483,P 2702 2357 9691 1227,P 2725 2228 9746 714,P 2778 2326 9568 2885,P 2893 2227 9514 957,P 3024 1999 9597 3132,P 3248 3624 7190 1365,P 3287 3355 7131 4415,P 3298 3278 7247 2571,P 3332 3234 7132 201,P 3358 3231 7055 3576,P 3370 3204 7033 1570,P 3380 3184 7052 1988,P 3398 3207 6974 7168,P 3422 3218 6935 7168,P 3443 3151 7008 1015,P 3495 2944 7054 4708]
private def c6_2 : List ZigzagEntry := [P 3578 2742 7051 2286,P 4246 2025 7251 2490,P 782 6925 9508 1321,P 1067 6958 8191 3659,P 1088 6676 8374 796,P 1231 6842 7818 1015,P 1253 6764 7836 3773,P 1264 6670 7914 3441,P 1278 6641 7930 1825,P 1284 6635 7929 1779,P 1295 6651 7903 4465,P 1303 6635 7911 5389,P 1308 6638 7907 4493,P 1390 6491 7835 6042,P 1399 5339 9578 2914,P 1479 5118 9666 3584,P 1551 5204 9503 3077,P 1561 5222 9473 4923,P 1571 5210 9474 2069,P 1589 5178 9489 2216,P 1640 5153 9470 3671,P 1657 5124 9477 2112,P 1676 5097 9487 2477,P 1697 5142 9449 2497,P 1712 5064 9508 3916,P 1749 5004 9549 210,P 1779 4907 9667 1679,P 1796 4961 9561 2438,P 1812 4932 9582 2884,P 2048 3892 9662 1815,P 2092 4007 9505 1706,P 2139 3825 9556 2546,P 2178 3733 9583 1384,P 2358 4106 8189 4666,P 2479 4262 7931 1005,P 2514 4005 7932 4186,P 2541 3861 7928 3231,P 2613 3690 7920 1627,P 2711 3489 7935 4041,P 2778 3364 7916 1681,P 2925 2216 9479 5951,P 3288 3495 6948 1991,P 3316 3539 6764 1802,P 3333 3498 6736 6058,P 3344 3412 6805 3630,P 3357 3515 6682 3207,P 3369 3358 6792 3238,P 3382 3339 6791 3474,P 3427 3232 6920 1780,P 3431 3219 6924 2530,P 3453 3220 6915 830,P 3497 3042 6958 2209,P 3515 3002 6940 2689,P 3696 3000 6515 1663,P 4194 4121 5354 3962,P 4235 2254 6961 3072,P 4286 2344 6685 1178,P 4421 2228 6514 6454,P 4456 2148 6512 4961,P 508 6386 11640 2248,P 631 6256 10639 1814,P 649 6291 10500 819,P 674 7353 9425 2176,P 705 6122 10608 1028,P 740 6604 9843 973,P 779 7020 9443 3480,P 910 6263 9352 1156,P 921 5053 11384 4710,P 968 7335 8138 1519,P 1003 7301 8109 1225,P 1059 6380 8691 3412,P 1113 7352 7880 3968,P 1134 7356 7763 5422,P 1173 7353 7650 3971,P 1208 6645 8080 2577,P 1255 6608 8028 3072,P 1295 6957 7687 541,P 1345 6379 8076 4411,P 1398 6461 7852 3334,P 1439 6444 7807 801,P 1450 6352 7886 1249,P 1468 6464 7780 2307,P 1488 6403 7802 913,P 1513 6457 7748 3973,P 1544 5323 9436 1772,P 1582 5917 8184 2233,P 1601 5925 8173 2121,P 1607 6398 7688 3829,P 1649 5861 8179 3377,P 1665 5259 9407 3191,P 1687 6320 7684 2939,P 1697 6435 7632 4252,P 1710 5841 8160 3149,P 1718 6328 7665 2798,P 1730 5836 8151 919,P 1734 6401 7629 3819,P 1741 5106 9443 2733,P 1757 6187 7781 3165,P 1768 6124 7886 2947,P 1778 5059 9468 4949,P 1791 5781 8172 2785,P 1801 5193 9389 2052,P 1810 5057 9457 3368,P 1867 3266 11879 2345,P 1894 3422 11544 6238,P 1933 2782 11861 7168,P 1948 2908 11582 2776,P 1957 2846 11670 6529,P 1972 3378 10624 4586,P 1981 3294 10624 649,P 1993 2799 11317 2458,P 1996 3378 10393 2582,P 2000 3253 10627 3434,P 2005 2793 11304 807,P 2013 3959 9755 4109,P 2017 2927 11081 3129,P 2029 4346 9439 876,P 2060 4245 9445 1992,P 2106 4217 9406 4708,P 2153 4006 9445 1080,P 2218 2110 11766 2655,P 2225 2168 11650 1921,P 2231 2089 11746 4771,P 2243 2116 11685 6609,P 2256 2209 11354 2059,P 2270 4366 8261 4096,P 2301 3958 8467 1885,P 2392 4217 8119 2460]
private def c6_3 : List ZigzagEntry := [P 2484 4340 7802 3347,P 2542 3904 7890 1093,P 2772 3964 7586 2665,P 3024 3659 7530 5204,P 3248 4047 6720 3032,P 3301 4015 6409 942,P 3346 3790 6424 3290,P 3365 3810 6351 2531,P 3378 3790 6344 3265,P 3398 3525 6608 4096,P 3408 3656 6420 2946,P 3416 3493 6611 5675,P 3427 3713 6344 3164,P 3441 3933 6201 788,P 3450 3921 6204 2555,P 3458 3633 6399 3404,P 3464 3629 6399 2024,P 3497 4063 5932 2435,P 3504 4018 5942 850,P 3514 4022 5914 3236,P 3520 4053 5891 2504,P 3533 3847 5995 2222,P 3696 3534 5983 3465,P 3800 2949 6308 5202,P 3861 3038 6217 3916,P 3899 2947 6211 3072,P 4191 4295 5195 4439,P 4210 4067 5215 4618,P 4218 3961 5285 4096,P 4227 3953 5271 2380,P 4232 3944 5274 5823,P 4239 3956 5256 3447,P 4265 3771 5262 7168,P 4371 2200 6641 5343,P 4423 3492 5236 1184,P 4450 2199 6474 2895,P 4459 3570 5093 1643,P 4578 2316 6220 6448,P 4614 2203 6240 4896,P 4775 2029 6281 4014,P 4925 2918 5290 2233,P 4949 2849 5319 347,P 4961 2865 5259 310,P 5068 2725 5329 3139,P 5075 2275 5744 806,P 5192 2131 5735 2037,P 5276 2933 4914 3609,P 5403 2321 5557 5222,P 5432 2229 5579 2622,P 5460 2180 5582 751,P 5522 1845 5856 1452,P 5601 1859 5785 3790,P 5734 1832 5741 2221,P 5810 1645 6160 310,P 5936 1865 5629 2960,P 6062 2497 4917 5428,P 582 5692 11988 6038,P 630 5517 12026 2983,P 642 5476 12120 5551,P 669 5483 11893 6491,P 682 5499 11806 2343,P 703 5458 11871 3920,P 713 5463 11825 2948,P 724 6121 10543 2281,P 731 6120 10537 1584,P 768 5521 11526 5662,P 807 5525 11482 6136,P 908 4823 12028 1625,P 937 6933 8511 5378,P 960 4693 12224 1047,P 967 4761 11879 950,P 978 4987 11240 1829,P 989 6107 9355 3940,P 1000 4796 11657 4189,P 1013 6470 8668 2326,P 1032 6407 8691 3756,P 1046 6158 9052 2701,P 1062 6483 8606 5165,P 1103 6373 8666 5525,P 1129 4559 12121 1488,P 1143 4592 11988 1130,P 1156 5782 9249 1386,P 1175 4939 10624 1933,P 1185 4933 10595 3940,P 1208 4903 10630 3178,P 1226 5612 9298 2442,P 1244 5226 9965 546,P 1266 5708 8965 1220,P 1281 5694 8963 5576,P 1299 5711 8928 938,P 1313 6918 7713 475,P 1320 5878 8667 3530,P 1360 5922 8478 5018,P 1399 5974 8338 3217,P 1422 5823 8445 3917,P 1431 5786 8511 628,P 1450 5526 8962 1492,P 1470 6913 7570 5133,P 1478 5795 8425 5102,P 1489 5883 8321 1714,P 1506 5966 8249 2746,P 1516 6786 7580 2665,P 1546 6730 7577 2319,P 1566 5666 8479 5018,P 1578 6158 7975 4646,P 1589 6383 7712 5839,P 1596 5653 8467 1187,P 1608 5887 8198 4362,P 1654 5805 8224 7168,P 1673 6298 7715 2410,P 1683 5680 8326 1692,P 1691 5537 8630 1423,P 1707 5777 8227 3600,P 1720 5707 8285 1788,P 1729 5657 8326 3072,P 1742 6148 7828 3439,P 1747 5617 8405 1692,P 1763 5622 8389 3125,P 1768 5884 8126 1081,P 1774 5496 8626 1444,P 1782 5760 8216 2660,P 1789 5662 8293 2385,P 1796 5458 8705 1293,P 1807 5516 8593 3076,P 1813 5678 8263 2418,P 1868 3140 12145 4086,P 1878 3104 12227 2701,P 1888 3333 11682 2949]
private def c6_4 : List ZigzagEntry := [P 1896 3319 11688 1812,P 1940 2660 12080 6012,P 1946 2624 12186 7168,P 1955 2620 12176 2927,P 1971 2491 12303 5692,P 1990 2819 11311 1221,P 2000 2459 12188 3825,P 2009 2922 11094 2048,P 2024 3174 10627 3734,P 2035 2699 11311 4493,P 2041 2720 11246 4799,P 2051 3759 9753 3476,P 2058 2898 10920 1789,P 2066 3841 9657 1458,P 2076 2626 11364 7168,P 2083 2627 11342 2354,P 2091 4246 9413 7168,P 2099 2806 10921 1936,P 2113 2902 10778 1531,P 2127 2707 11040 2575,P 2136 2721 11017 390,P 2146 3415 9928 4375,P 2156 3402 9928 2093,P 2162 3154 10289 1826,P 2167 3277 10075 4444,P 2171 3300 10021 854,P 2177 3168 10248 3563,P 2181 3298 10017 1721,P 2216 1930 12155 4096,P 2232 1969 11996 3044,P 2239 1993 11944 4303,P 2257 1820 12222 1365,P 2284 1744 12197 2606,P 2308 1799 11888 4792,P 2329 1780 11819 7168,P 2420 3424 8644 1333,P 2469 3317 8709 3200,P 2483 1624 12071 2632,P 2491 1563 12123 6535,P 2510 3021 8937 3051,P 2528 1964 10634 1626,P 2531 1975 10607 4430,P 2570 1482 12148 1320,P 2695 2514 9340 3295,P 2734 3384 8018 1351,P 2859 3518 7739 4674,P 2891 2943 8242 3434,P 2982 2826 8250 4007,P 3281 4352 6254 2252,P 3341 4256 6152 1698,P 3354 4340 6111 1346,P 3374 4252 6122 6140,P 3420 4162 6117 3769,P 3454 3740 6295 4408,P 3486 4331 5803 4362,P 3495 2953 7049 1887,P 3523 2938 6995 3713,P 3740 3343 6032 1725,P 3864 3079 6179 1685,P 4192 4351 5164 3282,P 4201 4336 5086 897,P 4208 4225 5111 3972,P 4213 4306 5065 6325,P 4219 2176 7088 2674,P 4226 4252 5073 1028,P 4236 2123 7133 3056,P 4244 4358 4960 3752,P 4251 3732 5366 6811,P 4285 2199 6804 4273,P 4288 4330 4910 2252,P 4411 3489 5311 3906,P 4425 3436 5276 5401,P 4458 3333 5325 2842,P 4571 3574 5005 2709,P 4577 2009 6528 3537,P 4775 3118 5240 393,P 4925 3001 5207 4096,P 4950 3070 5107 2511,P 5067 2704 5365 5126,P 5075 2687 5351 4657,P 5151 2898 4998 1200,P 5398 2350 5544 1473,P 5404 3073 4810 3252,P 5439 2329 5496 1926,P 5523 2112 5587 4196,P 5656 2182 5464 2272,P 5811 3156 4643 2177,P 5942 1850 5628 3097,P 668 5665 11399 2926,P 696 5550 11683 5143,P 751 5919 10751 4674,P 775 6723 9626 4664,P 816 6268 10078 2410,P 922 5319 11011 2159,P 953 5238 10922 3096,P 989 6368 8841 4403,P 1005 6466 8685 4578,P 1019 4746 11789 3403,P 1060 6725 8339 5481,P 1087 5171 10739 4017,P 1111 4541 12351 7168,P 1141 5951 9005 2328,P 1151 7017 7921 4839,P 1183 4586 11763 1214,P 1203 4607 11688 5356,P 1218 6672 8000 963,P 1232 6659 7985 5477,P 1257 4630 11492 2654,P 1280 5945 8629 2046,P 1302 5892 8655 2826,P 1314 4973 10229 2581,P 1347 5941 8485 2520,P 1420 6964 7555 4104,P 1446 5850 8387 6328,P 1476 5116 9668 2502,P 1489 5903 8301 4525,P 1516 5733 8463 2983,P 1542 6773 7540 3228,P 1547 5013 9695 2652,P 1561 5749 8381 4653,P 1580 6714 7555 3064,P 1599 4986 9676 7168,P 1656 6804 7467 1580,P 1680 5710 8298 2953,P 1691 5510 8666 1643,P 1708 5729 8274 2983,P 1732 6658 7491 2510,P 1743 6151 7825 3208]
private def c6_5 : List ZigzagEntry := [P 1762 4912 9672 299,P 1781 4903 9671 3990,P 1790 5676 8278 3795,P 1799 4778 9907 2271,P 1803 5646 8300 4136,P 1878 3299 11749 1452,P 1893 3271 11794 4165,P 1942 3748 10328 3271,P 1960 2903 11573 3294,P 2023 2410 12308 1314,P 2048 3827 9694 4063,P 2078 3491 9959 4689,P 2102 3957 9536 2103,P 2117 2862 10811 3653,P 2125 2913 10746 4457,P 2138 3810 9566 2692,P 2147 2522 11502 1821,P 2157 3719 9610 734,P 2167 2524 11484 4548,P 2180 3645 9671 3178,P 2220 2061 11868 5848,P 2233 2098 11733 4162,P 2239 1972 11979 2531,P 2269 1735 12286 7168,P 2315 1699 12262 605,P 2465 3212 8915 5571,P 2489 1524 12277 2222,P 2503 4018 7944 864,P 2524 2926 9002 3356,P 2577 4066 7727 3767,P 2855 3211 8085 5398,P 3228 3605 7284 1665,P 3296 3437 6998 2735,P 3334 3820 6411 3269,P 3357 3315 6894 1253,P 3377 3805 6331 3694,P 3392 3770 6338 6954,P 3426 3308 6751 6102,P 3435 3336 6714 4104,P 3457 3398 6634 1779,P 3465 3298 6729 5447,P 3469 3331 6703 4849,P 3500 4108 5885 4663,P 3510 2995 6950 3410,P 3523 2913 7015 383,P 3739 3025 6353 4313,P 3863 3512 5739 4274,P 4203 2245 7104 4226,P 4223 4037 5197 4507,P 4230 3980 5247 3626,P 4239 2193 7019 2602,P 4293 1989 7094 1990,P 4422 3515 5225 3961,P 4458 3350 5306 3430,P 4576 3231 5307 3269,P 4635 2230 6192 3072,P 4916 2943 5304 2173,P 5071 3022 5021 6351,P 5398 2543 5351 2511,P 5411 2287 5552 5995,P 5550 2098 5564 1275,P 5621 3281 4613 3632,P 5942 2564 4914 2233,P 680 7128 9532 5301,P 714 6908 9576 5648,P 754 6354 10021 6314,P 771 6933 9510 1712,P 781 5682 11054 3246,P 877 7018 8744 576,P 973 6797 8429 4367,P 1041 6653 8429 3855,P 1077 6405 8641 2651,P 1165 4478 12305 4376,P 1193 5972 8759 4457,P 1201 5929 8794 3756,P 1232 5850 8794 840,P 1256 5934 8658 4142,P 1274 5813 8766 2982,P 1298 5784 8794 4087,P 1358 5987 8414 6985,P 1390 6465 7861 1826,P 1436 6934 7574 3646,P 1450 5092 9713 3575,P 1484 6315 7892 3699,P 1541 5204 9510 2269,P 1563 5987 8161 7168,P 1588 6155 7969 3760,P 1601 6375 7723 2556,P 1641 5030 9591 4696,P 1672 5709 8303 1343,P 1696 5788 8233 932,P 1722 5910 8127 6729,P 1888 3767 11079 1620,P 2001 3009 11024 957,P 2046 3003 10817 3072,P 2055 2987 10817 3971,P 2096 3337 10081 1377,P 2111 2714 11054 3402,P 2123 2904 10761 3927,P 2139 3611 9765 6378,P 2177 2679 11025 3948,P 2393 2195 10779 737,P 2695 4254 7574 3522,P 3003 3638 7582 4041,P 3423 3608 6481 7168,P 3519 2845 7128 7168,P 4231 2134 7128 4775,P 6062 2785 4704 4126,Z 326 7977 10832 [(F,7969),(T,8809),(F,8753),(T,10832)] 11001,Z 391 7944 10729 [(F,7860),(T,8355),(F,8352),(T,8353),(F,8343),(T,8673),(F,8658),(T,10737),(F,10728),(T,10729)] 3306,Z 408 7790 10890 [(F,7789),(T,8333),(F,8331),(T,10740),(F,10739),(T,10823),(F,10820),(T,10876),(F,10875),(T,10890)] 9343,Z 346 8684 9775 [(F,8683),(T,9973),(F,9633),(T,9775)] 4157,Z 160 8964 10880 [(F,8949),(T,9131),(F,9130),(T,10421),(F,10295),(T,11087),(F,10877),(T,10880)] 4096,Z 2534 3877 7953 [(F,3051),(T,6054),(F,6034),(T,8036),(F,8001),(T,8007),(F,7951),(T,7953)] 6853,Z 406 7854 10800 [(F,7838),(T,8333),(F,8331),(T,9948),(F,9927),(T,10719),(F,10716),(T,10800)] 4022,Z 1916 4163 10132 [(F,4140),(T,7143),(F,7128),(T,9131),(F,8795),(T,10132)] 6195,Z 82 10298 10833 [(F,10295),(T,11087),(F,10873),(T,10874),(F,10818),(T,10833)] 2022,Z 2192 4038 9180 [(F,4022),(T,4148),(F,4140),(T,9180)] 14336,Z 375 7946 10752 [(F,7858),(T,8353),(F,8343),(T,10752)] 2412,Z 1972 3547 10420 [(F,3542),(T,7085),(F,7065),(T,9067),(F,9057),(T,9183),(F,9133),(T,10420)] 1721,Z 542 7183 10322 [(T,7193),(F,7191),(T,9193),(F,9158),(T,10445),(F,10319),(T,10322)] 14102,Z 150 8615 11343 [(F,8614),(T,10034),(F,10032),(T,11034),(F,11031),(T,11343)] 5264,Z 308 8727 9844 [(F,8397),(T,8398),(F,7903),(T,7980),(F,7978),(T,9810),(F,9808),(T,9844)] 6384,Z 210 8615 10571 [(F,8614),(T,10244),(F,10242),(T,10424),(F,10421),(T,10571)] 880,Z 1160 6887 8037 [(F,6885),(T,6895),(F,6070),(T,6071),(F,6035),(T,8037)] 8477,Z 2190 4161 9060 [(F,4149),(T,7152),(F,7149),(T,9151),(F,9025),(T,9060)] 5252,Z 242 8549 10424 [(F,8469),(T,9135),(F,9134),(T,10424)] 14336,Z 590 7135 9957 [(F,7128),(T,9131),(F,8949),(T,8964),(F,8670),(T,9957)] 2504]
private def c6_6 : List ZigzagEntry := [Z 3192 4190 7026 [(F,4154),(T,7157),(F,7021),(T,7026)] 21504,Z 3217 3690 7185 [(F,3689),(T,3773),(F,3767),(T,6770),(F,6768),(T,6978),(F,6968),(T,7185)] 3411,Z 1528 6440 7732 [(F,6438),(T,6439),(F,5740),(T,7742),(F,7732)] 14336,Z 851 5326 11513 [(T,6061),(F,6055),(T,8057),(F,8056),(T,8551),(F,8440),(T,11521),(F,11511),(T,11513)] 541,Z 3505 2974 6984 [(F,2973),(T,3823),(F,3767),(T,6770),(F,6768),(T,6984)] 4825,Z 3481 4087 6042 [(F,4086),(T,4092),(F,3057),(T,6060),(F,6040),(T,6042)] 4192,Z 3190 4166 7059 [(F,4149),(T,7187),(F,7059)] 23981,Z 3737 3528 5866 [(F,2998),(T,6001),(F,5943),(T,5944),(F,5860),(T,5866)] 7168,Z 868 6976 8800 [(F,6974),(T,8976),(F,8951),(T,9007),(F,8797),(T,8800)] 7168,Z 678 6800 9735 [(F,6799),(T,8801),(F,8471),(T,8473),(F,8417),(T,9735)] 4240,Z 358 8676 9756 [(F,8673),(T,9960),(F,9945),(T,9946),(F,9616),(T,9756)] 10054,Z 495 6857 11104 [(F,6856),(T,7086),(F,7085),(T,9213),(F,9193),(T,11272),(F,11101),(T,11104)] 9722,Z 2215 4073 8772 [(F,4038),(T,4040),(F,3830),(T,3833),(F,3776),(T,6779),(F,6770),(T,8772)] 1862,Z 178 9181 10328 [(F,9180),(T,10481),(F,10480),(T,10483),(F,10448),(T,10454),(F,10328)] 10410,Z 72 10481 10722 [(F,10471),(T,11263),(F,11228),(T,11690),(F,11508),(T,11511),(F,10839),(T,10841),(F,10721),(T,10722)] 5881,Z 701 5586 11599 [(F,5585),(T,6695),(F,6692),(T,9981),(F,9979),(T,10855),(F,10849),(T,11059),(F,11049),(T,11511),(F,11508),(T,11599)] 2516,Z 2251 3556 9196 [(F,3553),(T,4219),(F,4209),(T,7212),(F,7211),(T,9216),(F,9196)] 20138,Z 2026 3032 10891 [(T,3052),(F,3050),(T,8550),(F,8547),(T,9834),(F,9769),(T,10891)] 11264,Z 82 9802 11475 [(F,9801),(T,10131),(F,10096),(T,11098),(F,11027),(T,11493),(F,11472),(T,11475)] 6753,Z 3219 3969 6855 [(F,3968),(T,4024),(F,3814),(T,3849),(F,3844),(T,3874),(F,3872),(T,6875),(F,6855)] 2879,Z 876 7010 8753 [(F,6799),(T,8801),(F,8738),(T,8753)] 14900,Z 405 8228 10222 [(F,8192),(T,9930),(F,9928),(T,10222)] 9957,Z 2196 3886 9196 [(F,3878),(T,7091),(F,7088),(T,9216),(F,9196)] 13620,Z 834 6887 9138 [(F,6851),(T,8853),(F,8851),(T,9187),(F,9137),(T,9138)] 4090,Z 2186 4105 9187 [(F,4089),(T,4215),(F,4214),(T,7217),(F,7187),(T,9189),(F,9187)] 9673,Z 539 6075 11919 [(F,6072),(T,6567),(F,6551),(T,6881),(F,6851),(T,11604),(F,11602),(T,11980),(F,11927),(T,11928),(F,11919)] 315]
private def s6 : List ZigzagEntry := ((c6_0 ++ (c6_1 ++ c6_2)) ++ ((c6_3 ++ c6_4) ++ (c6_5 ++ c6_6)))
private def c7_0 : List ZigzagEntry := [B 2 11837 70093,B 29 11285 121856,B 54 11150 90376,B 85 11103 146117,B 179 10484 126103,B 211 10324 37509,B 290 10177 172032,B 313 10113 77870,B 373 10060 115409,B 398 10043 45171,B 447 10025 56320,B 829 9197 103708,B 861 9037 28672,B 940 8890 107520,B 963 8826 17408,B 1023 8773 41234,B 1048 8756 45662,B 1097 8738 33792,B 1342 8505 90655,B 1366 8483 43008,B 1423 8430 29402,B 1466 8412 21830,B 1616 8356 56883,B 1661 8332 21504,B 1750 8313 42224,B 3187 7224 39946,B 3212 7070 61440,B 3240 7024 33792,B 3314 6859 33159,B 3345 6812 21504,B 3402 6759 14336,B 3445 6741 20199,B 3708 6503 35840,B 3821 6416 1962,B 4905 6037 28672,B 4935 5989 18384,B 5192 5859 7168,A 2265 12299 8914,A 2278 12035 7168,A 2288 11950 32441,A 2316 11426 9043,A 2326 11293 11264,A 2338 11211 22528,A 2363 10955 33792,A 2377 10868 22528,A 2401 10737 11264,A 2426 10679 34782,A 2536 9347 18035,A 2546 9214 18487,A 2558 9132 45056,A 2583 8876 40981,A 2597 8789 22528,A 2621 8658 11264,A 2646 8600 27102,A 2745 8067 40023,A 2757 7978 43934,A 2781 7858 22528,A 2806 7789 50372,A 2830 7758 80485,A 2907 7546 45056,A 2932 7488 28672,A 3012 7416 112640,A 3086 7379 114688,A 3539 4319 49050,A 3551 4168 56320,A 3563 4118 115033,A 3588 3823 22528,A 3602 3780 94665,A 3626 3644 45056,A 3651 3591 90112,A 3748 3048 56320,A 3760 2966 45832,A 3786 2833 31505,A 4011 2418 110417,A 4469 1277 68608,A 4495 1151 101376,A 4617 852 67584,A 5113 344 268940,P 552 5703 12221 371,P 624 5543 12015 1372,P 645 5500 12044 568,P 675 5504 11823 873,P 681 5580 11672 5205,P 696 5420 12166 2927,P 710 5468 11824 791,P 717 5553 11572 1240,P 722 5580 11541 1963,P 745 5581 11489 1412,P 767 5432 11843 269,P 778 5497 11561 2053,P 923 4783 12059 694,P 959 4817 11757 911,P 969 4782 11807 271,P 992 4831 11631 1205,P 1003 4865 11546 5607,P 1012 4814 11595 296,P 1056 4846 11478 514,P 1142 4533 12181 7168,P 1155 4512 12202 771,P 1182 4559 11833 2390,P 1195 4596 11721 2832,P 1212 4629 11608 1473,P 1244 4648 11504 2228,P 1256 4645 11485 1539,P 1347 4554 11381 1217,P 1387 4648 11083 1597,P 1442 4627 11013 4173,P 1560 4628 10807 1545,P 1701 4626 10694 4811,P 1890 3146 12059 1279,P 1947 2609 12221 554,P 1981 2540 12085 1757,P 2013 2522 11974 3126,P 2038 2565 11702 1431,P 2055 2526 11721 1945,P 2071 2554 11617 3161,P 2079 2630 11351 2482,P 2103 2565 11517 2722,P 2120 2417 11972 1024,P 2150 2543 11478 4024,P 2220 1994 12009 1124,P 2238 1909 12175 1440,P 2290 1814 11979 3146,P 2352 1835 11637 1902,P 2485 1640 12046 2733,P 2528 2000 10579 1492,P 2695 1640 11332 1393,P 2979 1643 10748 313]
private def c7_1 : List ZigzagEntry := [P 679 6047 10795 677,P 697 6019 10796 891,P 765 5743 11009 6265,P 780 5556 11472 7168,P 796 5543 11470 2342,P 802 5563 11457 1485,P 816 5542 11460 2853,P 982 5291 10808 1234,P 1101 4843 11454 1182,P 1146 5236 10287 1415,P 1156 5116 10431 3224,P 1173 5333 10037 2636,P 1197 4951 10536 1394,P 1203 4950 10534 1660,P 1215 5297 9955 3072,P 1220 5158 10083 3975,P 1225 5030 10290 3555,P 1233 5015 10290 5868,P 1238 4972 10343 4874,P 1252 4953 10353 2889,P 1263 5018 10232 1613,P 1269 5031 10223 1818,P 1345 5238 9765 4072,P 1380 5157 9765 2200,P 1388 5102 9813 1916,P 1415 5153 9695 2520,P 1445 4632 11006 2348,P 1475 4625 10996 1428,P 1501 5034 9765 3263,P 1512 5018 9754 1631,P 1534 5028 9701 1214,P 1546 4828 10046 2780,P 1577 4708 10419 2083,P 1630 4828 9962 4388,P 1719 4647 10671 1685,P 1925 3831 10339 898,P 1999 3045 11004 3560,P 2009 3024 11006 1634,P 2033 3439 10133 4564,P 2046 3009 10814 2453,P 2059 3017 10797 3749,P 2073 3485 9978 7168,P 2092 3032 10706 4408,P 2115 3037 10680 3727,P 2130 2740 11009 903,P 2151 2712 11010 3379,P 2168 2544 11463 1424,P 2245 2304 11467 4096,P 2368 2320 10714 3688,P 2499 2239 10304 3263,P 2515 2135 10416 1823,P 2610 2025 10252 3430,P 2706 2227 9803 1712,P 2720 2219 9757 4200,P 2820 1786 10297 1770,P 2863 2282 9531 6133,P 3200 3738 7296 1981,P 3313 3222 7261 1283,P 719 6858 9594 3310,P 730 6513 9923 4640,P 757 6513 9896 1565,P 778 6218 10218 1827,P 795 6205 10214 3755,P 804 6222 10202 1144,P 818 6200 10206 4453,P 978 6471 8751 2196,P 1003 7260 8130 619,P 1014 6331 8807 2747,P 1037 6443 8650 5555,P 1046 6207 8961 2256,P 1053 6232 8933 3523,P 1062 6225 8926 4010,P 1082 6186 8946 2625,P 1085 6211 8923 4096,P 1090 6207 8921 2975,P 1102 6181 8940 1756,P 1180 5358 9999 3537,P 1228 5310 9924 7168,P 1269 5153 10011 977,P 1308 4999 10208 2651,P 1382 5340 9594 2997,P 1415 5317 9571 3479,P 1431 5135 9692 6784,P 1447 5128 9680 3032,P 1487 4827 10206 232,P 1507 5286 9496 1570,P 1515 5255 9513 3889,P 1535 5201 9525 2599,P 1543 5198 9515 3831,P 1565 5017 9674 3653,P 1595 4845 9994 2009,P 1621 5120 9519 578,P 1640 5028 9593 1134,P 1666 4860 9908 2619,P 1689 4826 9913 2093,P 1713 4849 9889 2841,P 1770 4747 9998 2957,P 1940 3889 10211 871,P 2031 3900 9688 5609,P 2060 3513 10003 2005,P 2079 3866 9596 2788,P 2087 3517 9924 3826,P 2095 3524 9914 1754,P 2110 3526 9897 2801,P 2124 3509 9895 2859,P 2142 3221 10213 5805,P 2159 3320 10007 4273,P 2179 3184 10226 1718,P 2238 3844 8933 2405,P 2321 3562 8732 3345,P 2485 4025 8032 2729,P 2542 3071 8723 2135,P 2702 2360 9688 1559,P 2737 3358 8028 3094,P 2820 2119 9681 3648,P 2898 2235 9497 2174,P 3065 2011 9572 3367,P 3248 3629 7180 2652,P 3288 3357 7129 5087,P 3299 3305 7177 5750,P 3339 3186 7181 3626,P 3362 3235 7020 3834,P 3371 3206 7030 2898,P 3381 3182 7053 1024,P 3403 3160 7054 845,P 3424 3155 7023 4781,P 3451 3160 6997 3122,P 3496 2857 7181 5593]
private def c7_2 : List ZigzagEntry := [P 3738 2835 6554 4955,P 4248 2014 7260 339,P 792 6945 9477 1014,P 1068 6929 8217 2975,P 1090 6915 8222 6338,P 1234 6841 7815 3755,P 1255 6661 7933 3163,P 1265 6667 7916 530,P 1279 6640 7930 5343,P 1284 6636 7928 1511,P 1296 6638 7914 2026,P 1305 6640 7909 7168,P 1310 6627 7916 4956,P 1394 6467 7850 3838,P 1416 6040 8276 1684,P 1494 5328 9506 1272,P 1555 5240 9470 3497,P 1564 5182 9509 3648,P 1573 5179 9504 586,P 1590 5190 9481 342,P 1642 5147 9472 1923,P 1662 5117 9476 4133,P 1676 5101 9484 2049,P 1697 5144 9447 4515,P 1713 5007 9564 2182,P 1761 4975 9561 2614,P 1779 4943 9583 2104,P 1797 4971 9550 3126,P 1816 4896 9665 5648,P 2049 4171 9484 5119,P 2098 3853 9583 1341,P 2142 3810 9562 1945,P 2309 4295 8203 2729,P 2361 4035 8222 640,P 2484 4276 7842 4792,P 2518 3998 7935 2103,P 2555 3814 7920 497,P 2634 3689 7900 4465,P 2717 3489 7920 5044,P 2799 3009 8278 3373,P 3059 2150 9449 1547,P 3290 3497 6945 2048,P 3326 3505 6748 4364,P 3334 3464 6767 4892,P 3346 3387 6841 2064,P 3358 3356 6842 1725,P 3370 3352 6795 3911,P 3384 3324 6805 3538,P 3428 3222 6924 3275,P 3433 3219 6923 3614,P 3455 3189 6938 3053,P 3502 3003 6961 4096,P 3520 2994 6941 4449,P 3696 3005 6512 389,P 4197 4026 5353 2046,P 4235 2269 6946 1400,P 4290 2155 6839 4198,P 4424 2232 6486 4323,P 4457 2139 6518 3837,P 582 5761 11878 1644,P 635 6291 10522 6349,P 651 5983 11029 2479,P 675 7301 9438 1065,P 708 7314 9398 869,P 746 6593 9853 7168,P 780 6974 9465 544,P 914 7364 8253 4965,P 922 7336 8258 4374,P 980 7193 8177 1554,P 1023 7226 8120 1892,P 1063 6477 8611 5387,P 1120 7355 7796 1662,P 1137 5774 9302 3450,P 1179 6708 8080 4325,P 1208 7356 7614 1746,P 1257 6864 7776 1755,P 1296 6743 7809 6744,P 1351 6403 8015 2886,P 1401 6545 7798 1250,P 1441 6424 7819 3878,P 1452 6479 7781 2602,P 1471 6401 7816 3349,P 1494 6214 8050 1461,P 1514 6004 8200 3775,P 1556 6388 7745 3084,P 1583 6413 7687 2149,P 1602 5905 8183 1113,P 1621 6321 7748 1379,P 1650 5849 8184 2410,P 1666 6309 7708 3056,P 1687 6200 7804 2122,P 1698 6350 7668 1283,P 1710 5925 8124 947,P 1720 6284 7708 1969,P 1730 5136 9432 1299,P 1735 5830 8151 6249,P 1741 5111 9438 3196,P 1760 6274 7691 1351,P 1771 5801 8158 5102,P 1784 5061 9462 7168,P 1791 5795 8158 2066,P 1802 5052 9467 4096,P 1810 5079 9435 2389,P 1868 3605 11400 642,P 1896 3425 11542 2711,P 1938 2888 11643 4824,P 1948 2824 11708 7168,P 1960 2839 11674 3064,P 1979 3288 10642 3983,P 1986 2904 11191 3241,P 1993 2776 11377 769,P 1996 3383 10383 2010,P 2000 2758 11419 348,P 2007 3912 9843 592,P 2013 2891 11134 842,P 2017 2908 11100 1667,P 2029 4364 9430 7168,P 2064 4361 9403 4096,P 2116 4183 9409 2163,P 2154 4009 9442 1697,P 2218 2105 11776 2164,P 2225 2125 11711 4010,P 2232 2162 11648 1833,P 2245 2177 11594 7168,P 2257 2168 11417 2903,P 2271 2117 11304 637,P 2303 2200 11095 1825,P 2396 4072 8156 2144]
private def c7_3 : List ZigzagEntry := [P 2489 4366 7772 6144,P 2640 3967 7696 1762,P 2784 4058 7503 2048,P 3059 3689 7503 5120,P 3248 4051 6716 2558,P 3304 4051 6385 3113,P 3351 4106 6223 2502,P 3365 3826 6337 3103,P 3378 3846 6302 1652,P 3406 3672 6406 806,P 3408 3670 6406 2543,P 3418 3720 6351 4637,P 3431 3717 6336 3635,P 3443 3629 6412 2492,P 3451 3674 6374 1762,P 3460 3937 6183 3661,P 3466 3318 6708 2843,P 3497 3964 6031 4503,P 3504 4030 5930 4796,P 3515 3962 5973 2916,P 3522 3957 5971 2332,P 3542 3839 5948 1209,P 3715 3498 5920 1110,P 3800 3005 6280 3590,P 3861 3533 5722 774,P 3920 2744 6393 1500,P 4192 4256 5224 1977,P 4210 4064 5218 6646,P 4219 3962 5283 2639,P 4227 3968 5256 1757,P 4232 3958 5260 1890,P 4245 4256 5023 1684,P 4285 3837 5178 4218,P 4413 3475 5324 6352,P 4424 3425 5293 4457,P 4450 3385 5300 1928,P 4572 3570 4994 5525,P 4579 3491 5033 2479,P 4635 2029 6393 2194,P 4831 2179 6127 1889,P 4925 2291 5917 4935,P 4950 2325 5842 1842,P 4961 3002 5122 1672,P 5068 2723 5331 3207,P 5081 2712 5292 3789,P 5193 1997 5867 7168,P 5291 1948 5836 3724,P 5403 2560 5316 1341,P 5432 2941 4867 3072,P 5460 1646 6391 2239,P 5544 1865 5813 709,P 5601 1637 6282 1547,P 5734 3206 4642 1202,P 5810 1865 5665 2197,P 5936 1646 6123 1421,P 516 6092 12312 4893,P 587 5605 12246 860,P 630 5432 12328 4993,P 646 5975 11041 483,P 674 5489 11846 2254,P 690 6161 10537 4187,P 703 5447 11896 5077,P 715 7000 9537 5687,P 726 5814 10923 2160,P 732 5623 11331 6709,P 772 6092 10579 2275,P 815 5517 11486 4185,P 916 4774 12096 2339,P 938 5063 11331 459,P 960 4698 12214 2552,P 967 6136 9338 7168,P 980 4939 11342 5235,P 990 4732 11894 4057,P 1001 7000 8250 1481,P 1014 4806 11601 1839,P 1037 6732 8361 3664,P 1047 6157 9052 4467,P 1065 6426 8632 5079,P 1122 4523 12302 2558,P 1135 4523 12214 2714,P 1146 6994 7959 3585,P 1157 5916 9017 1397,P 1181 4582 11774 1644,P 1188 5641 9337 4758,P 1210 5612 9353 4163,P 1228 6788 7867 1725,P 1244 6664 7959 894,P 1266 5723 8950 3246,P 1282 5898 8668 942,P 1301 5690 8947 2171,P 1313 5831 8710 2510,P 1321 5824 8713 6373,P 1361 5898 8514 1493,P 1404 5095 9799 3316,P 1422 5907 8361 3504,P 1432 5778 8516 3799,P 1450 5847 8386 4948,P 1471 6288 7939 4097,P 1479 6378 7832 4591,P 1489 5803 8401 2806,P 1506 6460 7755 3692,P 1516 5695 8515 1164,P 1549 6154 8022 3888,P 1567 5666 8478 2150,P 1580 6373 7745 1643,P 1591 5694 8403 1592,P 1597 5883 8209 5454,P 1608 5680 8405 5476,P 1657 6299 7728 1621,P 1673 6179 7832 1686,P 1685 6180 7825 3960,P 1692 5674 8336 3886,P 1710 6272 7729 7168,P 1721 5707 8283 1373,P 1730 5701 8286 2491,P 1744 6142 7842 2376,P 1748 5704 8269 7168,P 1764 5496 8631 3798,P 1768 6175 7787 1909,P 1775 5622 8383 2037,P 1784 5679 8272 2458,P 1789 6170 7785 3371,P 1797 5493 8621 6665,P 1807 5510 8599 4052,P 1814 5167 9393 7168,P 1868 3120 12239 6535,P 1878 3151 12071 1609,P 1890 3416 11555 1378]
private def c7_4 : List ZigzagEntry := [P 1925 2609 12328 2175,P 1940 2656 12086 1902,P 1948 2828 11702 1320,P 1956 2921 11555 5790,P 1971 2486 12313 5262,P 1990 2775 11406 6745,P 2001 2898 11145 4179,P 2009 3333 10428 1377,P 2025 2514 11879 3873,P 2035 2704 11301 1411,P 2042 2882 10975 2293,P 2052 3753 9757 1146,P 2060 2708 11223 2575,P 2069 3121 10607 2738,P 2077 2688 11169 1825,P 2083 2705 11120 2369,P 2091 3122 10537 1397,P 2099 2710 11095 4358,P 2116 3753 9617 6022,P 2127 3416 9944 5790,P 2137 3421 9928 7168,P 2146 2921 10717 1378,P 2156 3655 9675 2002,P 2162 3287 10052 3025,P 2168 2807 10813 3545,P 2172 3371 9958 799,P 2178 3150 10284 4790,P 2181 3150 10283 2378,P 2218 1936 12133 3250,P 2234 2092 11737 3122,P 2239 2067 11794 3003,P 2257 1776 12303 1476,P 2284 3575 8913 210,P 2310 1825 11836 7168,P 2351 1744 11884 2103,P 2435 3465 8616 3287,P 2475 2162 10645 4096,P 2483 1527 12305 1047,P 2491 1627 11998 3727,P 2510 3969 7975 2522,P 2528 1588 11874 2103,P 2533 2011 10550 3801,P 2572 3017 8699 3419,P 2697 2269 9817 4831,P 2734 3401 7987 3351,P 2859 2014 9815 1716,P 2892 3428 7747 4648,P 3003 2092 9535 4046,P 3281 4232 6295 2760,P 3342 3850 6383 563,P 3355 4336 6112 3289,P 3376 4267 6112 2266,P 3424 4024 6155 878,P 3456 3301 6732 681,P 3487 4334 5801 2066,P 3496 2781 7318 1843,P 3524 2925 7002 3126,P 3740 3359 6018 5817,P 3864 3574 5684 4459,P 4193 4349 5164 3886,P 4202 4334 5086 1690,P 4208 4339 5058 2375,P 4214 4239 5085 7168,P 4219 2064 7284 1855,P 4227 2127 7139 3056,P 4237 2175 7052 2054,P 4244 4344 4965 3416,P 4251 3905 5193 3610,P 4285 2211 6790 2773,P 4289 3675 5318 2638,P 4417 3396 5367 1423,P 4425 3481 5231 4839,P 4459 3300 5363 6314,P 4573 2365 6194 5422,P 4578 1993 6548 2865,P 4775 2230 6128 4096,P 4944 2176 6015 1371,P 4952 2838 5326 1886,P 5068 2699 5365 2042,P 5075 2742 5277 476,P 5270 2866 4949 6800,P 5398 2545 5349 4120,P 5404 2522 5361 2221,P 5460 2953 4809 2363,P 5523 3364 4610 4205,P 5731 2010 5572 2687,P 5811 2739 4785 2772,P 5957 1999 5464 3160,P 674 6577 9995 5720,P 708 5378 12337 4609,P 755 6016 10692 2068,P 776 6977 9466 1223,P 817 5520 11481 7168,P 930 5102 11258 3273,P 960 4811 11760 5502,P 991 4747 11862 4211,P 1007 5263 10751 2494,P 1039 5220 10734 5800,P 1068 4778 11562 2547,P 1088 5098 10811 2477,P 1113 4564 12295 4556,P 1142 5297 10232 254,P 1152 7068 7888 4044,P 1185 5676 9238 401,P 1207 6645 8084 1758,P 1219 4590 11631 3772,P 1232 5739 9000 2894,P 1257 4646 11483 2114,P 1287 5724 8928 4948,P 1303 5665 9001 2045,P 1318 5909 8629 5122,P 1351 7191 7534 5588,P 1425 5119 9711 1268,P 1452 5176 9628 2655,P 1477 5213 9580 2788,P 1489 5189 9587 2219,P 1516 5247 9526 2441,P 1544 5937 8203 2183,P 1549 4995 9711 828,P 1568 5738 8382 4296,P 1582 6721 7545 4664,P 1605 6397 7694 1326,P 1656 4915 9763 3332,P 1681 6669 7513 956,P 1692 4970 9603 1377,P 1721 6610 7545 2504,P 1733 6268 7715 4758,P 1745 5776 8198 2806]
private def c7_5 : List ZigzagEntry := [P 1764 5688 8274 1213,P 1782 4801 9889 4327,P 1790 6703 7464 2319,P 1799 5647 8301 2643,P 1803 4989 9543 2954,P 1879 3275 11810 6106,P 1893 3280 11788 3055,P 1944 2954 11543 3883,P 1960 2932 11542 729,P 2025 2540 11834 4299,P 2053 3811 9698 7168,P 2080 3998 9536 5065,P 2102 2870 10830 2227,P 2119 3014 10692 1538,P 2129 3766 9599 4348,P 2140 3639 9708 5719,P 2150 3927 9500 221,P 2159 3202 10215 1200,P 2170 3667 9663 1244,P 2180 3179 10227 4552,P 2223 1900 12231 4223,P 2233 3982 8793 1024,P 2242 2245 11520 2942,P 2271 4206 8341 4501,P 2350 1699 12151 3254,P 2468 3198 8919 4125,P 2492 4225 7828 3196,P 2503 2946 9018 3173,P 2524 2911 9017 5771,P 2578 4297 7635 6238,P 2857 3193 8083 4451,P 3234 3797 6974 7168,P 3298 3419 7008 4176,P 3335 3795 6435 2916,P 3363 3815 6349 3199,P 3377 3484 6652 7168,P 3405 3404 6676 4096,P 3429 3350 6710 2798,P 3435 3803 6275 3982,P 3458 3315 6717 3870,P 3466 3380 6646 5378,P 3470 3197 6917 6066,P 3501 3973 5991 5401,P 3510 4036 5911 686,P 3528 4346 5683 2106,P 3856 3213 6081 2416,P 3864 3487 5752 5120,P 4203 2265 7074 3401,P 4223 4006 5226 1902,P 4230 4020 5200 4359,P 4247 3839 5291 3911,P 4293 3861 5127 3937,P 4449 3488 5189 3553,P 4458 3516 5140 4278,P 4577 2012 6525 2328,P 4635 3444 4978 2110,P 4945 2192 5984 1821,P 5072 3032 5010 2760,P 5399 3024 4859 3425,P 5433 3443 4630 1297,P 5550 1847 5815 3772,P 5656 2071 5527 3044,P 5992 2813 4704 3042,P 682 5975 10845 1333,P 715 6573 9907 2104,P 754 5860 10812 2282,P 772 6125 10435 5160,P 782 5806 10834 2105,P 902 4725 12348 5675,P 988 4687 12151 3914,P 1052 6614 8491 2707,P 1091 6379 8658 2757,P 1174 5326 10040 2777,P 1194 5933 8797 4918,P 1207 4473 12140 5989,P 1235 5846 8795 2107,P 1258 5932 8658 4733,P 1278 5987 8611 1781,P 1300 5855 8707 1652,P 1362 5968 8429 5212,P 1403 5987 8322 2677,P 1437 6354 7897 2646,P 1461 5860 8376 2939,P 1517 5565 8794 3280,P 1545 5718 8421 3173,P 1564 6709 7582 3127,P 1590 5668 8459 5732,P 1603 5700 8388 3372,P 1642 6125 7997 2008,P 1674 6626 7554 5200,P 1703 5845 8163 1458,P 1725 6949 7415 6064,P 1941 2844 11702 2247,P 2002 2974 11054 2343,P 2046 2417 12183 2048,P 2057 2985 10817 3928,P 2103 3685 9713 7168,P 2114 2850 10820 1460,P 2127 2725 11024 2899,P 2140 2840 10803 3269,P 2228 3767 9021 6665,P 2475 1584 12252 7168,P 2695 4249 7579 910,P 3059 3278 7749 4597,P 3442 3611 6460 1348,P 3521 2960 6974 4295,P 4235 2129 7128 3162,P 687 5418 12174 2521,Z 362 8480 9948 [(F,8465),(T,9752),(F,9612),(T,9942),(F,9941),(T,9948)] 13172,Z 282 8460 10266 [(F,8459),(T,9766),(F,9765),(T,9769),(F,9713),(T,10266)] 5568,Z 281 7977 11042 [(F,7969),(T,8809),(F,8753),(T,11042)] 2676,Z 987 6662 8557 [(F,6332),(T,6416),(F,5921),(T,7994),(F,7993),(T,8523),(F,8521),(T,8557)] 1076,Z 68 10438 10763 [(F,10099),(T,10901),(F,10761),(T,10763)] 14336,Z 407 8673 9682 [(F,8658),(T,9945),(F,9924),(T,9928),(F,9598),(T,9682)] 26583,Z 83 10297 10833 [(F,10290),(T,10291),(F,10235),(T,11027),(F,10817),(T,10833)] 15322,Z 156 9126 10771 [(F,9125),(T,10421),(F,10295),(T,11087),(F,11031),(T,11056),(F,10762),(T,10771)] 7168,Z 82 10251 10880 [(F,10236),(T,11028),(F,10818),(T,10874),(F,10873),(T,10880)] 7168,Z 2201 3830 9180 [(F,3824),(T,4034),(F,4022),(T,4148),(F,4140),(T,9180)] 20606,Z 1374 6521 7859 [(F,6026),(T,6036),(F,6034),(T,8036),(F,7858),(T,7859)] 1523,Z 3231 3976 6801 [(F,3766),(T,3768),(F,3767),(T,3823),(F,3798),(T,6801)] 7168,Z 671 6498 10062 [(F,6002),(T,8004),(F,8003),(T,9791),(F,9788),(T,10118),(F,10062)] 5425,Z 1254 6662 7935 [(F,5837),(T,7839),(F,7838),(T,7937),(F,7935)] 4916,Z 765 5945 10717 [(T,7947),(F,7863),(T,8358),(F,8356),(T,8686),(F,8683),(T,8684),(F,8674),(T,9961),(F,9946),(T,10738),(F,10717)] 963,Z 955 6431 8856 [(F,5852),(T,7864),(F,7863),(T,8358),(F,8356),(T,8686),(F,8681),(T,8856)] 1598,Z 61 9971 11265 [(T,10763),(F,10761),(T,11114),(F,11104),(T,11265)] 11967,Z 942 6498 8866 [(F,6002),(T,8004),(F,8003),(T,8044),(F,8041),(T,8866)] 1743,Z 2190 4035 9186 [(T,4161),(F,4149),(T,7187),(F,7184),(T,9186)] 15679,Z 1526 6444 7744 [(F,6438),(T,6440),(F,5945),(T,7947),(F,7743),(T,7744)] 6367]
private def c7_6 : List ZigzagEntry := [Z 686 5922 10890 [(F,5837),(T,7839),(F,7838),(T,8333),(F,8331),(T,10740),(F,10739),(T,10823),(F,10820),(T,10876),(F,10875),(T,10890)] 916,Z 178 8054 11929 [(F,8053),(T,9835),(F,9834),(T,10374),(F,10309),(T,11941),(F,11926),(T,11929)] 6474,Z 3306 3879 6535 [(F,3548),(T,6551),(F,6549),(T,6555),(F,6535)] 8927,Z 203 8034 11513 [(T,8054),(F,8053),(T,9838),(F,9727),(T,11521),(F,11511),(T,11513)] 5897,Z 2743 3499 7862 [(F,2998),(T,6001),(F,5943),(T,5944),(F,5860),(T,7862)] 7168,Z 3191 4160 7059 [(F,4149),(T,7187),(F,7059)] 18093,Z 3485 3055 7008 [(F,3054),(T,3549),(F,3542),(T,7085),(F,7020),(T,7023),(F,7008)] 15315,Z 72 9645 11676 [(F,9635),(T,9965),(F,9950),(T,10034),(F,10032),(T,11034),(F,11031),(T,11676)] 5640,Z 3744 3004 6355 [(F,2998),(T,6001),(F,5943),(T,5944),(F,5860),(T,6355)] 7168,Z 1139 7010 7953 [(F,6799),(T,8801),(F,8471),(T,8473),(F,8417),(T,8448),(F,7953)] 785,Z 1991 3504 10263 [(F,3447),(T,3777),(F,3776),(T,6779),(F,6776),(T,6832),(F,6799),(T,9011),(F,9008),(T,10295),(F,10294),(T,10319),(F,10263)] 1465,Z 2036 3009 10845 [(F,3007),(T,6010),(F,6001),(T,8003),(F,8000),(T,8495),(F,8492),(T,10109),(F,10053),(T,10845)] 384,Z 1936 3825 10272 [(T,3831),(F,3830),(T,3833),(F,3776),(T,6779),(F,6776),(T,6986),(F,6984),(T,8986),(F,8985),(T,10272)] 6270,Z 178 9076 10433 [(F,9070),(T,9196),(F,9193),(T,9194),(F,9180),(T,9181),(F,9146),(T,10433)] 7703,Z 1190 6800 7937 [(F,6799),(T,8801),(F,8471),(T,8473),(F,7978),(T,7993),(F,7937)] 2048,Z 44 10468 10910 [(F,9180),(T,9184),(F,8848),(T,10937),(F,10901),(T,10910)] 12351,Z 2250 3556 9266 [(F,3553),(T,4219),(F,4209),(T,7282),(F,7281),(T,9283),(F,9263),(T,9266)] 7168,Z 2312 2317 10891 [(T,2337),(F,2335),(T,8550),(F,8547),(T,9834),(F,9769),(T,10891)] 2004,Z 1117 7262 7873 [(F,7157),(T,7166),(F,7040),(T,7042),(F,6776),(T,6779),(F,6449),(T,8451),(F,7872),(T,7873)] 7168,Z 3230 4135 6690 [(F,4134),(T,7137),(F,6801),(T,6816),(F,6758),(T,6768),(F,6684),(T,6690)] 7168,Z 876 6752 9011 [(F,6737),(T,6800),(F,6799),(T,9011)] 4096,Z 405 7853 10804 [(F,7817),(T,9930),(F,9928),(T,10804)] 14336,Z 2532 3029 8815 [(T,3049),(F,3047),(T,8550),(F,8485),(T,8815)] 9783,Z 1534 6235 7922 [(F,6225),(T,6227),(F,5732),(T,7734),(F,7733),(T,7853),(F,7838),(T,7922)] 5904,Z 1909 3893 10546 [(F,3883),(T,3885),(F,3879),(T,4215),(F,4214),(T,7217),(F,7187),(T,10546)] 7168,Z 3218 3857 6970 [(F,3847),(T,3849),(F,3814),(T,4024),(F,4009),(T,4135),(F,4134),(T,7137),(F,6955),(T,6970)] 3411]
private def s7 : List ZigzagEntry := ((c7_0 ++ (c7_1 ++ c7_2)) ++ ((c7_3 ++ c7_4) ++ (c7_5 ++ c7_6)))
private def c8_0 : List ZigzagEntry := [B 4 11767 262214,B 31 11279 225873,B 63 11124 178324,B 87 11102 72250,B 190 10387 243294,B 213 10323 92121,B 292 10157 89601,B 320 10106 87118,B 375 10058 71680,B 420 10035 102144,B 450 10024 33873,B 840 9100 86016,B 863 9036 57166,B 942 8870 59897,B 970 8819 29347,B 1025 8771 28672,B 1070 8748 57344,B 1100 8737 11933,B 1344 8499 31592,B 1369 8482 33792,B 1428 8428 21504,B 1469 8411 11264,B 1623 8349 50176,B 1663 8331 43905,B 1752 8311 45056,B 3189 7204 71680,B 3214 7069 52211,B 3245 7022 35695,B 3323 6833 35840,B 3347 6811 24492,B 3404 6758 28302,B 3447 6740 11264,B 3710 6497 6144,B 3976 6363 41629,B 4907 6035 37149,B 4942 5986 7168,B 5199 5852 33792,A 2266 12294 14336,A 2279 12021 11781,A 2291 11932 28672,A 2317 11412 11264,A 2327 11291 22528,A 2341 11204 22528,A 2366 10916 21201,A 2378 10866 22528,A 2402 10735 22528,A 2427 10677 28672,A 2537 9333 21872,A 2547 9212 33792,A 2561 9125 45106,A 2586 8837 22528,A 2598 8787 22528,A 2622 8656 22528,A 2647 8598 22528,A 2746 8058 50641,A 2758 7973 24103,A 2782 7856 45056,A 2807 7784 22528,A 2840 7756 169879,A 2910 7539 45056,A 2935 7486 78510,A 3015 7409 50683,A 3087 7377 89088,A 3540 4314 71680,A 3552 4159 56320,A 3566 4116 141510,A 3589 3818 23956,A 3615 3692 67810,A 3627 3642 58665,A 3662 3582 112640,A 3749 3046 126142,A 3763 2959 45056,A 3807 2784 47343,A 4460 1360 64512,A 4470 1275 100352,A 4496 1142 57344,A 4618 850 158198,A 5116 326 112640,P 582 5630 12182 1363,P 631 5453 12221 3741,P 645 5501 12043 3143,P 676 5413 12211 3648,P 682 5417 12185 1796,P 697 5419 12166 536,P 710 5568 11573 2462,P 717 5581 11545 2546,P 722 5581 11540 3211,P 747 5457 11743 4828,P 768 5416 11954 3046,P 800 5501 11540 413,P 927 4838 11940 1049,P 960 4867 11687 1340,P 973 4783 11797 6474,P 996 4708 12076 3036,P 1007 4853 11548 1649,P 1018 4702 12041 627,P 1086 4749 11667 253,P 1143 4527 12185 3254,P 1157 4530 12166 1725,P 1183 4562 11827 3181,P 1196 4565 11792 5842,P 1220 4918 10559 4120,P 1250 4618 11517 4446,P 1275 4629 11478 1066,P 1347 4563 11365 503,P 1388 4643 11085 1404,P 1496 4603 10975 1623,P 1566 4488 11222 490,P 1707 4430 11503 152,P 1934 2700 12025 6711,P 1950 2694 11976 6276,P 1990 2554 11995 3298,P 2025 2550 11823 747,P 2039 2529 11754 1565,P 2058 2414 12169 2307,P 2071 2558 11611 1587,P 2080 2575 11551 2411,P 2104 2577 11505 324,P 2129 2572 11477 511,P 2151 2544 11475 415,P 2220 2009 11989 1294,P 2241 1912 12169 2947,P 2290 1835 11944 475,P 2357 1839 11617 4007,P 2490 1615 12025 457,P 2531 1630 11803 2092,P 2696 1630 11341 616,P 3065 1626 10694 689]
private def c8_1 : List ZigzagEntry := [P 681 6040 10797 2008,P 724 6040 10706 783,P 768 5573 11472 2556,P 781 5559 11469 1916,P 796 5572 11455 623,P 803 5546 11464 2386,P 864 6867 8935 403,P 990 6241 9054 3371,P 1128 5242 10338 1839,P 1146 5237 10286 4489,P 1157 5064 10539 3252,P 1179 5298 10038 2537,P 1197 4979 10466 3040,P 1207 5349 9947 1198,P 1216 5038 10303 1308,P 1220 5294 9947 1978,P 1226 5156 10076 1336,P 1234 4999 10305 1593,P 1238 4988 10318 3779,P 1255 5032 10231 579,P 1263 5022 10230 3183,P 1272 4640 11472 2740,P 1347 5212 9788 1046,P 1383 5128 9788 4136,P 1389 4862 10293 3653,P 1417 4837 10262 2604,P 1452 4630 11003 1118,P 1477 4624 10996 5740,P 1501 5266 9533 5072,P 1514 4816 10133 2604,P 1535 5033 9695 1995,P 1547 4827 10046 2412,P 1591 4629 10786 1770,P 1647 4646 10706 420,P 1720 4641 10674 339,P 1946 3067 11458 2040,P 1999 3074 10994 3392,P 2009 3033 11002 2784,P 2035 3237 10466 915,P 2046 3067 10786 1645,P 2059 3019 10795 3982,P 2074 3064 10711 2493,P 2093 3021 10711 2005,P 2118 3023 10685 3731,P 2131 2740 11008 3514,P 2152 2544 11474 3137,P 2168 2559 11457 1794,P 2254 4167 8520 577,P 2387 3241 8969 1229,P 2499 2295 10248 3605,P 2521 2124 10420 677,P 2634 2028 10223 5350,P 2707 2239 9778 1783,P 2725 1860 10411 650,P 2856 2318 9530 1978,P 2864 2271 9532 1867,P 3221 3672 7191 6362,P 3321 3195 7230 5727,P 719 6864 9590 5174,P 731 6511 9924 3365,P 757 6516 9893 374,P 779 6338 10007 214,P 796 6229 10204 1131,P 805 6206 10208 4096,P 928 6499 8944 2465,P 982 6414 8806 2651,P 1004 7029 8214 6774,P 1018 6330 8806 3856,P 1039 6356 8734 5124,P 1050 6358 8723 1506,P 1054 6239 8927 1660,P 1067 6222 8925 4309,P 1082 6203 8929 5359,P 1085 6212 8922 1321,P 1092 6186 8941 4364,P 1103 6178 8942 1184,P 1185 5360 9994 577,P 1231 5323 9914 1013,P 1271 5147 10008 610,P 1309 4996 10210 299,P 1386 5322 9597 1966,P 1417 5318 9567 3072,P 1436 5148 9677 1354,P 1452 5099 9707 3040,P 1488 4830 10205 3221,P 1509 5257 9522 1379,P 1516 5248 9525 2010,P 1535 5224 9502 990,P 1549 5022 9689 3985,P 1567 5008 9680 3441,P 1598 4834 9996 4363,P 1626 5117 9512 3035,P 1642 5025 9593 6034,P 1671 4835 9917 2516,P 1691 4822 9917 1388,P 1714 4845 9890 1753,P 1778 4705 10205 1399,P 1943 3869 10217 1983,P 2032 3900 9687 1559,P 2067 3899 9605 2868,P 2080 3530 9926 254,P 2087 3552 9910 5210,P 2096 3508 9924 3167,P 2112 3522 9899 7168,P 2126 3511 9892 1453,P 2143 3335 10008 2572,P 2164 3210 10208 421,P 2180 3215 10200 3534,P 2243 3765 8998 2724,P 2349 3409 8806 661,P 2486 4022 8033 5214,P 2578 3070 8640 1250,P 2702 3045 8421 1990,P 2737 3361 8025 822,P 2858 2318 9514 317,P 2940 1999 9681 877,P 3080 1996 9572 3801,P 3276 3354 7180 2142,P 3289 3349 7134 5529,P 3301 3275 7247 1062,P 3341 3209 7143 902,P 3362 3309 6875 3469,P 3373 3240 6997 1557,P 3382 3183 7051 4882,P 3403 3204 6967 3251,P 3427 3122 7143 1954,P 3452 3121 7124 2484,P 3496 2859 7180 1213]
private def c8_2 : List ZigzagEntry := [P 4193 2235 7246 3966,P 4258 2031 7159 1473,P 795 6929 9490 3991,P 1076 6946 8191 2516,P 1093 6669 8376 4229,P 1235 6807 7834 1397,P 1256 6674 7918 1947,P 1270 6685 7901 208,P 1280 6642 7927 1628,P 1285 6634 7929 5389,P 1297 6639 7912 1511,P 1305 6647 7902 721,P 1318 6621 7926 3093,P 1394 6468 7849 5601,P 1432 5319 9554 2139,P 1507 5298 9488 3419,P 1556 5224 9481 1924,P 1564 5217 9474 4075,P 1573 5208 9477 1381,P 1596 5179 9485 5946,P 1642 5149 9471 1299,P 1665 5099 9491 448,P 1680 5094 9486 7168,P 1698 5142 9448 4671,P 1716 5074 9494 2198,P 1764 4974 9560 2043,P 1783 4942 9582 5011,P 1798 4961 9560 3164,P 1816 4902 9659 5616,P 2049 4181 9481 4134,P 2107 3988 9494 1377,P 2143 3818 9558 7168,P 2309 4296 8202 7168,P 2365 4076 8189 2502,P 2488 4267 7844 2461,P 2521 4013 7917 2002,P 2569 3791 7927 3750,P 2655 3659 7899 1964,P 2739 3534 7845 2324,P 2799 3360 7899 4109,P 3060 2144 9449 3125,P 3296 3493 6942 1493,P 3328 3489 6757 4096,P 3339 3423 6798 5118,P 3346 3408 6806 1553,P 3362 3483 6682 3961,P 3373 3360 6787 3059,P 3385 3305 6839 1418,P 3428 3224 6923 3554,P 3443 3205 6926 3214,P 3457 3194 6928 733,P 3505 3040 6932 3191,P 3521 2994 6940 2719,P 3715 2919 6499 3091,P 4206 3949 5359 2108,P 4238 2254 6959 4096,P 4293 2303 6683 2444,P 4430 2232 6471 2845,P 4457 2142 6515 3531,P 587 6586 10614 4035,P 635 5880 11188 3468,P 652 5930 11081 2372,P 678 7244 9456 6065,P 709 7309 9399 3373,P 752 7061 9444 1691,P 791 7194 9389 328,P 914 7314 8266 6299,P 923 6274 9272 5817,P 987 7370 8103 7168,P 1032 7068 8160 1594,P 1078 6385 8660 4055,P 1127 7331 7781 1401,P 1139 7310 7770 1184,P 1179 6709 8079 4041,P 1208 6650 8070 661,P 1262 5911 8675 3673,P 1298 6743 7807 7177,P 1362 6391 8020 3228,P 1403 6475 7834 5771,P 1442 6389 7852 3313,P 1458 6412 7813 3113,P 1476 6341 7880 3200,P 1496 6030 8227 3568,P 1515 5344 9459 4043,P 1560 5241 9464 665,P 1585 5253 9445 4096,P 1604 6404 7683 3834,P 1626 5308 9411 1570,P 1651 5858 8179 2872,P 1671 6324 7689 3271,P 1688 5110 9465 1965,P 1701 6346 7665 1774,P 1711 5845 8155 6624,P 1721 5203 9407 3977,P 1730 5851 8145 4114,P 1735 6400 7629 3349,P 1742 5826 8150 5571,P 1760 6276 7689 3897,P 1773 5177 9401 1462,P 1785 5788 8172 1408,P 1792 5114 9425 2873,P 1805 6317 7643 2129,P 1811 5819 8138 2207,P 1878 3372 11653 804,P 1896 3386 11593 3566,P 1939 2804 11766 1757,P 1950 2793 11766 359,P 1961 2808 11719 1666,P 1979 2820 11384 2458,P 1986 2820 11317 4710,P 1994 2883 11188 3700,P 1997 3382 10383 4128,P 2001 2758 11417 2724,P 2007 3372 10383 1029,P 2014 3918 9814 5484,P 2017 2923 11085 5764,P 2036 4241 9467 3072,P 2069 4349 9395 3282,P 2123 4176 9409 1584,P 2160 3972 9458 1749,P 2219 2065 11863 5889,P 2225 2093 11760 1666,P 2235 2162 11643 1239,P 2246 4053 8716 2634,P 2264 2105 11387 1422,P 2272 2189 11191 3148,P 2303 2197 11096 7168,P 2447 4000 8157 3334]
private def c8_3 : List ZigzagEntry := [P 2492 3942 8069 2130,P 2640 3694 7886 2972,P 2820 3953 7530 1964,P 3060 3354 7667 3593,P 3282 4103 6380 2175,P 3321 3847 6434 5537,P 3356 3863 6337 4065,P 3368 3690 6462 1551,P 3378 3812 6322 1762,P 3406 3749 6329 398,P 3410 3749 6325 4354,P 3418 3682 6389 3855,P 3432 3747 6305 3968,P 3443 3734 6307 4543,P 3451 3933 6196 6380,P 3462 3713 6316 1190,P 3467 3708 6319 2757,P 3501 4041 5925 3072,P 3506 3954 5998 2736,P 3515 4017 5918 2854,P 3522 3961 5967 1505,P 3542 3846 5939 5516,P 3735 2911 6475 1397,P 3800 2863 6394 2473,P 3861 3843 5575 3375,P 3920 3006 6159 1651,P 4192 4272 5210 1088,P 4212 4052 5228 3693,P 4219 3975 5270 4096,P 4228 3965 5257 3889,P 4233 3949 5268 3836,P 4245 3835 5300 1530,P 4289 3870 5125 4426,P 4415 2360 6423 896,P 4426 3494 5215 2550,P 4453 3341 5328 4207,P 4573 2323 6226 3479,P 4586 2324 6189 3693,P 4635 2234 6188 3889,P 4831 1976 6282 1894,P 4939 2214 5967 3441,P 4950 2319 5846 5061,P 4989 2916 5152 1119,P 5069 2022 6026 2657,P 5081 2290 5714 6245,P 5193 2031 5833 1761,P 5396 2360 5559 4713,P 5404 2572 5292 3379,P 5432 2949 4859 1966,P 5466 2179 5567 2134,P 5545 1811 5861 3791,P 5606 2068 5566 3611,P 5754 1645 6188 3279,P 5811 1860 5664 3960,P 5937 1639 6124 4221,P 516 6100 12256 5317,P 587 5832 11692 1294,P 631 5463 12204 3097,P 646 5555 11933 2363,P 675 5476 11894 1361,P 690 5476 11863 255,P 704 5408 12131 5262,P 715 6107 10595 3228,P 726 5630 11329 3655,P 758 5712 11041 6685,P 776 5814 10831 2990,P 816 5516 11486 2983,P 920 4768 12101 2638,P 938 5070 11326 1660,P 962 4926 11431 3718,P 968 6705 8566 7168,P 980 4807 11724 4126,P 995 6113 9308 4781,P 1002 6999 8250 1108,P 1014 4913 11329 3513,P 1040 6962 8211 2504,P 1056 6377 8700 3628,P 1068 4806 11506 3349,P 1122 4518 12312 1538,P 1135 4527 12208 3914,P 1152 6933 8018 78,P 1165 4603 11846 3686,P 1182 4926 10639 3027,P 1188 6793 7950 3367,P 1210 4478 12121 2792,P 1229 5975 8672 1370,P 1249 6735 7874 4024,P 1267 5707 8965 2045,P 1284 5663 9019 1749,P 1302 5829 8718 5204,P 1314 5794 8755 1817,P 1322 5822 8714 6196,P 1376 5843 8536 2504,P 1404 5808 8514 2958,P 1422 6022 8281 2945,P 1432 5842 8410 5326,P 1451 5810 8422 3442,P 1473 6267 7976 1698,P 1479 6377 7835 1126,P 1494 6017 8245 4778,P 1508 6469 7739 3883,P 1518 5687 8520 6591,P 1551 5723 8410 1842,P 1568 6153 7990 3382,P 1581 6715 7552 4990,P 1592 6175 7921 3304,P 1601 5884 8205 2949,P 1609 5684 8400 2709,P 1657 6298 7731 2469,P 1674 5536 8644 1906,P 1685 5800 8205 1897,P 1692 5719 8291 2260,P 1711 5782 8218 1589,P 1722 5708 8281 4223,P 1731 5702 8283 5795,P 1744 5658 8317 2048,P 1748 5621 8400 1461,P 1765 6175 7791 1955,P 1770 5524 8601 324,P 1776 5685 8271 6144,P 1785 5675 8285 3136,P 1791 6261 7692 699,P 1797 5510 8604 1473,P 1808 6294 7650 3197,P 1815 6376 7614 5422,P 1873 3097 12274 2091,P 1880 3121 12184 1946,P 1891 3403 11566 4325]
private def c8_4 : List ZigzagEntry := [P 1932 2645 12148 4253,P 1940 2620 12212 2479,P 1951 2673 12016 1032,P 1956 2857 11665 1575,P 1972 2519 12246 3800,P 1992 2495 12091 2555,P 2002 3930 9814 723,P 2011 3930 9800 4889,P 2030 3146 10634 1844,P 2037 2414 12217 3639,P 2042 3418 10118 1743,P 2052 3794 9716 4551,P 2060 3752 9750 4691,P 2071 3671 9814 2294,P 2077 2980 10770 6252,P 2084 3118 10553 6775,P 2093 2809 10923 3181,P 2102 3417 9986 5312,P 2116 3654 9716 1778,P 2128 3384 9987 5817,P 2141 3670 9675 2469,P 2147 3389 9953 7168,P 2157 2887 10739 4906,P 2163 3273 10079 2765,P 2168 2688 11022 4500,P 2172 2687 11020 186,P 2178 3377 9939 2050,P 2182 3313 10001 5839,P 2218 1930 12148 1596,P 2236 2008 11933 4805,P 2246 2172 11598 2017,P 2263 1793 12155 3072,P 2290 3969 8470 1767,P 2311 1804 11869 7168,P 2351 1702 12133 1893,P 2435 1995 11017 5115,P 2476 1605 12214 1902,P 2485 1600 12098 3746,P 2496 2104 10519 7168,P 2514 3928 8023 692,P 2528 1994 10585 6044,P 2533 2683 9327 1916,P 2606 1945 10399 5189,P 2697 3492 8022 3280,P 2734 2178 9798 2110,P 2860 3853 7567 4096,P 2894 2922 8246 5120,P 3003 2814 8241 3177,P 3287 4302 6261 2372,P 3344 4182 6180 3208,P 3360 3904 6294 2643,P 3385 3332 6796 777,P 3439 3467 6606 7168,P 3465 3270 6785 5817,P 3489 2807 7319 3623,P 3497 2828 7214 1548,P 3534 2699 7300 633,P 3742 2847 6525 2556,P 3893 2925 6248 4042,P 4193 4334 5170 3412,P 4204 2113 7284 2065,P 4209 4327 5062 1377,P 4214 3981 5277 1653,P 4221 4205 5090 5152,P 4229 2269 6952 1212,P 4238 2223 6995 3455,P 4245 4339 4966 4186,P 4251 4240 4990 843,P 4286 4355 4910 4916,P 4294 3903 5090 2016,P 4418 3401 5353 1961,P 4431 3436 5261 7168,P 4459 3302 5361 603,P 4573 2364 6195 2363,P 4579 3899 4809 1418,P 4796 3414 4913 1326,P 4945 2907 5269 1378,P 4952 2842 5320 1320,P 5070 2304 5741 1570,P 5075 2722 5297 1364,P 5270 2950 4913 360,P 5400 1844 6036 1559,P 5410 1845 5996 637,P 5460 2950 4812 5911,P 5544 2869 4809 3387,P 5732 2718 4865 1561,P 5866 2662 4816 4564,P 5957 2545 4918 3048,P 679 5387 12318 7168,P 714 6578 9906 4429,P 758 6845 9563 1291,P 777 6722 9625 1661,P 818 6151 10283 1815,P 930 5074 11328 1394,P 976 6396 8842 4578,P 995 4915 11368 2688,P 1008 5102 10925 1979,P 1044 5216 10732 5951,P 1073 5258 10689 3539,P 1091 6739 8298 1991,P 1120 4512 12330 5388,P 1142 5074 10549 913,P 1152 5285 10229 3072,P 1186 4563 11810 1062,P 1208 6647 8078 1070,P 1220 6654 8015 1191,P 1235 6656 7985 579,P 1259 6613 8019 3586,P 1287 5213 9921 3476,P 1303 5177 9941 3830,P 1318 6015 8588 734,P 1367 5253 9712 2273,P 1426 6025 8274 1599,P 1458 5185 9613 5068,P 1478 5198 9585 3010,P 1500 6176 8078 2130,P 1519 5729 8463 4185,P 1544 5191 9526 4727,P 1551 4997 9708 1449,P 1570 5735 8383 5131,P 1582 6823 7485 3973,P 1606 6199 7888 3124,P 1671 4912 9749 6079,P 1683 6195 7811 4805,P 1700 4848 9903 1947,P 1725 5706 8280 2142,P 1733 4938 9617 1146,P 1746 6733 7455 3395]
private def c8_5 : List ZigzagEntry := [P 1770 5066 9466 3034,P 1783 5652 8300 3032,P 1791 4925 9614 5714,P 1800 6168 7779 5905,P 1807 5652 8292 4136,P 1880 3260 11844 3983,P 1895 3404 11562 3871,P 1947 2638 12130 7168,P 2003 4037 9694 3105,P 2025 2555 11814 2345,P 2059 3794 9709 2617,P 2084 3827 9610 3105,P 2112 3437 9943 4096,P 2120 3739 9627 5332,P 2130 3679 9683 5040,P 2141 3340 10005 5856,P 2152 3462 9900 4344,P 2160 3386 9940 1538,P 2172 3182 10228 6144,P 2182 3292 10022 3615,P 2223 2043 11903 3072,P 2233 2198 11576 4839,P 2242 2272 11488 5390,P 2276 2147 11258 2362,P 2352 3695 8516 2196,P 2472 1579 12286 7168,P 2492 4235 7823 5938,P 2504 4205 7811 2016,P 2526 1479 12333 7168,P 2613 4071 7671 2646,P 2858 3020 8240 6438,P 3243 4015 6742 6226,P 3299 3435 6996 3186,P 3341 3803 6417 1496,P 3366 4071 6192 4096,P 3377 3995 6236 402,P 3413 3418 6654 3478,P 3429 3755 6300 5155,P 3448 3306 6733 3773,P 3458 3645 6387 3990,P 3466 3198 6918 3043,P 3470 3312 6712 5198,P 3505 3951 6007 637,P 3512 3948 5991 7168,P 3578 4072 5721 2161,P 3857 3201 6078 5087,P 3893 3443 5730 3376,P 4211 2056 7335 4096,P 4224 2259 6973 5432,P 4232 4213 5080 1994,P 4248 2250 6884 4273,P 4329 3695 5198 2749,P 4449 2179 6509 3145,P 4494 3444 5119 5900,P 4578 2305 6231 522,P 4698 3695 4829 1542,P 4945 2970 5208 5787,P 5103 2012 5951 4840,P 5400 3029 4851 2537,P 5438 2561 5224 2277,P 5565 2259 5464 1736,P 5733 1992 5587 2972,P 5992 2693 4749 2184,P 689 5722 11219 2278,P 725 5853 10872 4532,P 754 5740 11022 2668,P 773 6638 9713 649,P 791 5860 10784 1257,P 910 4750 12237 4988,P 1005 6493 8658 4249,P 1053 6309 8766 4112,P 1092 6339 8707 1838,P 1180 5993 8766 7168,P 1196 7124 7741 848,P 1211 5740 9057 2656,P 1237 5981 8658 1956,P 1262 5943 8648 2706,P 1278 5696 8965 3902,P 1301 5689 8948 1377,P 1367 5987 8406 4508,P 1404 5844 8464 2313,P 1440 5853 8393 789,P 1465 5912 8306 5310,P 1519 5563 8794 1917,P 1549 5547 8752 2564,P 1565 6163 7984 2227,P 1591 6743 7519 2192,P 1608 6371 7723 1426,P 1650 6632 7566 4742,P 1675 4967 9618 3290,P 1704 6266 7749 1499,P 1728 5825 8159 3726,P 1954 2718 11934 5607,P 2007 4007 9713 2581,P 2047 2997 10820 7168,P 2057 2929 10873 4752,P 2105 2931 10761 2578,P 2117 3754 9615 3124,P 2128 3932 9529 4262,P 2146 2844 10794 736,P 2231 2284 11493 415,P 2479 4251 7942 412,P 2725 4254 7496 3646,P 3341 3767 6458 7168,P 3462 3932 6193 2906,P 3542 3767 6019 4540,P 4237 2127 7128 4112,P 928 4748 12174 4015,Z 1213 6687 8007 [(F,6357),(T,6441),(F,5946),(T,8004),(F,8003),(T,8009),(F,8007)] 7168,Z 327 8460 10056 [(F,8459),(T,9766),(F,9765),(T,9769),(F,9713),(T,10056)] 17587,Z 227 8964 10087 [(F,8963),(T,10250),(F,10235),(T,10291),(F,10290),(T,10294),(F,10084),(T,10087)] 7168,Z 357 7979 10752 [(F,7978),(T,9775),(F,9633),(T,10755),(F,10752)] 2281,Z 1916 3892 10413 [(F,3882),(T,4092),(F,4086),(T,4212),(F,4175),(T,7178),(F,7128),(T,10417),(F,10412),(T,10413)] 3710,Z 402 7859 10803 [(F,7858),(T,8353),(F,8343),(T,8673),(F,8658),(T,9945),(F,9924),(T,10803)] 3899,Z 74 9971 11215 [(T,10763),(F,10761),(T,10901),(F,10891),(T,10894),(F,10879),(T,11215)] 8280,Z 1000 6660 8504 [(T,6662),(F,6332),(T,6416),(F,5921),(T,7979),(F,7978),(T,8504)] 4941,Z 2202 4163 8845 [(F,4140),(T,7143),(F,7128),(T,9131),(F,8795),(T,8845)] 5285,Z 4241 3859 5345 [(F,3857),(T,3877),(F,2336),(T,5345)] 4588,Z 405 7938 10719 [(F,7838),(T,8333),(F,8331),(T,9948),(F,9927),(T,10719)] 3146,Z 3526 3879 6040 [(F,3053),(T,6056),(F,6054),(T,6060),(F,6040)] 14336,Z 344 8013 10752 [(F,8012),(T,9794),(F,9643),(T,9973),(F,9963),(T,10755),(F,10752)] 13727,Z 2471 4224 8033 [(F,4203),(T,7206),(F,6034),(T,8036),(F,8033)] 16826,Z 2107 3743 9649 [(F,3658),(T,9965),(F,9963),(T,9973),(F,9643),(T,9649)] 983,Z 569 6976 10137 [(F,6974),(T,8976),(F,8766),(T,8857),(F,8847),(T,10137)] 7168,Z 405 7937 10720 [(F,7838),(T,8333),(F,8331),(T,9948),(F,9927),(T,10720)] 5998,Z 943 6488 8866 [(F,6487),(T,6497),(F,6002),(T,8004),(F,8003),(T,8044),(F,8041),(T,8866)] 483,Z 3211 4084 6801 [(F,3873),(T,6876),(F,6846),(T,6851),(F,6801)] 642,Z 3225 3812 6980 [(T,3822),(F,3766),(T,3768),(F,3767),(T,6980)] 1604]
private def c8_6 : List ZigzagEntry := [Z 3216 4069 6774 [(F,3767),(T,6770),(F,6768),(T,6774)] 4096,Z 2365 3799 8362 [(F,3658),(T,8678),(F,8676),(T,8686),(F,8356),(T,8362)] 5690,Z 307 8002 10857 [(T,8004),(F,8003),(T,9785),(F,9729),(T,10857)] 14941,Z 858 5291 11513 [(T,6006),(F,6000),(T,8004),(F,8003),(T,8498),(F,8442),(T,11061),(F,11051),(T,11513)] 5922,Z 655 6003 10965 [(F,6002),(T,8004),(F,8003),(T,9820),(F,9818),(T,9844),(F,9843),(T,10965)] 541,Z 1191 6725 8023 [(F,6395),(T,6416),(F,5921),(T,7923),(F,7921),(T,7977),(F,7973),(T,8023)] 975,Z 4406 3529 5345 [(F,3527),(T,3547),(F,2336),(T,5345)] 9707,Z 149 8665 11240 [(F,8664),(T,10743),(F,10742),(T,11036),(F,10242),(T,10424),(F,10423),(T,11240)] 541,Z 3737 3039 6355 [(F,2998),(T,6001),(F,5943),(T,5944),(F,5860),(T,6355)] 3650,Z 146 9167 10749 [(F,9148),(T,10435),(F,10294),(T,10295),(F,9945),(T,9946),(F,9942),(T,10749)] 1340,Z 252 9076 9767 [(F,9067),(T,10354),(F,10294),(T,10295),(F,10291),(T,10306),(F,9766),(T,9767)] 5447,Z 569 7053 10062 [(T,7179),(F,7178),(T,7252),(F,7251),(T,9253),(F,9148),(T,10435),(F,10309),(T,10319),(F,10263),(T,10266),(F,10056),(T,10062)] 7168,Z 509 6547 11475 [(F,6546),(T,6549),(F,6529),(T,6531),(F,6486),(T,6816),(F,6745),(T,8747),(F,8663),(T,10742),(F,10721),(T,11477),(F,11475)] 2868,Z 139 9076 10833 [(F,9070),(T,9196),(F,9193),(T,9194),(F,9180),(T,9181),(F,9146),(T,10433),(F,10097),(T,10889),(F,10833)] 2342,Z 44 10173 11210 [(F,10167),(T,10377),(F,10374),(T,10500),(F,10480),(T,10481),(F,9180),(T,9181),(F,9146),(T,10433),(F,10418),(T,11210)] 1229,Z 465 7094 11672 [(F,7085),(T,7086),(F,7066),(T,9068),(F,9058),(T,9184),(F,9180),(T,9181),(F,9146),(T,10433),(F,10418),(T,11672)] 1270,Z 410 8726 9627 [(F,8642),(T,9950),(F,9945),(T,9946),(F,9942),(T,9957),(F,9627)] 2396,Z 2735 2337 9651 [(F,2336),(T,6549),(F,6529),(T,6531),(F,6440),(T,9729),(F,9645),(T,9651)] 9767,Z 571 7162 9980 [(T,7168),(F,6984),(T,8986),(F,8776),(T,10063),(F,9979),(T,9980)] 7168,Z 657 6560 10086 [(F,6551),(T,6881),(F,6851),(T,8853),(F,8851),(T,9187),(F,9137),(T,9138),(F,9135),(T,10422),(F,10086)] 2030,Z 2856 3043 8233 [(F,3007),(T,6010),(F,6001),(T,8003),(F,7738),(T,8233)] 370,Z 3316 3535 6768 [(F,3500),(T,3503),(F,3447),(T,3777),(F,3776),(T,6779),(F,6768)] 12472,Z 3479 3049 7134 [(F,3048),(T,3543),(F,3542),(T,4091),(F,4071),(T,4197),(F,4153),(T,7156),(F,7146),(T,7149),(F,7134)] 7168,Z 3530 3849 5999 [(F,3024),(T,3054),(F,2338),(T,5341),(F,5339),(T,6054),(F,5999)] 14651,Z 1910 3895 10474 [(F,3879),(T,4215),(F,4214),(T,7217),(F,7187),(T,10476),(F,10474)] 7168,Z 1055 6675 8396 [(F,6225),(T,6227),(F,5732),(T,7734),(F,7718),(T,8213),(F,8192),(T,8396)] 5872]
private def s8 : List ZigzagEntry := ((c8_0 ++ (c8_1 ++ c8_2)) ++ ((c8_3 ++ c8_4) ++ (c8_5 ++ c8_6)))
private def c9_0 : List ZigzagEntry := [B 6 11747 213243,B 33 11277 93029,B 65 11118 75175,B 90 11101 45056,B 192 10367 71680,B 220 10316 86016,B 294 10151 75263,B 322 10104 28672,B 377 10057 45698,B 422 10033 98163,B 454 10023 11696,B 842 9080 84560,B 870 9029 71005,B 944 8864 28672,B 972 8817 14336,B 1027 8770 41020,B 1072 8746 29853,B 1104 8736 5557,B 1346 8497 30795,B 1406 8449 70006,B 1430 8427 30350,B 1480 8409 33792,B 1625 8347 21504,B 1668 8329 32040,B 1754 8310 21504,B 3191 7198 52493,B 3223 7043 71680,B 3247 7021 41219,B 3325 6827 14336,B 3350 6810 10312,B 3409 6756 21504,B 3461 6737 11264,B 3714 6494 16779,B 3978 6357 22528,B 4909 6034 44240,B 4982 5952 33792,B 5235 5837 28332,A 2267 12292 15700,A 2280 12012 21504,A 2292 11927 22528,A 2318 11403 21504,A 2330 11252 22528,A 2342 11202 25986,A 2367 10907 11264,A 2381 10864 56320,A 2405 10728 22528,A 2430 10675 68437,A 2538 9324 32545,A 2550 9173 34219,A 2562 9123 45056,A 2587 8828 11264,A 2601 8785 56717,A 2625 8649 22528,A 2650 8596 71680,A 2747 8053 45056,A 2759 7971 45056,A 2785 7838 28242,A 2808 7782 44442,A 2899 7587 71680,A 2911 7537 48779,A 2946 7477 48423,A 3016 7407 56555,A 3090 7375 207872,A 3541 4312 68057,A 3553 4154 56320,A 3580 3901 48160,A 3590 3816 45056,A 3616 3683 45056,A 3630 3640 110295,A 3663 3580 100352,A 3752 3007 45056,A 3764 2957 86189,A 3900 2582 123904,A 4461 1346 83968,A 4473 1257 109498,A 4497 1137 71680,A 4621 832 45056,A 5137 277 199856,P 582 5648 12095 368,P 637 5458 12191 1955,P 646 5465 12168 3026,P 676 5420 12202 3159,P 682 5498 11807 2447,P 697 5488 11803 5076,P 710 5584 11559 4166,P 717 5584 11543 2355,P 723 5420 12046 1081,P 751 5462 11727 4776,P 771 5561 11476 3187,P 801 5402 11944 1364,P 928 4750 12172 659,P 962 4702 12205 3529,P 975 4789 11790 2180,P 996 4753 11824 4180,P 1007 4868 11540 1317,P 1023 4853 11520 1930,P 1130 4608 12015 4851,P 1143 4530 12182 2205,P 1167 4623 11813 5740,P 1185 4652 11670 639,P 1196 4566 11791 1917,P 1223 4643 11547 2444,P 1250 4647 11490 2729,P 1277 4597 11506 1517,P 1353 4559 11351 684,P 1416 4569 11145 1103,P 1502 4646 10888 496,P 1580 4568 10873 3414,P 1716 4611 10694 1669,P 1937 2730 11960 2336,P 1951 2666 12045 895,P 1992 2786 11371 5878,P 2029 2581 11737 3077,P 2039 2580 11686 545,P 2066 2730 11155 4832,P 2071 2561 11608 1820,P 2081 2580 11545 4622,P 2104 2578 11504 4940,P 2130 2569 11477 3790,P 2151 2546 11473 2167,P 2227 1936 12095 3918,P 2241 1947 12044 2487,P 2310 2000 11362 570,P 2358 1814 11647 1901,P 2496 1623 11989 1694,P 2531 1640 11793 1737,P 2697 1612 11362 2147,P 561 6691 10536 1579]
private def c9_1 : List ZigzagEntry := [P 682 6032 10802 1706,P 727 6023 10713 221,P 770 5732 11010 2227,P 781 5572 11461 2618,P 797 5546 11466 4782,P 804 5562 11456 2952,P 869 5318 11472 1458,P 1001 5333 10710 2278,P 1135 5278 10263 1377,P 1148 5135 10420 384,P 1157 5068 10535 3316,P 1181 5232 10098 133,P 1197 4981 10465 4874,P 1208 5313 9972 2347,P 1216 5278 9969 5791,P 1221 5038 10289 3220,P 1227 5033 10286 141,P 1234 5014 10290 5916,P 1239 4911 10535 2544,P 1258 5001 10252 3738,P 1263 5028 10227 1515,P 1272 4982 10262 1356,P 1347 5221 9778 5385,P 1383 5132 9782 3820,P 1389 4866 10290 203,P 1420 4869 10229 1515,P 1452 4637 10999 1327,P 1478 4626 10993 2357,P 1503 5008 9788 1397,P 1515 4849 10084 1285,P 1536 5003 9722 2505,P 1554 4866 10013 3548,P 1595 4610 10792 2963,P 1653 4627 10712 2995,P 1732 4628 10674 5163,P 1947 3040 11466 1213,P 2000 3041 11005 3657,P 2012 3030 11001 1817,P 2039 3010 10829 2116,P 2050 3025 10799 2855,P 2061 2987 10814 1130,P 2074 3065 10710 2976,P 2094 3018 10713 3606,P 2119 3022 10684 817,P 2132 2569 11474 3378,P 2152 2709 11012 973,P 2169 2557 11458 1361,P 2258 3500 9178 746,P 2388 2348 10684 244,P 2500 2151 10431 1024,P 2523 2064 10535 1248,P 2640 2010 10225 4481,P 2708 2235 9772 1028,P 2736 2326 9642 1870,P 2856 2319 9529 2107,P 2892 2031 9716 840,P 3268 3315 7300 1292,P 3357 3200 7094 3908,P 721 7020 9502 3845,P 733 6509 9927 4023,P 761 6510 9896 2227,P 780 6230 10209 3280,P 796 6323 10006 7168,P 806 6207 10207 1938,P 933 6438 8998 4444,P 983 6410 8807 4421,P 1004 7030 8212 3343,P 1026 6548 8610 3537,P 1039 6358 8732 340,P 1051 6238 8930 4202,P 1057 6342 8724 1249,P 1067 6235 8919 1264,P 1082 6229 8917 3280,P 1086 6210 8922 2975,P 1093 6197 8929 1809,P 1126 6986 8027 3612,P 1186 5358 9993 3631,P 1233 5303 9926 3141,P 1275 5018 10220 3453,P 1314 4995 10207 2732,P 1388 5329 9588 1829,P 1424 5147 9690 4635,P 1437 4860 10218 2050,P 1460 5122 9674 3515,P 1494 5315 9517 3753,P 1509 5282 9497 4994,P 1517 5252 9514 3356,P 1535 5225 9501 3207,P 1556 5028 9677 4208,P 1572 4979 9707 4128,P 1599 4830 9997 1583,P 1626 5118 9511 1429,P 1649 4863 9914 2018,P 1672 4829 9920 1334,P 1691 4827 9912 2142,P 1718 4864 9882 2100,P 1781 4738 10001 1329,P 1986 4226 9609 3313,P 2038 3560 10002 3959,P 2068 3890 9608 4214,P 2082 3524 9927 5414,P 2089 3512 9927 2894,P 2096 3509 9923 1139,P 2113 3539 9886 2050,P 2131 3349 10011 1639,P 2144 3335 10007 832,P 2166 3195 10220 1441,P 2182 3181 10226 709,P 2244 3818 8944 2752,P 2353 3870 8337 2742,P 2488 4018 8035 963,P 2578 3071 8639 3777,P 2702 3065 8406 1711,P 2740 2353 9606 2235,P 2859 2318 9511 4874,P 2977 2134 9523 3162,P 3228 3665 7165 3404,P 3281 3361 7142 3649,P 3289 3352 7131 2753,P 3303 3294 7190 3837,P 3343 3160 7246 3202,P 3363 3237 7018 2227,P 3375 3204 7023 2347,P 3390 3225 6974 5120,P 3406 3158 7052 3126,P 3427 3157 7018 4366,P 3456 3133 7055 3592,P 3531 3000 6845 3532]
private def c9_2 : List ZigzagEntry := [P 4194 2218 7260 4896,P 4288 2151 6848 1429,P 810 6841 9545 1255,P 1077 6931 8205 2321,P 1102 6647 8384 5378,P 1236 6791 7849 1567,P 1257 6657 7934 4742,P 1271 6680 7903 2767,P 1282 6632 7934 2426,P 1285 6668 7895 4005,P 1297 6651 7900 2703,P 1305 6648 7901 2068,P 1320 6625 7911 1779,P 1396 6486 7830 7168,P 1435 6353 7903 2855,P 1509 5296 9488 1700,P 1557 5229 9474 1024,P 1566 5183 9506 2427,P 1574 5177 9505 1876,P 1597 5171 9493 3151,P 1647 5129 9480 4116,P 1666 5097 9492 2248,P 1681 5087 9493 4017,P 1698 5143 9447 1742,P 1723 5069 9491 3700,P 1771 4974 9557 5125,P 1783 4965 9559 3220,P 1799 4907 9661 2849,P 1817 4931 9581 7168,P 2050 4136 9509 3520,P 2109 3896 9550 2510,P 2153 3687 9662 4471,P 2310 4272 8218 2414,P 2387 3989 8221 2105,P 2493 4080 7925 2412,P 2521 4017 7913 2088,P 2577 3856 7847 2856,P 2691 4297 7570 930,P 2740 3527 7848 1860,P 2856 3075 8206 3392,P 3065 2130 9453 949,P 3297 3470 6959 1957,P 3330 3501 6742 942,P 3339 3428 6794 2520,P 3346 3413 6804 1314,P 3363 3482 6681 2767,P 3373 3464 6676 2276,P 3403 3329 6753 7168,P 3428 3232 6919 2657,P 3446 3209 6922 2010,P 3457 3202 6920 3419,P 3507 3010 6943 3810,P 3614 2947 6661 4096,P 3739 2860 6518 417,P 4209 2355 6941 2719,P 4239 2268 6944 4952,P 4301 2289 6660 631,P 4430 2233 6470 4022,P 4458 2143 6514 714,P 597 5894 11593 3072,P 637 6302 10489 1826,P 661 7352 9458 3200,P 687 6381 10153 3479,P 709 7308 9400 7168,P 759 7191 9401 2127,P 794 6974 9460 4640,P 915 5046 11434 3568,P 928 6263 9292 1639,P 990 7351 8109 1259,P 1042 6421 8660 3113,P 1080 6951 8182 3083,P 1127 7343 7774 7168,P 1143 5768 9302 3718,P 1179 6713 8070 231,P 1215 6629 8070 3966,P 1273 6977 7693 3072,P 1306 6743 7804 5046,P 1375 6320 8066 696,P 1404 7054 7523 1615,P 1442 6381 7867 3689,P 1461 6462 7788 4507,P 1477 5984 8265 2736,P 1502 5982 8243 3600,P 1521 6476 7714 4408,P 1562 5235 9465 1453,P 1587 6464 7661 4861,P 1605 5904 8182 1343,P 1630 6343 7710 2549,P 1652 6336 7695 3533,P 1675 6329 7684 2359,P 1690 5839 8173 1293,P 1703 6340 7668 4322,P 1712 6339 7661 2307,P 1721 5834 8156 3066,P 1731 6317 7668 2443,P 1737 5114 9438 2908,P 1743 5125 9432 2742,P 1761 6276 7688 1482,P 1773 5780 8178 6373,P 1786 6374 7632 2379,P 1793 5065 9459 843,P 1806 5905 8102 3708,P 1811 6314 7643 1570,P 1879 3383 11620 5158,P 1896 3422 11543 930,P 1939 3624 10522 819,P 1951 2843 11679 2046,P 1961 2916 11557 2430,P 1980 2793 11432 998,P 1987 2765 11434 1789,P 1994 2799 11314 4710,P 1997 3377 10393 4586,P 2001 3253 10625 3734,P 2007 2877 11175 770,P 2014 2892 11132 2325,P 2018 2914 11095 985,P 2036 4310 9440 4587,P 2081 4272 9405 3298,P 2124 4053 9441 2030,P 2162 3947 9468 1715,P 2219 2105 11774 1473,P 2225 2089 11766 2397,P 2236 2105 11711 2110,P 2247 2209 11547 728,P 2264 2078 11437 2728,P 2277 2096 11314 1383,P 2312 4326 8181 2207,P 2465 3956 8171 1969]
private def c9_3 : List ZigzagEntry := [P 2493 3937 8076 2757,P 2655 4010 7666 1784,P 2870 3044 8186 3925,P 3065 3344 7667 2508,P 3290 4062 6392 7168,P 3332 3800 6434 1631,P 3356 4067 6221 2550,P 3369 3688 6462 1110,P 3379 3805 6328 3474,P 3406 3959 6209 3059,P 3412 3650 6423 4096,P 3419 3720 6350 2531,P 3433 3633 6419 3764,P 3446 3713 6325 2814,P 3452 3708 6329 4411,P 3463 3747 6290 3200,P 3467 3702 6334 5137,P 3501 4095 5890 2175,P 3507 4070 5893 4904,P 3517 3966 5967 2222,P 3523 4004 5924 7168,P 3547 3828 5926 947,P 3735 2914 6474 4273,P 3857 3075 6204 2132,P 3862 3527 5725 7168,P 3983 3241 5833 3427,P 4195 4298 5190 6826,P 4214 4222 5097 2443,P 4220 4041 5202 4096,P 4228 3918 5325 1864,P 4234 4049 5181 4190,P 4247 3857 5271 4788,P 4293 3843 5143 2893,P 4416 3569 5199 1366,P 4430 2290 6413 923,P 4453 3338 5331 1966,P 4574 2329 6216 4015,P 4607 3235 5233 3334,P 4692 2132 6242 3434,P 4831 2068 6190 313,P 4942 2926 5252 3812,P 4951 2847 5316 2191,P 4989 2834 5234 3402,P 5069 2727 5321 4619,P 5109 2916 5032 4308,P 5214 2096 5747 751,P 5399 1857 6026 3099,P 5405 2564 5290 4935,P 5432 2940 4868 2989,P 5466 2526 5220 1368,P 5545 1857 5815 3396,P 5606 2783 4851 2059,P 5754 1866 5692 1130,P 5811 2663 4861 2354,P 5937 1859 5629 2229,P 524 6143 12080 1156,P 590 5687 11980 577,P 631 5499 12078 2612,P 651 5786 11326 3237,P 675 5522 11764 1817,P 691 6808 9701 2860,P 704 5413 12121 2887,P 716 6789 9657 4204,P 727 5814 10922 2018,P 760 5659 11135 3020,P 779 5524 11505 6844,P 817 6169 10247 2933,P 920 4796 12031 2979,P 938 5095 11257 2091,P 962 4761 11893 677,P 969 4960 11311 1455,P 982 4807 11723 3042,P 996 7014 8250 572,P 1004 4915 11342 1148,P 1016 6478 8657 7168,P 1040 6614 8512 4461,P 1056 6480 8616 1574,P 1076 6333 8715 1423,P 1122 4591 12114 7168,P 1136 4587 12016 6136,P 1153 5974 8962 3951,P 1166 5291 10131 415,P 1182 6069 8713 795,P 1192 5901 8846 4314,P 1210 4897 10640 2926,P 1231 6016 8644 3929,P 1256 5789 8846 2854,P 1269 5817 8775 7168,P 1284 5847 8717 2220,P 1308 5834 8711 2510,P 1318 5700 8928 1283,P 1323 5908 8627 5389,P 1381 5440 9355 3228,P 1411 6422 7866 5387,P 1423 5822 8445 972,P 1435 6300 7958 2153,P 1452 6382 7852 521,P 1473 6262 7990 4502,P 1483 5804 8404 5391,P 1496 5727 8530 3792,P 1508 6524 7699 3145,P 1531 5654 8566 2608,P 1552 5653 8526 4096,P 1569 5719 8398 784,P 1582 5888 8214 394,P 1593 5681 8414 1259,P 1601 5878 8220 3638,P 1609 5540 8709 3968,P 1658 6299 7727 3401,P 1676 5618 8470 3465,P 1686 5686 8318 2409,P 1693 5679 8321 895,P 1713 5782 8217 4193,P 1723 5658 8330 4807,P 1736 5626 8402 2091,P 1745 5657 8317 4096,P 1749 5699 8273 3886,P 1765 5681 8285 2245,P 1771 6267 7692 1037,P 1778 6378 7625 2577,P 1785 6142 7818 2441,P 1792 5523 8595 7168,P 1799 6255 7707 1540,P 1809 5647 8296 3483,P 1817 5187 9387 4096,P 1873 3174 12028 1904,P 1881 3276 11806 4825,P 1891 3466 11503 6367]
private def c9_4 : List ZigzagEntry := [P 1933 2615 12257 2603,P 1941 2854 11692 1575,P 1951 2841 11682 4219,P 1959 2838 11676 1528,P 1979 2555 12068 4823,P 1993 2450 12227 1178,P 2004 2462 12178 7168,P 2014 2938 11077 3455,P 2030 2645 11441 2915,P 2037 2523 11769 7168,P 2043 3140 10599 3082,P 2052 3756 9754 4279,P 2062 3407 10094 1950,P 2072 2414 12101 1222,P 2078 2803 10965 2086,P 2088 2969 10754 6519,P 2095 2806 10924 5232,P 2105 2720 11064 2369,P 2116 3738 9632 417,P 2129 2886 10778 5637,P 2142 3156 10306 1010,P 2148 2889 10747 7168,P 2158 3319 10009 4644,P 2163 3304 10022 3553,P 2169 2660 11077 476,P 2174 2803 10813 3623,P 2178 3382 9934 3040,P 2183 3415 9907 2793,P 2220 1995 12008 2053,P 2237 1947 12048 4681,P 2248 2064 11789 2741,P 2264 1840 12071 2927,P 2295 2207 11094 5120,P 2313 1810 11859 7168,P 2352 1744 11874 2459,P 2467 3293 8735 5488,P 2476 1620 12194 3072,P 2485 1624 12062 1193,P 2497 1527 12224 6121,P 2515 2932 9005 548,P 2529 1964 10630 3990,P 2534 1482 12274 4068,P 2607 3751 7874 3144,P 2702 2954 8512 2389,P 2738 3364 8018 1281,P 2861 2700 8566 457,P 2898 3405 7755 3476,P 3009 2814 8225 1937,P 3296 3427 7003 3500,P 3344 3434 6787 1667,P 3360 3905 6293 1028,P 3386 3318 6809 4325,P 3439 3772 6289 1471,P 3468 3287 6748 2804,P 3490 4361 5775 1969,P 3499 4115 5882 3104,P 3570 2902 6819 3864,P 3743 2819 6564 2857,P 3899 3406 5752 1024,P 4199 4359 5079 2702,P 4204 2124 7270 6491,P 4209 4202 5126 7168,P 4215 4100 5173 2412,P 4221 4080 5173 4756,P 4229 2257 6964 3064,P 4238 2226 6994 2672,P 4246 4327 4970 5791,P 4257 2004 7200 3755,P 4286 4358 4907 2640,P 4323 2210 6698 2339,P 4418 3412 5340 3538,P 4450 2302 6383 766,P 4494 2195 6368 2086,P 4574 2349 6201 2904,P 4607 2359 6156 597,P 4831 2094 6164 7168,P 4948 2841 5333 2254,P 4989 2203 5865 2272,P 5070 2719 5328 1688,P 5075 2723 5296 3961,P 5396 2365 5554 1746,P 5401 2543 5340 633,P 5410 2281 5560 6448,P 5466 2932 4814 4794,P 5544 2149 5529 7168,P 5732 2007 5574 6831,P 5866 2694 4784 892,P 5992 3125 4592 6038,P 687 7124 9528 3836,P 716 7261 9417 412,P 761 7050 9446 275,P 781 6716 9628 2184,P 818 6729 9587 1721,P 930 7013 8422 3726,P 976 5207 10886 2273,P 997 4743 11834 2869,P 1009 5272 10739 3053,P 1050 6396 8685 2590,P 1073 5180 10739 6128,P 1092 5081 10834 5063,P 1133 4497 12337 4096,P 1144 4586 11995 3870,P 1155 5900 9051 1810,P 1187 4954 10549 6255,P 1209 5873 8841 2765,P 1222 5294 9940 2236,P 1236 5985 8655 1731,P 1261 5219 9940 3394,P 1288 5844 8717 2113,P 1308 5181 9936 1610,P 1320 6713 7823 1230,P 1374 6313 8084 3072,P 1435 5227 9601 4656,P 1462 5183 9610 2247,P 1479 5829 8381 1964,P 1501 5985 8240 730,P 1523 5000 9763 2145,P 1545 6202 7936 3655,P 1551 4993 9712 4895,P 1571 5721 8391 5007,P 1583 5713 8387 840,P 1609 4973 9686 4587,P 1672 4992 9592 4447,P 1687 5110 9466 1771,P 1702 6674 7500 583,P 1726 5710 8275 4215,P 1733 6197 7786 5359,P 1747 5767 8216 4508]
private def c9_5 : List ZigzagEntry := [P 1770 4948 9584 4950,P 1785 4953 9579 4279,P 1793 5611 8389 340,P 1801 4933 9587 3228,P 1808 5168 9396 3032,P 1885 3266 11814 4823,P 1896 3478 11487 2245,P 1947 2913 11576 2329,P 2005 4076 9668 4666,P 2029 2480 11908 3072,P 2061 3785 9722 3939,P 2085 4251 9417 6756,P 2113 2560 11500 5827,P 2121 3754 9611 1532,P 2133 3821 9565 2183,P 2142 3718 9626 2504,P 2153 3796 9565 3516,P 2160 2683 11030 2737,P 2173 2686 11020 6982,P 2182 3177 10227 1102,P 2228 1972 12009 457,P 2234 1972 11989 4180,P 2242 2226 11539 2932,P 2276 3265 9337 2410,P 2414 2286 10695 4756,P 2473 1556 12322 7168,P 2496 3980 8019 2402,P 2505 3000 8954 1974,P 2527 1958 10654 3072,P 2634 2286 9903 1449,P 2860 3862 7560 7168,P 3283 3963 6493 2919,P 3301 3455 6974 5644,P 3342 3821 6402 5724,P 3368 3469 6681 2795,P 3384 3479 6650 6507,P 3414 3409 6664 4096,P 3429 3418 6637 1947,P 3449 3206 6922 3068,P 3459 3314 6717 3298,P 3468 3194 6922 2090,P 3486 4302 5821 4796,P 3506 2939 7013 1309,P 3514 3927 6023 6947,P 3578 3031 6670 3727,P 3858 3531 5733 2496,P 3899 2945 6213 7168,P 4211 4101 5192 7168,P 4224 2250 6983 1853,P 4233 2201 7016 3434,P 4249 2278 6848 5739,P 4411 3513 5287 1715,P 4450 3477 5194 5675,P 4515 3392 5150 3050,P 4579 2278 6246 1429,P 4719 1976 6362 5274,P 4949 2860 5308 5598,P 5109 2714 5234 3766,P 5401 2303 5575 3793,P 5439 3444 4614 4444,P 5601 1860 5784 1168,P 5810 3239 4566 5251,P 6062 2066 5423 1710,P 690 5943 10869 4513,P 727 6813 9612 2763,P 755 5740 11021 7168,P 773 6721 9630 2504,P 791 5740 10994 3776,P 930 5127 11219 1268,P 1010 6483 8658 1449,P 1054 6308 8766 1966,P 1140 5368 10199 2865,P 1181 4485 12203 3072,P 1197 5968 8759 1956,P 1214 5368 9912 4303,P 1239 5980 8658 7168,P 1266 5703 8975 6797,P 1279 6609 7988 3163,P 1306 5906 8641 3798,P 1367 6019 8388 1737,P 1415 6950 7579 3758,P 1443 5811 8429 2091,P 1470 6920 7554 1968,P 1520 5987 8204 5751,P 1555 5943 8193 1653,P 1566 6716 7566 2426,P 1591 5962 8163 5710,P 1621 6654 7579 2499,P 1652 6123 7984 3038,P 1679 5809 8200 3393,P 1706 6149 7861 5342,P 1738 5820 8159 3442,P 1956 2840 11677 3899,P 2024 2679 11419 3220,P 2047 2737 11212 3394,P 2058 2984 10817 7168,P 2108 2906 10779 6431,P 2118 3767 9607 1905,P 2131 3765 9595 3072,P 2156 3722 9609 3855,P 2240 4010 8752 4604,P 2490 1560 12136 7168,P 2725 2933 8464 3559,P 3378 3785 6354 3229,P 3488 4248 5860 7168,P 3579 3826 5863 2030,P 4239 2126 7128 263,P 1886 3120 12174 633,Z 297 8057 10876 [(F,8055),(T,9837),(F,9834),(T,10164),(F,10134),(T,10926),(F,10876)] 3889,Z 2482 4043 8033 [(F,3833),(T,3868),(F,3538),(T,3558),(F,3062),(T,6065),(F,6034),(T,8036),(F,8033)] 518,Z 227 8810 10241 [(F,8794),(T,10291),(F,10290),(T,10294),(F,10238),(T,10241)] 12683,Z 993 6687 8502 [(F,6357),(T,6441),(F,5946),(T,8004),(F,8003),(T,8504),(F,8502)] 2227,Z 1906 4164 10341 [(F,4140),(T,9180),(F,9054),(T,10341)] 22593,Z 1851 4190 10894 [(T,4210),(F,4208),(T,7211),(F,7191),(T,9193),(F,9158),(T,10445),(F,10109),(T,10901),(F,10891),(T,10894)] 3754,Z 1163 6061 8803 [(F,6035),(T,8037),(F,8027),(T,8029),(F,7978),(T,8803)] 6627,Z 159 9145 10743 [(F,9130),(T,10421),(F,10295),(T,11087),(F,11031),(T,11034),(F,10824),(T,10826),(F,10742),(T,10743)] 3952,Z 2201 3894 9126 [(T,4104),(F,4092),(T,4218),(F,4175),(T,7178),(F,7123),(T,9126)] 3458,Z 2191 4210 9013 [(F,4129),(T,9137),(F,9011),(T,9013)] 5346,Z 1949 3758 10298 [(F,3742),(T,10244),(F,10242),(T,10298)] 5146,Z 3231 3978 6799 [(F,3742),(T,6745),(F,6743),(T,6799)] 27317,Z 1254 5936 8661 [(F,5837),(T,7839),(F,7838),(T,8333),(F,8331),(T,8661)] 7168,Z 2223 3815 8985 [(F,3759),(T,3769),(F,3767),(T,6770),(F,6768),(T,6984),(F,6983),(T,8985)] 3969,Z 1006 6677 8471 [(F,5837),(T,7839),(F,7838),(T,8417),(F,8415),(T,8471)] 14336,Z 2222 3825 8985 [(F,3767),(T,6770),(F,6768),(T,6984),(F,6983),(T,8985)] 9469,Z 215 7979 11521 [(F,7978),(T,9775),(F,9717),(T,11521)] 730,Z 1905 4151 10354 [(F,4149),(T,7152),(F,7149),(T,9151),(F,9025),(T,10322),(F,10319),(T,10354)] 1721,Z 855 6976 8850 [(F,6974),(T,8976),(F,8766),(T,8857),(F,8847),(T,8850)] 16384,Z 1338 6440 8024 [(F,5945),(T,6001),(F,5999),(T,8001),(F,7998),(T,7999),(F,7989),(T,8024)] 2740]
private def c9_6 : List ZigzagEntry := [Z 2690 3558 8033 [(F,3062),(T,6065),(F,6034),(T,8036),(F,8033)] 13502,Z 53 10553 10753 [(T,11345),(F,11342),(T,11343),(F,10762),(T,10763),(F,10753)] 7168,Z 144 8615 11363 [(F,8614),(T,10244),(F,10242),(T,10424),(F,10421),(T,11363)] 7168,Z 1191 6745 7989 [(F,6743),(T,6799),(F,6469),(T,6484),(F,5989),(T,5990),(F,5987),(T,7989)] 2126,Z 1223 6796 7862 [(F,6740),(T,6765),(F,6681),(T,6684),(F,6354),(T,6355),(F,5860),(T,7862)] 473,Z 4406 3527 5347 [(T,3547),(F,2336),(T,5347)] 12930,Z 3261 4087 6537 [(T,4089),(F,3548),(T,6551),(F,6531),(T,6537)] 1817,Z 875 7129 8678 [(F,7128),(T,9137),(F,8955),(T,8957),(F,8663),(T,8678)] 2081,Z 3208 4043 6856 [(F,3832),(T,6835),(F,6821),(T,6856)] 16332,Z 1213 6691 8003 [(F,6360),(T,6500),(F,6494),(T,6496),(F,6001),(T,8003)] 5589,Z 1207 6849 7870 [(F,6799),(T,8801),(F,8471),(T,8473),(F,8417),(T,8448),(F,7953),(T,7954),(F,7870)] 94,Z 1984 4073 9729 [(F,4038),(T,4040),(F,3830),(T,3833),(F,3776),(T,6779),(F,6440),(T,9729)] 5306,Z 1915 3759 10550 [(F,3758),(T,3777),(F,3776),(T,6779),(F,6776),(T,6986),(F,6984),(T,7166),(F,4163),(T,4218),(F,4209),(T,7212),(F,7211),(T,9283),(F,9263),(T,10550)] 494,Z 720 6816 9619 [(F,6745),(T,8747),(F,8663),(T,9950),(F,9948),(T,9949),(F,9619)] 6776,Z 586 7133 9963 [(F,7007),(T,7010),(F,7009),(T,7011),(F,6745),(T,8747),(F,8663),(T,9950),(F,9948),(T,9963)] 3635,Z 590 7010 10040 [(F,6799),(T,8801),(F,8798),(T,10085),(F,10025),(T,10040)] 2184,Z 826 6986 9251 [(F,6984),(T,7166),(F,7157),(T,7192),(F,7066),(T,9068),(F,9058),(T,9254),(F,9250),(T,9251)] 4452,Z 401 8643 9724 [(T,9930),(F,9928),(T,9949),(F,9948),(T,9963),(F,9960),(T,9970),(F,9640),(T,9724)] 8758,Z 159 9054 10806 [(F,9019),(T,11098),(F,11027),(T,11031),(F,10737),(T,10742),(F,10721),(T,10806)] 4563,Z 474 7091 11214 [(F,7061),(T,9063),(F,9061),(T,9187),(F,9137),(T,9138),(F,9135),(T,11214)] 5138,Z 3311 3494 6846 [(F,3489),(T,3819),(F,3818),(T,6821),(F,6811),(T,6846)] 11679,Z 59 10480 10759 [(T,10481),(F,10471),(T,11263),(F,11228),(T,11690),(F,11508),(T,11511),(F,10839),(T,10841),(F,10757),(T,10759)] 5209,Z 2478 4126 8061 [(F,4125),(T,4140),(F,4139),(T,7149),(F,7023),(T,9025),(F,8485),(T,8550),(F,8055),(T,8061)] 10924,Z 750 6428 9946 [(F,6344),(T,8676),(F,8673),(T,9960),(F,9945),(T,9946)] 4104,Z 1844 3565 11728 [(F,3549),(T,4215),(F,4214),(T,7217),(F,7187),(T,11268),(F,11266),(T,11728)] 7168]
private def s9 : List ZigzagEntry := ((c9_0 ++ (c9_1 ++ c9_2)) ++ ((c9_3 ++ c9_4) ++ (c9_5 ++ c9_6)))
private def c10_0 : List ZigzagEntry := [B 8 11741 176843,B 35 11276 90112,B 67 11116 122306,B 169 10583 224800,B 194 10361 162752,B 222 10314 64512,B 296 10149 70248,B 324 10103 56320,B 384 10050 72706,B 424 10032 53033,B 819 9296 250880,B 844 9074 64512,B 872 9027 35840,B 946 8862 35840,B 974 8816 20456,B 1034 8763 28672,B 1074 8745 21822,B 1325 8560 131626,B 1348 8496 33097,B 1408 8443 30346,B 1433 8426 31676,B 1482 8408 14336,B 1627 8346 44120,B 1670 8328 11264,B 1759 8308 22528,B 3193 7196 67584,B 3225 7037 28672,B 3250 7020 34744,B 3327 6825 14336,B 3387 6777 69733,B 3411 6755 17408,B 3691 6558 73734,B 3721 6487 22528,B 3982 6354 22528,B 4918 6008 35840,B 4984 5946 28672,B 5326 5816 11264,A 2271 12140 1179,A 2281 12007 21504,A 2293 11925 36597,A 2319 11398 22528,A 2331 11243 11264,A 2345 11200 52201,A 2368 10902 7576,A 2394 10776 35119,A 2406 10726 22528,A 2441 10666 41438,A 2539 9319 35840,A 2551 9164 22528,A 2565 9121 91199,A 2588 8823 11264,A 2614 8697 35840,A 2626 8647 22528,A 2661 8587 51746,A 2748 8051 97008,A 2762 7964 43481,A 2786 7833 11264,A 2811 7775 20540,A 2900 7578 56320,A 2914 7535 100352,A 2947 7475 64512,A 3019 7405 118549,A 3100 7373 389120,A 3544 4237 34656,A 3554 4152 98150,A 3581 3887 45056,A 3593 3798 45056,A 3617 3678 45418,A 3642 3609 112640,A 3666 3578 217513,A 3753 2998 22528,A 3767 2955 114688,A 3901 2573 56320,A 4462 1337 136680,A 4474 1252 78848,A 4498 1135 75275,A 4642 783 115757,A 5221 196 188674,P 587 5632 12171 4828,P 637 5483 12095 677,P 646 5467 12167 2173,P 676 5489 11843 3486,P 686 5504 11793 526,P 703 5588 11592 263,P 711 5468 11823 5548,P 719 5461 11807 2196,P 725 5531 11595 4173,P 755 5422 11971 2028,P 771 5564 11473 5001,P 803 5416 11919 613,P 930 4789 12042 1603,P 962 4779 11833 3341,P 976 4785 11792 1326,P 997 4869 11558 2388,P 1008 4708 12045 1024,P 1026 4738 11773 2021,P 1130 4612 12009 2749,P 1144 4529 12182 2421,P 1173 4643 11724 116,P 1186 4569 11804 794,P 1200 4473 12182 1179,P 1226 4633 11551 719,P 1251 4618 11516 789,P 1280 4568 11560 2775,P 1357 4645 11205 343,P 1420 4633 11030 2855,P 1503 4430 11824 2198,P 1621 4427 11611 1731,P 1875 3110 12221 1365,P 1941 2651 12095 2205,P 1955 2662 12044 2604,P 1993 2565 11954 3015,P 2032 2715 11292 1825,P 2041 2495 11827 2167,P 2067 2715 11169 5343,P 2072 2630 11381 3857,P 2081 2581 11544 930,P 2108 2550 11520 2296,P 2134 2561 11478 1564,P 2156 2410 11929 694,P 2227 1941 12085 4660,P 2241 1948 12043 2715,P 2311 1866 11789 1024,P 2358 1860 11582 1389,P 2497 1646 11954 1107,P 2541 1623 11737 969,P 2698 1611 11362 4451,P 588 6026 11470 524]
private def c10_1 : List ZigzagEntry := [P 689 6027 10796 3998,P 729 5978 10745 1370,P 774 5577 11463 2428,P 782 5557 11470 1946,P 797 5549 11465 2167,P 806 5547 11461 3489,P 873 5331 11460 1021,P 1011 5313 10711 2670,P 1135 5298 10247 1212,P 1149 5100 10469 1471,P 1157 5113 10434 504,P 1182 5033 10430 2236,P 1198 5014 10416 1252,P 1209 5154 10130 2826,P 1217 5034 10304 3905,P 1221 5263 9972 3297,P 1229 4981 10343 2294,P 1235 5021 10287 817,P 1244 5158 10037 3193,P 1259 5026 10231 2493,P 1264 4948 10340 2218,P 1276 5010 10225 2141,P 1351 5232 9754 1258,P 1386 4872 10290 2821,P 1394 4866 10285 1826,P 1420 5074 9804 2294,P 1453 4622 11008 3654,P 1483 4608 10999 2317,P 1503 5015 9779 1300,P 1518 4837 10094 2117,P 1537 4857 10031 3176,P 1560 4653 10789 1810,P 1596 4611 10790 1784,P 1666 4613 10713 3340,P 1735 4625 10674 1666,P 1949 3064 11456 2615,P 2003 3037 11005 289,P 2013 3019 11006 3186,P 2039 3069 10792 1348,P 2052 3038 10790 1288,P 2066 3536 9962 507,P 2075 3010 10745 1243,P 2098 2971 10745 1751,P 2119 3031 10680 3441,P 2132 2734 11012 3659,P 2153 2546 11471 2198,P 2170 2558 11456 1601,P 2276 3440 9054 3654,P 2420 1850 11474 652,P 2503 2227 10308 4499,P 2523 2088 10469 2453,P 2696 2275 9813 1816,P 2713 2212 9782 3348,P 2739 2310 9639 7168,P 2857 2308 9530 5190,P 2898 2031 9701 3094,P 3276 3324 7214 1954,P 682 7134 9521 1639,P 723 6829 9607 2619,P 733 6524 9915 2042,P 766 6232 10221 3645,P 782 6217 10216 3252,P 800 6225 10203 2812,P 812 6218 10201 5341,P 967 7260 8166 1897,P 989 7065 8230 2620,P 1005 6362 8792 911,P 1030 6855 8286 4096,P 1040 6333 8751 4246,P 1051 6244 8926 3158,P 1058 6225 8930 2966,P 1068 6185 8961 2393,P 1083 6185 8946 4775,P 1087 6208 8923 1556,P 1098 6198 8925 2294,P 1151 5313 10212 2151,P 1202 5320 9996 2311,P 1235 5317 9915 3689,P 1286 5026 10206 2031,P 1319 4990 10209 3164,P 1389 5326 9589 2505,P 1425 5144 9691 2653,P 1437 5145 9678 3573,P 1460 5123 9673 2719,P 1496 5305 9524 2281,P 1510 5258 9520 4096,P 1519 5023 9746 5162,P 1536 5200 9524 1559,P 1558 5025 9677 1134,P 1583 4834 10003 2805,P 1602 4841 9993 2016,P 1628 5026 9607 2644,P 1656 4976 9624 6352,P 1675 4835 9915 1437,P 1701 5010 9573 2267,P 1736 4831 9886 5118,P 1781 4743 9996 1241,P 1987 4110 9687 5609,P 2047 3533 10003 702,P 2068 3896 9605 4300,P 2082 3527 9924 4216,P 2089 3513 9926 2084,P 2098 3511 9920 4200,P 2114 3534 9888 1378,P 2134 3344 10011 2877,P 2145 3213 10218 3291,P 2169 3202 10210 2548,P 2183 3201 10205 2081,P 2246 3818 8942 4835,P 2353 3890 8322 1354,P 2488 4021 8032 4439,P 2606 3069 8613 3407,P 2706 2352 9689 810,P 2771 2358 9566 577,P 2864 2291 9512 2233,P 2979 2129 9523 4006,P 3234 3638 7190 1966,P 3281 3439 7020 2604,P 3294 3303 7184 1725,P 3313 3229 7254 3659,P 3343 3186 7177 1418,P 3364 3229 7023 3509,P 3376 3203 7023 4670,P 3392 3215 6983 3634,P 3410 3153 7053 1327,P 3428 3122 7142 1779,P 3479 2941 7251 4096,P 3533 2729 7260 3417]
private def c10_2 : List ZigzagEntry := [P 4195 2225 7251 1997,P 4288 2155 6844 2970,P 1063 6931 8219 995,P 1086 6674 8377 3764,P 1103 6646 8384 1790,P 1237 6795 7844 466,P 1258 6673 7917 2793,P 1274 6764 7815 1861,P 1282 6668 7898 3163,P 1286 6666 7896 7168,P 1297 6658 7893 4658,P 1306 6648 7899 1095,P 1321 6621 7925 4075,P 1397 6463 7851 7168,P 1448 5273 9562 971,P 1517 5259 9507 2801,P 1558 5229 9473 2245,P 1567 5185 9504 2100,P 1580 5196 9480 3052,P 1598 5011 9661 2052,P 1647 5130 9478 6207,P 1669 5092 9494 3593,P 1685 5087 9490 2336,P 1700 5133 9453 3061,P 1729 4991 9564 2497,P 1772 4967 9564 3878,P 1784 4905 9666 1638,P 1799 4960 9560 1961,P 2004 4274 9557 2043,P 2051 4136 9508 1931,P 2114 3866 9556 4380,P 2157 3765 9578 1372,P 2318 4200 8220 1024,P 2393 4072 8165 2863,P 2501 4029 7935 1024,P 2529 4274 7724 3512,P 2596 3800 7843 483,P 2694 4266 7565 3599,P 2740 3533 7844 1858,P 2856 3561 7720 692,P 3080 2115 9453 3158,P 3299 3481 6945 2329,P 3332 3495 6739 5177,P 3342 3411 6807 3663,P 3348 3387 6840 5104,P 3364 3482 6680 4401,P 3375 3356 6788 5443,P 3416 3309 6767 2276,P 3429 3221 6924 1363,P 3448 3200 6927 1813,P 3459 3185 6938 3073,P 3507 3033 6930 2550,P 3614 2948 6660 766,P 3739 2870 6510 4941,P 4223 2317 6929 2681,P 4247 2340 6794 2565,P 4329 2233 6660 2748,P 4454 2143 6520 6144,P 4515 1866 6931 2328,P 597 5897 11592 1547,P 637 5761 11416 3450,P 666 7359 9429 4959,P 700 7367 9394 7168,P 712 6297 10183 2763,P 767 7230 9389 1441,P 802 6967 9459 2283,P 915 6269 9305 7168,P 937 6278 9248 2048,P 991 7350 8109 4684,P 1042 6610 8513 4664,P 1085 7187 8102 3021,P 1128 7344 7772 3015,P 1143 5796 9232 957,P 1181 7301 7656 4878,P 1221 6619 8079 3127,P 1278 6599 8006 3756,P 1309 7133 7619 477,P 1386 6300 8049 687,P 1424 6523 7779 1263,P 1446 6477 7788 1781,P 1461 6406 7816 3819,P 1483 6460 7776 2128,P 1504 5354 9465 3206,P 1523 6467 7722 3330,P 1563 6427 7693 4096,P 1590 6226 7882 3085,P 1605 5909 8177 1252,P 1635 5314 9402 3500,P 1654 6220 7809 720,P 1679 5830 8179 919,P 1691 5824 8178 795,P 1706 5134 9443 1865,P 1712 6423 7625 2176,P 1722 5833 8156 312,P 1731 5918 8115 3027,P 1737 5913 8115 4141,P 1743 5194 9402 1493,P 1762 5779 8185 7168,P 1776 5210 9389 1987,P 1787 6123 7882 2710,P 1793 5093 9431 5525,P 1806 6256 7703 2220,P 1814 5078 9434 7168,P 1880 3372 11648 5335,P 1926 2830 11826 6128,P 1944 2888 11623 1320,P 1953 2927 11551 4039,P 1962 2915 11557 4738,P 1980 3294 10625 3434,P 1987 3260 10642 3185,P 1994 2804 11304 2854,P 1998 2780 11357 4865,P 2002 3923 9823 3755,P 2010 2894 11134 6326,P 2015 3957 9755 2733,P 2018 2929 11080 2416,P 2036 4311 9439 3220,P 2083 4075 9468 1957,P 2125 4057 9439 3072,P 2165 4022 9431 745,P 2219 2110 11764 3903,P 2227 3624 9232 1614,P 2239 2116 11689 559,P 2247 2096 11718 5034,P 2264 2084 11422 2629,P 2278 4360 8255 3020,P 2314 4360 8153 52,P 2472 4366 7884 4096]
private def c10_3 : List ZigzagEntry := [P 2526 4360 7686 4096,P 2731 4175 7526 3443,P 2877 3535 7683 1356,P 3115 3308 7667 1066,P 3293 4007 6425 2881,P 3334 3863 6384 3103,P 3358 3855 6341 3968,P 3370 3828 6321 3660,P 3380 3845 6301 7168,P 3407 3734 6343 2625,P 3412 3665 6408 3764,P 3419 3766 6304 7168,P 3433 3636 6418 3886,P 3446 3923 6205 3413,P 3453 3636 6400 3282,P 3463 3942 6176 5038,P 3467 3624 6403 3370,P 3502 4022 5940 7168,P 3508 4063 5898 4733,P 3518 3949 5983 1223,P 3524 3929 6014 4889,P 3570 3838 5892 4342,P 3737 3530 5864 446,P 3858 3065 6204 2481,P 3863 3523 5728 3838,P 4004 3002 6127 1024,P 4195 4267 5211 2441,P 4215 3968 5284 1464,P 4223 3950 5282 2174,P 4228 3950 5272 2898,P 4234 3950 5266 2096,P 4249 3842 5284 3693,P 4301 3800 5149 1084,P 4417 3424 5329 2200,P 4430 2324 6393 3475,P 4454 3340 5323 1312,P 4575 3234 5306 2177,P 4607 3241 5227 2512,P 4692 3341 5033 317,P 4914 2943 5306 1561,P 4944 2208 5969 7168,P 4951 2307 5856 5716,P 5010 2811 5236 747,P 5070 2309 5736 7168,P 5109 2745 5203 3191,P 5214 2691 5152 3345,P 5399 2306 5577 4740,P 5405 2275 5579 4546,P 5433 1863 5935 3548,P 5481 1612 6394 1382,P 5550 2095 5567 5034,P 5621 1831 5788 4828,P 5754 1643 6190 6855,P 5816 1626 6163 4941,P 5942 1702 5851 3054,P 525 6793 11048 284,P 591 5605 12240 2390,P 636 5440 12257 2190,P 651 5938 11079 5548,P 675 5395 12272 5675,P 694 6149 10550 1826,P 705 5823 10975 3251,P 717 5419 12058 5124,P 727 6016 10720 1170,P 760 5708 11044 1725,P 782 5521 11506 2302,P 866 4908 12194 808,P 920 4786 12062 2471,P 953 4693 12259 3792,P 964 4761 11888 2376,P 971 4802 11746 2397,P 983 6153 9252 5121,P 996 4802 11650 2548,P 1009 5248 10770 916,P 1018 6182 9056 4906,P 1041 6429 8653 5968,P 1058 6113 9167 2387,P 1080 6156 9005 4292,P 1128 4518 12259 3376,P 1136 4593 12008 5115,P 1153 5063 10543 3221,P 1167 4582 11878 5524,P 1183 6069 8712 3234,P 1195 6808 7922 1264,P 1214 6082 8626 2319,P 1231 4621 11556 1312,P 1259 5937 8653 1200,P 1276 5731 8932 3064,P 1287 5994 8601 1779,P 1309 5971 8601 3084,P 1318 4587 11482 1032,P 1323 5839 8705 5875,P 1388 6491 7837 4277,P 1414 6952 7580 1977,P 1424 6284 8018 732,P 1439 5760 8566 1652,P 1453 5493 9021 503,P 1473 5516 8954 1109,P 1485 5884 8322 3137,P 1499 6173 8085 1770,P 1509 6182 8041 2262,P 1531 6750 7583 4725,P 1554 6443 7699 1613,P 1571 6157 7983 2701,P 1583 6152 7976 5470,P 1594 5690 8404 1777,P 1604 6372 7724 1685,P 1626 5832 8225 5231,P 1662 6171 7866 1781,P 1681 6119 7965 1473,P 1687 6288 7725 3071,P 1698 5777 8243 3568,P 1714 6155 7843 2530,P 1725 5663 8323 3058,P 1736 5772 8208 4693,P 1745 5621 8401 4362,P 1757 5499 8634 2213,P 1765 6255 7734 1009,P 1772 5605 8425 2066,P 1779 5622 8380 2005,P 1786 5760 8212 2855,P 1793 5877 8123 4557,P 1800 5674 8273 3282,P 1811 6371 7620 5742,P 1818 4964 9547 7168,P 1874 3146 12096 4045,P 1881 3304 11736 3615,P 1893 3749 11086 2416]
private def c10_4 : List ZigzagEntry := [P 1933 2609 12272 1493,P 1942 2882 11647 2890,P 1951 2615 12192 3072,P 1959 2827 11687 1545,P 1983 3955 9867 5948,P 1993 2455 12217 3529,P 2005 3337 10428 5791,P 2018 2841 11208 695,P 2030 2498 11871 1772,P 2038 3133 10645 494,P 2043 2498 11816 3341,P 2053 2882 10945 1985,P 2062 2659 11327 6799,P 2073 3480 9983 3882,P 2078 3293 10183 1680,P 2088 2727 11086 2549,P 2097 3460 9958 6369,P 2105 3669 9726 6317,P 2119 3840 9569 5467,P 2130 2886 10775 1531,P 2144 2838 10801 3754,P 2148 3156 10303 3981,P 2159 2907 10717 5790,P 2164 3393 9935 7168,P 2169 3397 9925 5312,P 2174 2876 10749 5828,P 2179 3376 9939 3447,P 2183 3332 9990 6391,P 2222 1909 12227 1795,P 2237 2008 11931 2363,P 2248 2113 11684 5952,P 2270 1740 12266 7168,P 2301 3274 9249 5782,P 2316 1702 12249 2221,P 2352 1820 11657 2979,P 2468 3313 8714 972,P 2476 1624 12188 3343,P 2486 1600 12096 784,P 2498 1563 12088 633,P 2515 2975 8962 1725,P 2529 1990 10585 1124,P 2541 1989 10509 991,P 2613 2910 8700 3540,P 2706 3434 8023 5501,P 2738 4058 7577 2815,P 2861 2009 9817 2337,P 2898 3413 7747 2520,P 3009 2985 8130 3240,P 3301 3417 7007 1856,P 3346 3406 6808 3043,P 3361 4304 6112 358,P 3397 3436 6656 6589,P 3441 3319 6725 713,P 3469 3376 6649 1026,P 3492 4359 5766 4466,P 3500 4236 5799 3232,P 3578 2819 6894 3091,P 3743 3351 6020 7168,P 4004 3001 6128 3072,P 4200 4354 5080 5174,P 4204 2128 7264 1684,P 4212 2109 7220 1685,P 4215 4099 5174 4920,P 4221 2099 7194 1357,P 4231 2123 7139 4112,P 4240 2178 7049 2779,P 4246 4336 4966 2982,P 4257 1989 7220 3476,P 4286 3905 5124 2529,P 4323 2211 6697 4395,P 4419 3433 5311 3262,P 4452 3317 5367 3968,P 4494 3323 5240 3278,P 4574 3194 5361 4345,P 4607 3153 5362 3463,P 4906 3070 5247 1102,P 4948 2826 5353 3161,P 4989 2953 5115 2919,P 5072 2722 5320 1336,P 5081 2288 5716 1230,P 5396 2364 5555 4805,P 5402 1844 6033 5609,P 5411 3497 4617 2274,P 5481 2918 4813 4935,P 5545 2859 4813 2233,P 5733 2707 4872 2508,P 5866 1975 5503 2738,P 576 5941 11566 2321,P 692 5714 11223 923,P 727 6878 9580 2917,P 765 6490 9903 3773,P 800 6645 9685 2833,P 860 4882 12330 1780,P 931 5074 11327 369,P 977 4951 11328 5774,P 997 4738 11844 3185,P 1013 6345 8793 6144,P 1053 5283 10689 3629,P 1077 5176 10739 4513,P 1093 4782 11538 5226,P 1134 6078 8920 938,P 1148 5071 10540 5568,P 1164 4467 12333 7168,P 1194 6719 8025 6346,P 1212 6667 8041 4573,P 1223 5291 9941 1608,P 1238 5984 8655 2611,P 1261 4640 11483 4428,P 1288 5091 10042 7168,P 1310 5781 8790 4383,P 1322 5175 9933 5068,P 1383 7290 7460 622,P 1438 5857 8393 4425,P 1468 5175 9613 2100,P 1486 5124 9664 2527,P 1503 5268 9528 3332,P 1524 5009 9751 5636,P 1545 5934 8204 1417,P 1552 5209 9495 7168,P 1573 6229 7887 2757,P 1588 4996 9672 6869,P 1651 5730 8302 3792,P 1674 5002 9585 4158,P 1688 4987 9588 5339,P 1703 5728 8280 3330,P 1727 4908 9697 5478,P 1734 6731 7464 4849,P 1747 4943 9603 5064]
private def c10_5 : List ZigzagEntry := [P 1772 6633 7491 1616,P 1786 4950 9580 1463,P 1794 5624 8375 7168,P 1801 6178 7770 5984,P 1810 6146 7796 5506,P 1886 3280 11793 3241,P 1917 2661 12295 2612,P 1952 2813 11723 4126,P 2008 2798 11281 7168,P 2030 2480 11903 4096,P 2062 2683 11261 2514,P 2085 3847 9599 2820,P 2114 2557 11500 2045,P 2121 3656 9709 2564,P 2133 3820 9566 3899,P 2144 3217 10215 2547,P 2154 3723 9610 1082,P 2160 3385 9941 5240,P 2173 3292 10027 1452,P 2203 2173 11868 1320,P 2228 2088 11763 3708,P 2234 2283 11491 3962,P 2243 2225 11539 1931,P 2277 1776 12105 5692,P 2420 3341 8727 784,P 2476 1639 12173 2947,P 2497 2061 10599 1320,P 2509 2948 9002 3812,P 2541 2948 8842 2590,P 2734 2192 9768 2938,P 2897 3431 7731 652,P 3283 3419 7039 2992,P 3303 3995 6433 6766,P 3348 3729 6489 3294,P 3368 3679 6471 2128,P 3384 4000 6219 1218,P 3417 3431 6642 2276,P 3432 3334 6718 1152,P 3450 3388 6649 2222,P 3459 3216 6914 4893,P 3468 3178 6938 1041,P 3488 4287 5828 973,P 3506 3030 6936 4327,P 3516 3954 5981 5212,P 3635 3988 5689 5791,P 3859 3525 5733 1688,P 3920 2946 6191 3995,P 4212 2128 7194 5484,P 4225 2088 7200 1007,P 4234 4021 5195 2729,P 4249 2303 6823 932,P 4411 2274 6526 5642,P 4452 3325 5359 5060,P 4515 3358 5184 836,P 4579 2288 6236 5938,P 4719 2147 6191 2655,P 4961 2117 6007 6531,P 5193 2119 5745 1967,P 5402 2572 5305 1918,P 5466 2219 5527 2968,P 5601 2498 5146 2056,P 5816 1627 6162 3441,P 647 7128 9632 6751,P 692 5943 10867 1597,P 728 6354 10075 2724,P 756 5943 10727 5829,P 773 6481 9898 7168,P 794 5880 10761 3700,P 932 7003 8429 866,P 1012 6675 8464 1296,P 1057 6481 8613 1478,P 1148 5987 8954 4085,P 1183 6813 7942 1097,P 1198 5973 8753 4252,P 1219 6683 7988 2380,P 1250 5922 8682 1233,P 1271 5945 8638 7887,P 1282 5696 8961 2519,P 1307 5821 8725 2372,P 1376 5860 8517 7168,P 1425 5943 8320 7168,P 1446 6281 7984 3154,P 1471 5786 8459 3303,P 1521 6797 7558 2801,P 1557 5943 8188 7168,P 1569 6177 7942 5659,P 1592 5536 8725 2765,P 1628 5837 8219 6173,P 1657 5806 8221 5063,P 1693 5819 8181 4961,P 1707 6967 7415 1634,P 1767 6919 7422 4511,P 1970 4356 9660 3368,P 2039 4141 9531 1035,P 2048 3767 9753 2795,P 2059 2980 10820 916,P 2109 3773 9612 3757,P 2118 3757 9612 5628,P 2132 2895 10761 793,P 2158 2825 10800 596,P 2313 4249 8235 4096,P 2527 1482 12315 1780,P 2739 2120 9834 1772,P 3396 3767 6327 4517,P 3504 4017 5943 2226,P 3715 3413 6005 1580,P 4350 3722 5150 782,Z 354 8000 10738 [(F,7996),(T,8821),(F,8681),(T,8684),(F,8674),(T,9961),(F,9946),(T,10738)] 13373,Z 1206 6687 8042 [(F,6357),(T,6441),(F,5946),(T,8004),(F,8003),(T,8044),(F,8042)] 1485,Z 281 7992 11027 [(F,7984),(T,8809),(F,8738),(T,11027)] 10641,Z 325 7923 10888 [(F,7838),(T,8333),(F,8331),(T,10740),(F,10737),(T,10752),(F,10748),(T,10888)] 2839,Z 74 10423 10763 [(T,10424),(F,10295),(T,11087),(F,10821),(T,10846),(F,10762),(T,10763)] 470,Z 412 7944 10708 [(F,7860),(T,8355),(F,8352),(T,8353),(F,8343),(T,8673),(F,8658),(T,9945),(F,9924),(T,10716),(F,10707),(T,10708)] 2998,Z 575 5990 11518 [(F,5987),(T,7999),(F,7998),(T,9780),(F,9724),(T,11518)] 2441,Z 83 10097 11033 [(F,10082),(T,10292),(F,10290),(T,10294),(F,10238),(T,11033)] 16678,Z 860 5277 11518 [(T,7994),(F,7978),(T,10090),(F,10029),(T,11518)] 993,Z 2192 4218 9005 [(F,4175),(T,7178),(F,7128),(T,9131),(F,9005)] 14336,Z 1872 4158 10757 [(T,4160),(F,4135),(T,7138),(F,6956),(T,6957),(F,6663),(T,8665),(F,8664),(T,10743),(F,10742),(T,10757)] 3411,Z 3231 3768 7009 [(F,3742),(T,6745),(F,6743),(T,7009)] 10803,Z 857 5298 11516 [(T,6013),(F,6011),(T,8013),(F,8012),(T,9829),(F,9818),(T,9838),(F,9834),(T,10164),(F,10109),(T,10901),(F,10900),(T,11110),(F,11054),(T,11516)] 1823,Z 1160 6028 8896 [(F,5992),(T,7994),(F,7993),(T,8523),(F,8521),(T,8567),(F,8566),(T,8896)] 4718,Z 3360 3814 6360 [(F,3758),(T,3768),(F,3683),(T,6686),(F,6354),(T,6360)] 7043,Z 338 8059 10740 [(F,8058),(T,9840),(F,9643),(T,9973),(F,9963),(T,10755),(F,10740)] 3348,Z 1381 6486 7859 [(F,5991),(T,6001),(F,5943),(T,7945),(F,7858),(T,7859)] 12452,Z 950 6442 8866 [(F,5946),(T,8004),(F,8003),(T,8044),(F,8041),(T,8866)] 3456,Z 2260 4087 8539 [(T,4089),(F,3548),(T,6551),(F,6531),(T,8539)] 7709,Z 1493 6024 8239 [(F,5989),(T,6001),(F,5945),(T,7947),(F,7863),(T,8358),(F,8238),(T,8239)] 1552,Z 1270 6724 7862 [(F,6640),(T,6662),(F,6332),(T,6347),(F,5852),(T,7864),(F,7862)] 10690]
private def c10_6 : List ZigzagEntry := [Z 1379 6485 7869 [(F,6429),(T,6431),(F,5852),(T,7864),(F,7863),(T,7869)] 5381,Z 1829 4148 11609 [(F,4144),(T,11725),(F,11599),(T,11609)] 2993,Z 1829 4158 11599 [(F,4154),(T,11700),(F,11690),(T,11725),(F,11599)] 7956,Z 2771 3444 7861 [(T,3447),(F,2951),(T,5954),(F,5943),(T,7945),(F,7861)] 18518,Z 4415 3438 5345 [(F,3436),(T,3547),(F,2336),(T,5345)] 12605,Z 1870 3824 11065 [(F,3767),(T,11061),(F,11059),(T,11065)] 9039,Z 512 6472 11527 [(F,6332),(T,10743),(F,10742),(T,11051),(F,11049),(T,11527)] 13090,Z 868 7007 8769 [(F,6951),(T,6976),(F,6974),(T,8976),(F,8766),(T,8769)] 8947,Z 347 7748 11098 [(F,7742),(T,8237),(F,8234),(T,8354),(F,8344),(T,8674),(F,8673),(T,9960),(F,9945),(T,11031),(F,11027),(T,11098)] 295,Z 667 6847 9729 [(T,6857),(F,6856),(T,6876),(F,6546),(T,6549),(F,6529),(T,6531),(F,6440),(T,9729)] 2291,Z 561 6857 10312 [(F,6856),(T,8858),(F,8767),(T,8977),(F,8976),(T,10319),(F,10309),(T,10312)] 1948,Z 411 8394 9957 [(F,8310),(T,8676),(F,8673),(T,9960),(F,9945),(T,9946),(F,9942),(T,9957)] 2268,Z 1113 5337 10423 [(F,5335),(T,8877),(F,8857),(T,8860),(F,8825),(T,9035),(F,9032),(T,10319),(F,10309),(T,10435),(F,10420),(T,10423)] 2611,Z 1934 3029 11510 [(T,3049),(F,3047),(T,8877),(F,8857),(T,8860),(F,8850),(T,10929),(F,10894),(T,11104),(F,11048),(T,11510)] 4553,Z 356 8026 10722 [(F,7991),(T,7993),(F,7978),(T,8473),(F,8417),(T,9704),(F,9620),(T,10742),(F,10721),(T,10722)] 7168,Z 210 9158 9967 [(F,8976),(T,8977),(F,8757),(T,8762),(F,8678),(T,9967)] 15434,Z 4196 4092 5322 [(F,3552),(T,3554),(F,2338),(T,5342),(F,5322)] 9892,Z 2312 2334 10879 [(F,2333),(T,5336),(F,5335),(T,9834),(F,9769),(T,10891),(F,10876),(T,10879)] 7168,Z 1989 3032 11045 [(T,3052),(F,3050),(T,8550),(F,8547),(T,9834),(F,9769),(T,10099),(F,10043),(T,11045)] 8525,Z 4206 2328 6975 [(F,2327),(T,5330),(F,5295),(T,6505),(F,6486),(T,6816),(F,6758),(T,6968),(F,6965),(T,6975)] 7168,Z 4451 2337 6362 [(F,2333),(T,6051),(F,6031),(T,6034),(F,5999),(T,6500),(F,6360),(T,6362)] 7168,Z 475 7253 11059 [(F,7148),(T,7158),(F,6976),(T,8978),(F,8684),(T,9974),(F,9973),(T,11059)] 7168,Z 3213 3819 7058 [(F,3818),(T,4154),(F,4153),(T,7156),(F,7146),(T,7149),(F,7023),(T,7058)] 8980,Z 2855 3063 8233 [(F,3007),(T,6010),(F,6001),(T,8003),(F,7738),(T,8233)] 5866,Z 1826 4075 11693 [(F,4069),(T,4215),(F,4214),(T,7217),(F,7187),(T,11268),(F,11266),(T,11728),(F,11693)] 5211]
private def s10 : List ZigzagEntry := ((c10_0 ++ (c10_1 ++ c10_2)) ++ ((c10_3 ++ c10_4) ++ (c10_5 ++ c10_6)))
private def c11_0 : List ZigzagEntry := [B 10 11739 136192,B 46 11179 217088,B 69 11115 90112,B 171 10513 113520,B 196 10359 89331,B 224 10313 79016,B 298 10148 78848,B 329 10101 88966,B 386 10048 35840,B 429 10030 78848,B 821 9226 121856,B 846 9072 65410,B 874 9026 33116,B 948 8861 55341,B 979 8814 29656,B 1036 8761 14336,B 1079 8743 28672,B 1327 8540 90112,B 1355 8489 57344,B 1410 8441 28672,B 1455 8418 50176,B 1485 8407 7168,B 1632 8344 35840,B 1673 8327 7168,B 1761 8307 7168,B 3195 7195 45542,B 3227 7035 28672,B 3306 6888 75913,B 3329 6824 19612,B 3389 6771 28672,B 3414 6754 7168,B 3693 6538 42768,B 3732 6481 24529,B 4025 6332 43730,B 4920 6002 22528,B 4988 5943 22528,B 5726 5748 24019,A 2272 12126 7168,A 2282 12005 28109,A 2296 11918 45942,A 2320 11396 22528,A 2332 11238 11264,A 2359 10985 14336,A 2369 10900 21504,A 2395 10767 22528,A 2409 10724 56320,A 2442 10664 38912,A 2540 9317 43952,A 2552 9159 17100,A 2579 8906 28672,A 2589 8821 22528,A 2615 8688 22528,A 2629 8645 56320,A 2662 8585 45056,A 2751 8012 45056,A 2763 7962 62953,A 2787 7831 23142,A 2812 7773 22528,A 2901 7573 56602,A 2926 7504 112734,A 2950 7473 35840,A 3030 7396 89902,A 3135 7371 50176,A 3545 4223 28672,A 3557 4134 112640,A 3582 3878 45056,A 3594 3793 22528,A 3618 3676 88322,A 3643 3604 45056,A 3676 3576 192087,A 3754 2993 22528,A 3780 2867 54358,A 3902 2568 50176,A 4463 1332 172727,A 4475 1250 115087,A 4501 1117 93494,A 4726 702 164680,A 5551 75 267993,P 590 5633 12167 509,P 637 5498 12059 2865,P 652 5457 12171 2340,P 676 5498 11827 494,P 687 5489 11813 1428,P 705 5543 11637 3454,P 711 5568 11572 2115,P 721 5532 11598 2612,P 726 5419 12044 1508,P 757 5462 11721 2392,P 774 5467 11686 1418,P 803 5461 11667 689,P 932 4743 12175 928,P 966 4789 11804 3385,P 976 4786 11791 584,P 998 4738 11843 633,P 1008 4817 11597 5188,P 1038 4746 11727 1745,P 1134 4643 11944 1026,P 1146 4597 11976 892,P 1178 4597 11763 2247,P 1187 4597 11733 913,P 1209 4653 11592 5358,P 1227 4647 11541 2139,P 1251 4646 11489 3066,P 1281 4484 11939 1024,P 1360 4596 11259 3009,P 1435 4597 11058 1600,P 1512 4649 10867 1804,P 1647 4427 11566 521,P 1875 3151 12085 302,P 1941 2660 12079 680,P 1955 2663 12043 1310,P 1996 2450 12221 1137,P 2034 2547 11754 5603,P 2043 2666 11351 2712,P 2070 2535 11647 2377,P 2073 2630 11371 214,P 2086 2529 11598 2539,P 2109 2575 11492 920,P 2135 2529 11507 3064,P 2165 2497 11541 1740,P 2227 1945 12079 1072,P 2244 1909 12169 1156,P 2321 1828 11757 4330,P 2362 1862 11561 1218,P 2498 1630 11960 2073,P 2542 1951 10589 868,P 2702 1630 11275 2388,P 646 6018 11012 1351]
private def c11_1 : List ZigzagEntry := [P 690 6028 10794 1879,P 745 6040 10685 2707,P 774 5731 11007 1912,P 782 5574 11460 337,P 800 5565 11457 2382,P 806 5562 11455 2711,P 929 5327 10999 678,P 1046 5204 10745 1822,P 1140 5241 10290 6503,P 1152 5071 10536 1600,P 1158 5067 10535 61,P 1183 5230 10098 1923,P 1201 4975 10466 1699,P 1210 5154 10129 1383,P 1217 5157 10093 4968,P 1222 5154 10080 483,P 1229 5017 10293 3515,P 1236 4912 10536 790,P 1249 5038 10233 2640,P 1259 5027 10230 3985,P 1264 4988 10263 3389,P 1283 4629 11467 1957,P 1351 5237 9751 1532,P 1386 5148 9757 1822,P 1398 4814 10340 2078,P 1422 4823 10272 898,P 1462 4613 11007 196,P 1483 4623 10993 1428,P 1504 5007 9788 4986,P 1521 4811 10130 1261,P 1540 4954 9804 913,P 1566 4629 10797 902,P 1603 4603 10794 3251,P 1676 4628 10702 460,P 1881 3531 11469 2824,P 1954 3035 11462 1553,P 2004 3045 10999 1558,P 2024 3501 10130 3082,P 2042 3057 10795 963,P 2053 3021 10799 2111,P 2067 3365 10129 3053,P 2081 3069 10702 2413,P 2099 2970 10745 983,P 2120 3020 10685 730,P 2134 2748 11001 4311,P 2154 2549 11468 6830,P 2171 2535 11470 2357,P 2284 3445 9010 7168,P 2479 2231 10536 1806,P 2503 2231 10305 2728,P 2571 2359 9944 1378,P 2698 2281 9804 720,P 2713 2215 9779 748,P 2740 2145 9803 4368,P 2858 2305 9527 4509,P 2919 1863 10013 3620,P 3276 3342 7191 7168,P 691 6823 9691 2264,P 724 6689 9746 7168,P 740 6875 9570 7168,P 771 6222 10221 1715,P 787 6212 10216 3213,P 801 6225 10202 3129,P 812 6225 10199 1282,P 969 6534 8717 2834,P 996 7030 8230 927,P 1005 6526 8639 1526,P 1030 6974 8215 7168,P 1042 6234 8942 1149,P 1051 6248 8924 3063,P 1058 6239 8923 687,P 1073 6241 8915 1597,P 1083 6200 8931 593,P 1087 6210 8921 4193,P 1101 6171 8960 5387,P 1157 5307 10212 1070,P 1211 6672 8035 6205,P 1248 5332 9895 1320,P 1293 5000 10217 1939,P 1320 4998 10205 467,P 1403 5275 9608 2954,P 1426 5145 9689 2373,P 1439 4864 10214 823,P 1462 5101 9693 2355,P 1503 5279 9516 404,P 1510 5280 9498 7168,P 1521 5248 9519 1449,P 1536 5223 9502 2152,P 1560 4873 9997 510,P 1589 4830 10002 3209,P 1602 4842 9992 5063,P 1629 5107 9524 1457,P 1658 4848 9917 3264,P 1676 4833 9916 158,P 1705 4851 9893 1636,P 1739 4844 9880 7168,P 1786 4750 9993 1522,P 1987 4206 9623 682,P 2051 3532 10000 1274,P 2071 3891 9606 2402,P 2082 3533 9920 1634,P 2093 3508 9927 1649,P 2104 3552 9893 5158,P 2115 3532 9888 3976,P 2137 3339 10010 2956,P 2147 3216 10214 2275,P 2171 3222 10200 2610,P 2193 4294 8945 1310,P 2264 4110 8457 1559,P 2370 3362 8791 1024,P 2491 3982 8028 1002,P 2694 3045 8477 61,P 2714 3041 8393 1954,P 2772 2346 9568 1195,P 2870 2289 9499 6537,P 2979 2131 9521 2761,P 3239 3610 7250 3651,P 3282 3355 7145 1803,P 3294 3306 7181 3395,P 3317 3449 6844 1726,P 3354 3330 6878 4251,P 3367 3232 7011 2731,P 3378 3185 7053 1355,P 3392 3224 6973 676,P 3417 3189 6974 4115,P 3441 3124 7128 2858,P 3491 2954 7064 896,P 3533 2734 7254 3509]
private def c11_2 : List ZigzagEntry := [P 4202 2135 7260 2825,P 4453 2120 6554 2213,P 1063 6960 8190 4882,P 1086 6942 8190 2286,P 1199 6842 7897 4427,P 1239 6839 7815 1552,P 1261 6660 7927 1789,P 1276 6642 7931 3264,P 1282 6673 7893 2213,P 1286 6667 7895 2065,P 1300 6636 7912 5657,P 1307 6627 7919 2212,P 1358 6059 8377 3404,P 1397 6469 7845 3276,P 1454 5269 9561 2116,P 1518 5277 9489 2555,P 1558 5235 9469 5715,P 1568 5182 9505 3586,P 1581 5197 9477 2661,P 1605 5006 9661 2267,P 1649 5136 9471 5869,P 1669 5096 9490 841,P 1690 5008 9576 1520,P 1702 5131 9450 7168,P 1739 5009 9550 1532,P 1773 4911 9667 2103,P 1788 4977 9551 2709,P 1808 4961 9555 1566,P 2006 4099 9660 2248,P 2055 4136 9504 1718,P 2129 3974 9481 768,P 2157 3795 9562 4252,P 2351 4109 8207 5546,P 2414 3981 8193 5515,P 2509 4030 7917 2372,P 2533 4261 7728 5547,P 2606 3891 7791 1332,P 2696 4262 7564 6163,P 2742 3523 7850 3330,P 2857 3064 8207 1622,P 3239 3844 6931 1524,P 3301 3489 6940 1760,P 3332 3500 6736 1110,P 3342 3426 6792 1314,P 3348 3423 6790 2050,P 3365 3478 6683 2344,P 3376 3359 6785 1351,P 3418 3238 6925 2267,P 3430 3219 6925 1024,P 3449 3199 6927 5355,P 3464 3179 6939 2616,P 3509 2999 6948 4096,P 3635 2745 6932 3977,P 3740 2859 6516 3722,P 4228 2287 6942 1173,P 4252 2326 6757 2412,P 4413 2279 6518 2914,P 4454 2144 6519 1341,P 4572 2313 6246 5739,P 624 5768 11431 3450,P 642 6256 10614 3133,P 667 7359 9428 2209,P 701 7348 9399 4299,P 718 6302 10153 3689,P 767 7300 9381 5243,P 806 7019 9432 3127,P 916 7351 8258 2794,P 938 6277 9248 5120,P 993 7118 8180 7168,P 1047 6603 8516 1173,P 1094 6939 8186 896,P 1129 7336 7776 2608,P 1148 7270 7776 677,P 1185 6713 8050 5707,P 1224 7104 7678 2942,P 1281 6962 7695 4664,P 1310 5929 8623 1925,P 1386 6290 8078 3968,P 1427 6412 7844 1563,P 1448 6344 7891 4843,P 1462 5998 8265 4432,P 1484 6399 7808 1740,P 1507 6465 7745 2441,P 1536 6404 7751 3334,P 1570 5927 8186 2347,P 1595 6402 7691 1444,P 1606 5923 8173 3754,P 1639 6570 7607 1326,P 1658 5844 8182 2741,P 1679 5130 9460 961,P 1691 6314 7688 1857,P 1706 5933 8120 2250,P 1712 5840 8160 2425,P 1726 5914 8119 3932,P 1732 6400 7632 536,P 1737 6408 7620 1426,P 1748 5109 9436 1760,P 1763 6303 7660 3730,P 1777 5063 9464 3488,P 1787 6159 7798 5517,P 1796 5910 8102 439,P 1806 5059 9458 2219,P 1815 6397 7607 5842,P 1886 3912 10965 1983,P 1931 2594 12354 7168,P 1944 2804 11749 2557,P 1953 2810 11724 2926,P 1962 2923 11547 1404,P 1980 2810 11399 4242,P 1988 2776 11407 6399,P 1995 2758 11432 4096,P 1998 2783 11354 5109,P 2002 2877 11185 3700,P 2011 2895 11132 6375,P 2015 2912 11097 7168,P 2018 2893 11130 7168,P 2038 4304 9437 4150,P 2096 4249 9405 2162,P 2131 4298 9381 342,P 2169 3961 9460 1567,P 2224 2168 11653 2344,P 2230 2173 11623 5848,P 2240 3838 8938 532,P 2247 2093 11719 5502,P 2265 2078 11434 1811,P 2283 3377 9106 532,P 2315 4363 8144 3491,P 2474 4345 7885 7168]
private def c11_3 : List ZigzagEntry := [P 2527 4344 7687 737,P 2734 3511 7891 1514,P 2897 2352 9436 2014,P 3228 4287 6604 6195,P 3294 4055 6390 6144,P 3337 3814 6410 2747,P 3358 3853 6343 1994,P 3371 3855 6305 3200,P 3382 3790 6340 613,P 3407 3650 6427 3072,P 3412 3654 6419 3404,P 3423 3671 6390 1024,P 3435 3663 6387 3178,P 3446 3601 6465 2302,P 3454 3719 6316 5020,P 3463 3663 6374 3026,P 3485 4286 5833 1668,P 3503 3966 5995 4946,P 3510 3975 5970 7168,P 3518 4050 5896 7168,P 3524 4051 5890 1497,P 3570 3837 5893 2264,P 3739 3539 5841 1594,P 3859 3857 5566 3557,P 3863 3037 6216 3153,P 4004 2743 6310 7168,P 4204 4055 5281 1024,P 4216 3968 5281 6144,P 4225 3946 5284 1195,P 4228 3962 5260 1440,P 4236 4048 5180 1040,P 4249 3843 5283 900,P 4301 3828 5121 2561,P 4419 2330 6418 3282,P 4431 2284 6413 4096,P 4455 2320 6340 2233,P 4576 2314 6224 3969,P 4608 2030 6428 3064,P 4692 2028 6346 1818,P 4914 2924 5327 4832,P 4944 2908 5269 2725,P 4952 2132 6030 2383,P 5010 2150 5897 5621,P 5071 2022 6021 4511,P 5130 2180 5747 6417,P 5214 1979 5864 7168,P 5400 1849 6031 7168,P 5405 3002 4852 1783,P 5433 2215 5583 6420,P 5481 1832 5899 4947,P 5600 1645 6280 3578,P 5656 1747 5899 2221,P 5755 1811 5741 3377,P 5831 1783 5716 7168,P 5942 1626 6127 1538,P 576 5597 12327 1364,P 591 5597 12296 5804,P 636 5432 12313 1906,P 652 5773 11341 6552,P 676 6161 10570 477,P 694 5659 11332 4148,P 711 5440 11894 1750,P 723 5526 11601 3640,P 728 6117 10543 1666,P 760 5783 10921 5232,P 797 5690 11025 3220,P 866 4944 12068 2345,P 922 4749 12184 4731,P 953 4774 11881 3243,P 965 4698 12197 2666,P 973 4926 11406 423,P 983 6819 8403 1404,P 998 7015 8245 2390,P 1011 4841 11556 5152,P 1019 6117 9252 1733,P 1044 6411 8668 3899,P 1060 6430 8634 4955,P 1083 6789 8282 2393,P 1128 4554 12133 2026,P 1139 6083 8913 6958,P 1154 5901 9051 2854,P 1172 4559 11874 2606,P 1184 6082 8704 4849,P 1196 6024 8718 1964,P 1214 5627 9298 584,P 1235 6022 8633 2675,P 1260 5715 8963 7168,P 1277 5726 8935 6765,P 1293 5713 8932 4104,P 1311 5831 8711 4658,P 1319 5906 8631 3370,P 1324 5705 8919 1779,P 1396 6312 8018 3726,P 1415 5193 9657 1506,P 1424 5789 8513 2504,P 1440 6267 8014 4433,P 1453 5067 9764 7107,P 1475 5895 8318 4759,P 1486 6270 7965 5695,P 1502 5997 8226 7168,P 1512 6786 7586 4503,P 1535 6415 7739 2473,P 1555 5889 8249 4422,P 1572 5522 8755 5351,P 1585 5541 8722 7168,P 1594 6731 7528 2319,P 1604 5537 8715 5745,P 1629 5843 8211 4664,P 1668 6631 7549 3163,P 1682 5688 8319 5124,P 1690 4802 9938 2222,P 1700 6111 7958 1136,P 1714 5625 8421 2005,P 1726 5662 8323 3117,P 1738 6112 7915 1255,P 1746 6270 7705 1473,P 1758 5685 8282 1024,P 1765 5800 8166 5271,P 1772 5618 8389 3703,P 1781 6298 7656 2290,P 1786 6135 7837 2891,P 1794 5660 8291 4096,P 1804 5162 9403 3072,P 1812 5611 8379 6828,P 1819 4968 9546 7168,P 1874 3110 12222 5803,P 1885 3119 12176 4241,P 1894 3302 11720 3488]
private def c11_4 : List ZigzagEntry := [P 1938 2615 12227 1493,P 1943 2609 12231 2945,P 1952 2781 11796 2670,P 1959 2854 11665 5593,P 1985 2450 12266 4853,P 1996 2987 11055 2067,P 2006 2975 11044 5443,P 2023 2508 11899 5038,P 2032 2491 11871 1476,P 2039 2684 11304 2870,P 2043 2508 11783 2130,P 2054 2519 11730 2263,P 2063 2721 11208 6473,P 2074 4012 9537 1481,P 2079 3119 10565 2927,P 2090 2850 10872 2636,P 2098 2687 11131 2325,P 2107 2914 10775 1910,P 2125 3408 9954 1950,P 2131 3687 9675 2697,P 2145 2779 10887 2899,P 2150 2827 10807 5623,P 2161 3401 9925 1856,P 2166 2689 11023 7168,P 2170 3154 10285 5342,P 2175 3381 9937 7168,P 2179 3402 9913 5075,P 2203 1969 12246 2508,P 2225 1941 12088 1269,P 2238 2007 11931 337,P 2256 1840 12194 3288,P 2271 1747 12249 4947,P 2303 2067 11326 2271,P 2321 3752 8530 3376,P 2357 2109 10965 2559,P 2468 3400 8627 1779,P 2477 1609 12206 7168,P 2486 1605 12086 5266,P 2498 2043 10649 2701,P 2521 2890 9054 6496,P 2529 1600 11849 2638,P 2542 1973 10525 7168,P 2613 2195 9987 1351,P 2708 2990 8445 2279,P 2772 3420 7875 7168,P 2862 2719 8536 4664,P 2919 2176 9535 3122,P 3009 2989 8126 6087,P 3313 3168 7350 2484,P 3349 3403 6809 2843,P 3366 4308 6106 7168,P 3401 4060 6156 2279,P 3448 3738 6299 2146,P 3477 4331 5887 2806,P 3493 4340 5772 2475,P 3501 4301 5773 616,P 3608 4100 5660 2080,P 3857 3080 6199 4044,P 4191 4355 5163 2252,P 4200 4306 5105 843,P 4207 4240 5105 6325,P 4212 2113 7214 402,P 4215 4226 5089 2467,P 4222 2099 7191 5811,P 4232 3930 5302 1557,P 4240 2175 7050 4090,P 4248 1964 7335 1553,P 4258 4305 4946 7168,P 4287 3904 5110 3432,P 4329 2195 6698 2994,P 4420 3433 5309 3906,P 4452 3321 5363 1034,P 4515 3497 5073 2846,P 4575 2346 6201 3476,P 4692 2350 6119 5695,P 4906 2284 6021 2657,P 4948 2842 5332 5848,P 4989 2119 5949 1552,P 5072 2005 6039 7168,P 5103 2210 5753 1311,P 5397 2359 5545 5194,P 5402 1845 6032 3737,P 5432 3436 4647 615,P 5516 2860 4864 1153,P 5550 3343 4594 1182,P 5733 2750 4829 4292,P 5936 2746 4748 2478,P 634 6578 10199 1573,P 692 5991 10815 6353,P 728 6813 9611 1612,P 767 6564 9875 4311,P 800 6457 9900 2824,P 877 5099 11720 3680,P 932 5120 11223 3670,P 977 6414 8808 4517,P 998 5293 10746 2711,P 1016 5272 10732 1217,P 1058 6813 8280 1695,P 1077 5181 10734 1368,P 1098 5087 10815 815,P 1135 5957 9016 2048,P 1149 4590 11979 1491,P 1165 4612 11830 3203,P 1195 5697 9179 7168,P 1215 5138 10112 2719,P 1224 5676 9106 2972,P 1244 5873 8750 4403,P 1273 5941 8639 1866,P 1296 5183 9941 2494,P 1311 6704 7847 4312,P 1324 5172 9934 3104,P 1411 5231 9628 2329,P 1441 5132 9683 2128,P 1470 5121 9670 2230,P 1486 6999 7491 3042,P 1508 5253 9529 799,P 1524 4978 9798 5058,P 1546 6752 7550 3072,P 1554 6722 7585 5507,P 1574 5724 8386 2220,P 1593 6704 7565 4977,P 1651 4977 9627 1836,P 1677 5713 8298 2224,P 1689 5705 8297 5389,P 1705 5211 9416 4727,P 1728 5709 8275 2953,P 1737 6738 7455 2789,P 1748 6141 7841 875]
private def c11_5 : List ZigzagEntry := [P 1779 5617 8385 5476,P 1787 5165 9412 2622,P 1796 6602 7513 6212,P 1802 6099 7910 7168,P 1811 6194 7763 1746,P 1889 3470 11502 4663,P 1937 2602 12281 2222,P 1957 2940 11539 2306,P 2009 3518 10215 3421,P 2035 3039 10830 2230,P 2063 3803 9697 1690,P 2092 3455 9972 1524,P 2115 3018 10692 3562,P 2122 2535 11518 1206,P 2134 3754 9601 2512,P 2144 3763 9584 2218,P 2155 3326 10005 1312,P 2161 3299 10027 5716,P 2173 3153 10284 2378,P 2212 1974 12113 7168,P 2229 1930 12105 1476,P 2236 2070 11795 3388,P 2246 2268 11488 1778,P 2304 2192 11100 2409,P 2420 3759 8309 7168,P 2483 1524 12308 5854,P 2497 3921 8083 2717,P 2510 4256 7786 1809,P 2570 2724 9112 7168,P 2738 4066 7569 7168,P 2919 3496 7671 4522,P 3287 3470 6974 548,P 3304 3410 7014 6596,P 3348 3475 6738 816,P 3369 3800 6349 3969,P 3385 3214 7004 7168,P 3418 3352 6719 504,P 3434 3178 6963 6127,P 3452 3327 6710 4370,P 3460 3181 6939 3656,P 3468 3314 6712 1970,P 3493 3989 6015 5063,P 3506 4304 5767 2660,P 3517 2940 6998 1874,P 3734 3398 5994 5389,P 3859 3024 6234 6019,P 3920 3392 5745 4118,P 4217 4037 5212 6122,P 4225 2256 6974 7168,P 4235 2198 7017 2329,P 4258 4232 4977 2623,P 4418 3435 5312 3982,P 4454 3509 5156 2468,P 4515 2183 6359 781,P 4608 3239 5219 754,P 4719 3188 5150 3335,P 5068 2750 5304 2876,P 5193 2866 4998 368,P 5403 2315 5561 3981,P 5516 2862 4862 3515,P 5606 1850 5784 1913,P 5816 2726 4788 2881,P 661 5395 12348 1493,P 694 5696 11256 747,P 728 5962 10764 1458,P 756 6750 9618 2443,P 776 5740 11000 5235,P 803 6481 9882 5068,P 933 7128 8345 6707,P 1013 5248 10764 2794,P 1061 6921 8236 1006,P 1150 4621 11934 1561,P 1187 4485 12183 4096,P 1198 7128 7730 5760,P 1225 7005 7741 6320,P 1252 5835 8766 5881,P 1272 5860 8721 7168,P 1283 5812 8753 3285,P 1309 5886 8658 7168,P 1387 6333 7997 1499,P 1426 5828 8429 6195,P 1447 5807 8429 8232,P 1472 5796 8429 6211,P 1523 6854 7519 4976,P 1559 5693 8436 6019,P 1569 5927 8187 4821,P 1593 5664 8459 3208,P 1629 6354 7705 1929,P 1658 5720 8306 1858,P 1695 5943 8129 7168,P 1712 5923 8127 439,P 1776 6586 7558 3133,P 1970 4310 9686 2581,P 2040 2417 12203 4096,P 2048 2996 10820 2591,P 2061 2709 11222 6195,P 2109 2919 10761 4077,P 2120 2832 10831 4178,P 2133 3767 9592 2721,P 2162 2690 11024 3312,P 2387 3361 8759 2697,P 2549 3006 8744 5517,P 2862 2315 9510 3187,P 3405 3767 6318 7168,P 3515 4182 5809 2805,P 3738 3531 5853 1848,P 4456 2304 6354 1502,Z 348 9031 9516 [(F,8681),(T,8686),(F,8356),(T,8358),(F,8238),(T,8239),(F,8229),(T,9516)] 5616,Z 323 7974 10838 [(F,7973),(T,7991),(F,7990),(T,8485),(F,8429),(T,10838)] 14336,Z 387 7790 10925 [(F,7789),(T,8333),(F,8331),(T,10740),(F,10739),(T,10823),(F,10820),(T,10876),(F,10875),(T,10925)] 5189,Z 152 9136 10763 [(F,9133),(T,9148),(F,8812),(T,10901),(F,10761),(T,10763)] 7168,Z 1841 4155 11139 [(F,4153),(T,10445),(F,10435),(T,11230),(F,11104),(T,11139)] 7168,Z 1830 4193 11563 [(F,4190),(T,4210),(F,4208),(T,7211),(F,7191),(T,9193),(F,9158),(T,10445),(F,10309),(T,11563)] 15190,Z 2079 3503 9945 [(F,3007),(T,6045),(F,6034),(T,8036),(F,7858),(T,8353),(F,8343),(T,8673),(F,8658),(T,9945)] 932,Z 83 10292 10838 [(F,10290),(T,10294),(F,10238),(T,11030),(F,10820),(T,10838)] 1576,Z 2191 4151 9067 [(F,4149),(T,7187),(F,7181),(T,9183),(F,9057),(T,9067)] 5447,Z 1917 3857 10435 [(T,3877),(F,3876),(T,4212),(F,4208),(T,7211),(F,7191),(T,9193),(F,9158),(T,10445),(F,10435)] 8652,Z 616 6470 10374 [(T,6495),(F,6000),(T,8057),(F,8055),(T,9837),(F,9834),(T,10374)] 3279,Z 769 5900 10755 [(F,5816),(T,7839),(F,7838),(T,9635),(F,9633),(T,10755)] 5358,Z 1116 6012 9087 [(F,6011),(T,8013),(F,8012),(T,8542),(F,8537),(T,8557),(F,8550),(T,8880),(F,8877),(T,9087)] 2657,Z 524 7135 10749 [(F,7128),(T,9131),(F,8949),(T,11028),(F,10818),(T,10833),(F,10749)] 1819,Z 1161 6003 8886 [(F,6002),(T,8004),(F,8003),(T,8533),(F,8531),(T,8551),(F,8550),(T,8886)] 6627,Z 2235 3674 9137 [(F,3673),(T,3967),(F,3952),(T,8957),(F,8955),(T,9137)] 5406,Z 3226 3824 6965 [(F,3683),(T,6686),(F,6681),(T,6765),(F,6755),(T,6965)] 3665,Z 211 8002 11508 [(F,7998),(T,9780),(F,9714),(T,11508)] 8846,Z 1975 4087 9791 [(T,4089),(F,3548),(T,6551),(F,6531),(T,9820),(F,9785),(T,9791)] 7773,Z 3579 3684 6005 [(F,3683),(T,6686),(F,6356),(T,6440),(F,5945),(T,6001),(F,5999),(T,6005)] 5588,Z 1889 4133 10748 [(F,4129),(T,7132),(F,7128),(T,10417),(F,10235),(T,11027),(F,10733),(T,10748)] 7168]
private def c11_6 : List ZigzagEntry := [Z 1166 6856 7992 [(F,6481),(T,6482),(F,5987),(T,7992)] 19337,Z 1115 6067 9067 [(F,6063),(T,8065),(F,8064),(T,8559),(F,8550),(T,8880),(F,8877),(T,9087),(F,9067)] 24856,Z 1147 6953 7989 [(F,6743),(T,6799),(F,6469),(T,6484),(F,5989),(T,5990),(F,5987),(T,7989)] 7538,Z 2478 3058 9129 [(F,3057),(T,3552),(F,3551),(T,3881),(F,3872),(T,7085),(F,7020),(T,7146),(F,7127),(T,9129)] 7168,Z 1241 6685 7953 [(T,6687),(F,5862),(T,7864),(F,7863),(T,7953)] 10222,Z 1929 3863 10269 [(T,3868),(F,3832),(T,6835),(F,6779),(T,6989),(F,6986),(T,10275),(F,10269)] 11835,Z 862 6976 8815 [(F,6974),(T,8976),(F,8966),(T,8969),(F,8759),(T,8815)] 1942,Z 4294 4028 5036 [(F,3972),(T,3975),(F,3681),(T,6684),(F,6354),(T,6365),(F,5035),(T,5036)] 9248,Z 353 7748 11083 [(F,7742),(T,8237),(F,8234),(T,8354),(F,8344),(T,8674),(F,8673),(T,9960),(F,9945),(T,11031),(F,11027),(T,11083)] 1520,Z 893 7179 8501 [(F,7178),(T,7182),(F,7146),(T,7149),(F,7023),(T,9025),(F,8485),(T,8501)] 5088,Z 1860 3854 11104 [(T,3874),(F,3872),(T,8877),(F,8857),(T,8860),(F,8850),(T,10929),(F,10894),(T,11104)] 9220,Z 197 8831 10342 [(F,8825),(T,9035),(F,9032),(T,10319),(F,10294),(T,10295),(F,10291),(T,10342)] 5447,Z 1841 4227 11079 [(F,4207),(T,7280),(F,7260),(T,9262),(F,9157),(T,9158),(F,9148),(T,10435),(F,10294),(T,10295),(F,10291),(T,11209),(F,11204),(T,11205),(F,11079)] 6825,Z 407 8676 9679 [(F,8673),(T,9960),(F,9945),(T,9946),(F,9595),(T,9679)] 4096,Z 2470 4324 8003 [(F,4323),(T,7326),(F,7089),(T,7091),(F,6001),(T,8003)] 7168,Z 303 8778 9802 [(F,8770),(T,10057),(F,9973),(T,9974),(F,9641),(T,9725),(F,9700),(T,9756),(F,9752),(T,9802)] 4282,Z 258 8030 11055 [(F,7977),(T,9759),(F,9758),(T,10088),(F,10085),(T,10295),(F,10294),(T,10319),(F,10263),(T,11055)] 2631,Z 559 7263 9965 [(F,6976),(T,8978),(F,8684),(T,9974),(F,9973),(T,9975),(F,9965)] 18341,Z 3492 3043 6965 [(F,3042),(T,3537),(F,3502),(T,6505),(F,6486),(T,6816),(F,6758),(T,6968),(F,6965)] 6798,Z 3486 3054 7006 [(F,3053),(T,3554),(F,3552),(T,3882),(F,3872),(T,6875),(F,6810),(T,7020),(F,7005),(T,7006)] 2378,Z 3572 3068 6661 [(F,2343),(T,2345),(F,2344),(T,3554),(F,3518),(T,3848),(F,3658),(T,6661)] 5827,Z 1055 6227 8934 [(F,5732),(T,7734),(F,7718),(T,8213),(F,8192),(T,8312),(F,8310),(T,8934)] 7168,Z 584 6803 10256 [(F,6662),(T,9951),(F,9949),(T,10741),(F,10740),(T,10824),(F,10032),(T,10242),(F,10241),(T,10256)] 5515,Z 2186 4090 9202 [(F,4088),(T,7091),(F,7088),(T,9216),(F,9196),(T,9202)] 4220,Z 834 5346 11680 [(F,5345),(T,6885),(F,6859),(T,6861),(F,6851),(T,11604),(F,11569),(T,11695),(F,11680)] 5395]
private def s11 : List ZigzagEntry := ((c11_0 ++ (c11_1 ++ c11_2)) ++ ((c11_3 ++ c11_4) ++ (c11_5 ++ c11_6)))
private def c12_0 : List ZigzagEntry := [B 12 11738 56320,B 48 11159 211256,B 76 11108 145565,B 173 10493 112096,B 198 10358 100352,B 229 10311 100352,B 307 10122 77751,B 331 10100 59162,B 388 10047 54848,B 431 10029 45056,B 823 9206 86016,B 848 9071 73116,B 879 9024 69565,B 957 8835 39087,B 981 8813 28337,B 1038 8760 14336,B 1081 8742 21057,B 1329 8534 72979,B 1357 8487 28672,B 1412 8440 52036,B 1457 8416 20445,B 1610 8365 82597,B 1634 8343 34737,B 1684 8325 22528,B 1775 8304 9227,B 3206 7098 134475,B 3229 7034 35840,B 3308 6868 46740,B 3336 6817 31045,B 3391 6769 14336,B 3436 6746 28131,B 3695 6532 28672,B 3735 6480 5594,B 4116 6311 11264,B 4922 6000 11264,B 5031 5921 21328,B 5728 5742 14336,A 2273 12117 14336,A 2285 11966 14336,A 2297 11916 43008,A 2323 11321 14336,A 2333 11236 22528,A 2360 10971 22284,A 2372 10882 22528,A 2396 10762 20384,A 2421 10693 56320,A 2445 10662 106146,A 2543 9242 21504,A 2553 9157 45056,A 2580 8892 22871,A 2592 8803 22045,A 2616 8683 22528,A 2641 8614 56320,A 2665 8583 112640,A 2752 8003 22528,A 2766 7960 94346,A 2790 7824 24516,A 2815 7771 56320,A 2902 7571 112358,A 2927 7499 22528,A 2960 7471 148384,A 3031 7394 41984,A 3536 4362 16701,A 3546 4214 53770,A 3558 4129 56320,A 3583 3873 45056,A 3595 3791 45056,A 3621 3658 45056,A 3644 3602 90112,A 3745 3076 52667,A 3755 2991 45056,A 3781 2858 22528,A 3903 2566 93976,A 4464 1330 164130,A 4478 1243 90112,A 4522 1068 64202,A 5110 360 130517,P 491 6228 12065 980,P 590 5669 12041 949,P 642 5453 12191 1218,P 665 5584 11727 647,P 680 5553 11699 5178,P 689 5504 11790 4988,P 705 5550 11628 2025,P 712 5453 11843 2209,P 722 5423 12045 2748,P 732 5417 12041 2083,P 757 5497 11596 5115,P 775 5465 11686 3384,P 866 4982 11986 2375,P 932 4774 12059 1586,P 966 4863 11674 4051,P 977 4705 12168 973,P 999 4746 11827 1326,P 1009 4693 12065 2329,P 1041 4705 11972 1442,P 1137 4530 12202 3237,P 1148 4563 12049 549,P 1180 4649 11685 559,P 1192 4569 11793 1664,P 1211 4615 11628 1118,P 1228 4649 11538 1942,P 1251 4649 11487 2863,P 1294 4442 12191 3734,P 1361 4594 11259 4159,P 1436 4641 11011 2200,P 1517 4594 10923 1827,P 1659 4614 10722 264,P 1888 3125 12168 1130,P 1942 2623 12205 2725,P 1955 2690 11974 3856,P 1998 2786 11351 1290,P 2034 2562 11734 5661,P 2044 2575 11677 2157,P 2070 2544 11631 2192,P 2076 2581 11558 1115,P 2087 2578 11540 2228,P 2110 2575 11491 1680,P 2135 2557 11479 3761,P 2172 2411 11918 1636,P 2229 1951 12065 2620,P 2255 1835 12205 2066,P 2322 1951 11381 2094,P 2387 1850 11526 1506,P 2504 1615 11960 2759,P 2573 1640 11601 656,P 2714 1615 11246 2369,P 646 6027 11004 1867]
private def c12_1 : List ZigzagEntry := [P 691 6027 10794 1302,P 747 6040 10683 5794,P 778 5562 11468 1505,P 791 5552 11466 1173,P 801 5548 11464 3005,P 807 5564 11454 892,P 938 5300 11010 1562,P 1061 4859 11464 1776,P 1141 5242 10288 5329,P 1152 5120 10431 2920,P 1158 5070 10534 5508,P 1186 5232 10084 5777,P 1202 4944 10539 2484,P 1211 5036 10338 1284,P 1218 5027 10308 2323,P 1222 5263 9969 1377,P 1229 5029 10287 4084,P 1236 5002 10303 1016,P 1249 5148 10031 3992,P 1260 5024 10231 4096,P 1267 4947 10339 5174,P 1287 4637 11461 1061,P 1368 4810 10465 2294,P 1387 4869 10290 1011,P 1398 4850 10290 4285,P 1424 4838 10249 2306,P 1467 4615 11003 6050,P 1500 5037 9765 6475,P 1506 4873 10079 3016,P 1521 4843 10084 1346,P 1541 4869 10018 1725,P 1567 4642 10789 3574,P 1621 4857 9947 3992,P 1678 4611 10708 1974,P 1885 3533 11463 2200,P 1980 3520 10318 2590,P 2006 3044 10998 3243,P 2031 3449 10129 1024,P 2044 3074 10784 3776,P 2054 3033 10792 1833,P 2068 3365 10128 2750,P 2083 3040 10710 1914,P 2103 3061 10683 1374,P 2123 2834 10829 3766,P 2140 2726 11007 2276,P 2155 2711 11007 2784,P 2181 2534 11465 1068,P 2351 3539 8682 1723,P 2484 2349 10290 1105,P 2505 2238 10290 7168,P 2606 2035 10262 1337,P 2698 2283 9803 1088,P 2714 2204 9788 1028,P 2743 2285 9648 806,P 2861 1865 10129 1302,P 2940 1649 10784 2135,P 3285 3280 7271 872,P 712 7039 9507 3632,P 725 6998 9525 2559,P 746 6858 9567 4096,P 772 6225 10217 1437,P 791 6233 10204 4730,P 802 6223 10203 1892,P 815 6198 10211 1689,P 975 6523 8716 4534,P 997 7029 8230 394,P 1007 6248 8996 2578,P 1032 6525 8613 2284,P 1042 6331 8751 727,P 1051 6358 8720 842,P 1058 6342 8723 3528,P 1078 6202 8933 1240,P 1083 6206 8925 565,P 1088 6187 8943 4003,P 1101 6177 8945 1509,P 1175 6773 8020 3940,P 1221 5362 9908 1620,P 1249 5331 9892 975,P 1299 5113 10008 3986,P 1321 4976 10226 816,P 1404 5256 9624 816,P 1427 5143 9690 2533,P 1439 4867 10212 1008,P 1467 5096 9693 4813,P 1504 5273 9520 3072,P 1512 5256 9516 1148,P 1523 5245 9521 270,P 1537 5201 9522 4569,P 1561 5018 9677 471,P 1590 4853 9992 2105,P 1603 4843 9991 4641,P 1630 5106 9524 1871,P 1662 4997 9596 4380,P 1676 4848 9910 1958,P 1705 5006 9573 4901,P 1743 4823 9890 2878,P 1790 4752 9990 777,P 1993 3558 10214 315,P 2051 3552 9994 4583,P 2074 3560 9918 3209,P 2084 3525 9924 1384,P 2093 3516 9919 2890,P 2106 3551 9892 1850,P 2116 3517 9895 884,P 2138 3217 10221 1808,P 2150 3245 10200 1024,P 2172 3203 10207 2498,P 2209 4276 8667 1352,P 2272 4100 8406 948,P 2392 3443 8667 2286,P 2524 2305 10211 2136,P 2695 2355 9746 2143,P 2717 2294 9692 384,P 2777 2332 9569 1701,P 2892 2234 9513 3279,P 2982 2147 9501 2151,P 3239 3638 7180 1161,P 3283 3335 7165 3764,P 3296 3281 7247 3536,P 3325 3225 7159 2048,P 3355 3330 6875 1856,P 3368 3234 7006 4790,P 3379 3174 7068 1530,P 3396 3210 6974 6747,P 3421 3220 6936 2841,P 3442 3157 7003 2802,P 3494 2934 7065 2499,P 3533 2737 7251 2116]
private def c12_2 : List ZigzagEntry := [P 4202 2145 7250 1861,P 4453 2135 6534 2520,P 1065 6928 8220 2506,P 1087 6757 8293 660,P 1200 6841 7897 94,P 1246 6685 7931 684,P 1263 6657 7928 2426,P 1276 6671 7902 2795,P 1283 6665 7901 2527,P 1293 6637 7918 5221,P 1300 6653 7895 1098,P 1307 6639 7907 2675,P 1383 6501 7843 2237,P 1397 6470 7844 820,P 1458 5237 9577 1146,P 1545 5219 9491 3020,P 1559 5230 9472 5245,P 1570 5178 9507 734,P 1584 5196 9475 4116,P 1606 4993 9666 620,P 1650 5127 9478 1963,P 1672 5095 9489 1761,P 1690 5081 9503 2105,P 1703 5129 9452 2154,P 1742 4992 9556 242,P 1773 4914 9666 1326,P 1795 4992 9545 2479,P 1809 4938 9577 6022,P 2032 4206 9503 1985,P 2080 3899 9578 2882,P 2132 3891 9545 3434,P 2158 3818 9552 6024,P 2352 4100 8206 1728,P 2414 3983 8191 992,P 2509 4036 7913 5080,P 2534 4227 7735 343,P 2609 3695 7925 681,P 2697 4261 7564 1005,P 2742 3532 7843 1918,P 2863 2356 9476 3035,P 3282 3552 6926 1141,P 3303 3479 6944 661,P 3332 3501 6735 3144,P 3343 3411 6806 2817,P 3349 3386 6840 2064,P 3365 3480 6681 3286,P 3379 3327 6806 2798,P 3424 3220 6930 1453,P 3431 3183 6960 2286,P 3453 3205 6921 3503,P 3488 4000 6059 2615,P 3512 3024 6929 4096,P 3635 2861 6726 1496,P 3779 2861 6417 5672,P 4233 2272 6945 1778,P 4265 2295 6738 3563,P 4413 2282 6515 1035,P 4455 2145 6515 939,P 4906 2265 6042 1361,P 624 5774 11416 3718,P 644 5841 11220 2425,P 672 7313 9435 4779,P 703 7353 9396 1021,P 727 7264 9402 2175,P 776 7284 9381 1584,P 816 6999 9437 3018,P 920 5053 11387 2458,P 951 7347 8149 6741,P 995 7308 8113 3795,P 1054 7039 8155 544,P 1109 7349 7884 7168,P 1130 5907 9106 3664,P 1170 7348 7658 11264,P 1193 7220 7678 2007,P 1246 6599 8071 3412,P 1283 5890 8675 3495,P 1311 6740 7802 2295,P 1387 6287 8080 266,P 1436 6384 7871 4065,P 1449 6426 7808 2089,P 1467 6433 7798 402,P 1485 6316 7890 959,P 1507 6461 7751 3834,P 1540 6409 7735 6226,P 1571 5929 8183 1487,P 1597 5304 9425 2119,P 1607 5923 8172 2975,P 1640 5286 9411 5598,P 1664 5836 8184 2525,P 1683 6303 7703 3438,P 1692 6314 7687 3741,P 1708 5849 8154 2958,P 1713 6277 7722 2048,P 1727 5913 8120 3027,P 1732 5848 8145 3054,P 1738 5129 9431 899,P 1749 5188 9404 7168,P 1764 5808 8154 4210,P 1777 5086 9441 4582,P 1789 6121 7882 1373,P 1798 5825 8138 3442,P 1808 6315 7643 3469,P 1864 3596 11426 2378,P 1891 3410 11559 572,P 1932 2909 11640 4920,P 1945 2877 11650 2698,P 1954 2839 11681 4104,P 1962 2843 11669 5122,P 1981 3288 10639 2326,P 1989 2924 11155 2336,P 1995 2771 11382 7168,P 1999 2765 11387 3288,P 2003 2894 11146 842,P 2012 3929 9800 2279,P 2016 2892 11131 4843,P 2022 4361 9456 1103,P 2038 4235 9464 1230,P 2096 4245 9409 3420,P 2133 4162 9406 2460,P 2217 2189 11653 4020,P 2224 2209 11588 4381,P 2230 2194 11588 2787,P 2240 4048 8728 6128,P 2248 2095 11718 2134,P 2265 2110 11374 539,P 2284 2065 11357 1279,P 2329 4276 8157 1024,P 2482 4346 7805 4187]
private def c12_3 : List ZigzagEntry := [P 2530 4292 7708 2142,P 2737 3321 8070 2310,P 2925 3814 7502 1217,P 3234 4065 6720 2130,P 3297 4056 6386 4920,P 3343 3840 6391 1701,P 3361 3835 6335 5638,P 3374 3812 6326 2052,P 3382 3838 6306 2294,P 3407 3944 6223 1345,P 3413 3748 6324 3897,P 3424 3477 6611 1493,P 3439 3738 6307 2625,P 3448 3717 6320 3533,P 3454 3739 6296 1836,P 3464 3702 6335 2031,P 3494 4222 5826 1597,P 3503 4019 5942 6318,P 3513 4022 5915 7168,P 3519 4013 5918 1287,P 3524 3956 5971 1752,P 3570 3807 5909 794,P 3741 3035 6339 2523,P 3860 3034 6221 4618,P 3871 3005 6209 3189,P 4060 2865 6160 6858,P 4207 4222 5118 2155,P 4217 3982 5267 5142,P 4226 3953 5274 1345,P 4229 3939 5289 6988,P 4237 3943 5270 3072,P 4257 3755 5315 558,P 4323 3675 5233 4530,P 4421 2321 6422 1781,P 4434 2317 6388 4084,P 4455 3338 5322 5202,P 4577 2325 6215 2575,P 4608 2218 6240 2272,P 4698 2151 6208 2740,P 4916 2216 6030 1217,P 4945 2178 6014 2279,P 4952 2314 5848 3199,P 5067 3075 4994 1643,P 5071 2317 5726 403,P 5130 2691 5236 3823,P 5270 2030 5785 4104,P 5401 1847 6031 2665,P 5411 2322 5531 2995,P 5438 1846 5939 1652,P 5517 2132 5582 1351,P 5600 1646 6279 1717,P 5656 1591 6282 3727,P 5755 2024 5528 6738,P 5831 1948 5551 729,P 5957 1831 5632 2340,P 576 5628 12204 4071,P 624 5463 12239 633,P 636 5494 12066 7168,P 661 5402 12327 5804,P 679 5641 11422 443,P 697 5686 11261 4654,P 711 6100 10640 1851,P 723 5627 11335 3924,P 730 5832 10887 643,P 761 5653 11145 1885,P 797 5662 11081 1666,P 877 4890 12240 4778,P 928 4784 12048 2487,P 955 6154 9327 3280,P 965 4768 11849 4530,P 975 4687 12208 3254,P 988 4897 11437 4242,P 999 7016 8242 3734,P 1011 6312 8843 3442,P 1019 4806 11597 1980,P 1046 6161 9051 2504,P 1061 6429 8633 4493,P 1085 6456 8616 2307,P 1128 4512 12274 1009,P 1140 4523 12197 1896,P 1155 5301 10219 7168,P 1172 5648 9358 6800,P 1184 6083 8703 1377,P 1203 5658 9252 313,P 1217 4890 10640 2390,P 1236 6996 7739 1635,P 1262 5707 8969 1962,P 1280 5991 8606 698,P 1294 5949 8621 503,P 1312 5682 8950 3922,P 1319 5720 8916 4730,P 1353 6407 8006 3412,P 1396 6996 7580 370,P 1416 5789 8526 1810,P 1429 5916 8338 3244,P 1443 5526 8969 2036,P 1458 5783 8470 1936,P 1475 5811 8402 5077,P 1487 5879 8336 3282,P 1503 6483 7739 554,P 1513 5975 8223 3982,P 1537 5912 8241 1858,P 1556 5889 8246 2048,P 1573 5888 8223 3186,P 1586 5889 8208 698,P 1594 5691 8403 7168,P 1606 6382 7705 3766,P 1635 6664 7552 2178,P 1669 6289 7739 2932,P 1682 6293 7716 6140,P 1690 5719 8293 4124,P 1702 6121 7936 3513,P 1718 6609 7549 4005,P 1727 6271 7714 2760,P 1738 6266 7713 5669,P 1746 5623 8400 1836,P 1762 6179 7785 3797,P 1767 5169 9414 7168,P 1774 5460 8710 4658,P 1781 6377 7625 2415,P 1788 6142 7814 2351,P 1795 6255 7710 4619,P 1805 5641 8319 1967,P 1813 5104 9423 7168,P 1819 5077 9433 7168,P 1875 3133 12145 3082,P 1886 3336 11681 3064,P 1895 3426 11542 3727]
private def c12_4 : List ZigzagEntry := [P 1939 2656 12088 5266,P 1944 2663 12062 3504,P 1952 2722 11931 4468,P 1959 2969 11503 649,P 1988 2455 12247 2009,P 1997 2779 11365 1792,P 2007 2931 11086 4590,P 2023 2540 11839 1112,P 2033 2651 11417 1541,P 2040 2525 11756 7168,P 2044 3151 10565 4241,P 2054 3744 9765 7168,P 2063 3406 10094 3101,P 2074 2519 11643 1105,P 2080 3168 10399 1979,P 2090 3660 9765 6574,P 2098 3321 10096 1647,P 2111 2705 11064 4799,P 2126 3407 9954 5218,P 2135 3343 10009 2524,P 2145 2890 10748 672,P 2151 2910 10723 3628,P 2161 3405 9921 3692,P 2166 2781 10869 2655,P 2170 3302 10019 3077,P 2176 3371 9955 4096,P 2181 3287 10037 1339,P 2212 1905 12302 2479,P 2226 1905 12212 4689,P 2238 2257 11507 4104,P 2257 1799 12257 2376,P 2277 1808 12031 4189,P 2307 1793 11908 4096,P 2321 3770 8514 214,P 2358 1699 12101 3308,P 2469 3396 8630 5745,P 2477 1620 12192 4096,P 2488 2109 10579 3401,P 2499 4013 7958 3879,P 2523 2887 9056 2262,P 2530 1985 10592 7168,P 2569 2207 10083 2048,P 2655 2830 8728 1040,P 2713 3432 7990 7168,P 2778 3413 7867 1753,P 2862 2004 9823 3413,P 2940 3409 7699 2411,P 3065 2729 8282 3751,P 3319 4337 6147 7168,P 3349 3463 6749 4393,P 3367 4275 6116 7168,P 3410 4176 6120 5584,P 3449 3321 6715 2178,P 3477 4341 5882 3032,P 3493 4236 5820 3726,P 3505 4114 5877 2611,P 3715 3079 6372 5483,P 3858 3573 5701 4677,P 4191 4341 5168 4136,P 4201 4300 5108 7168,P 4207 4114 5189 1396,P 4213 4309 5062 875,P 4216 4301 5058 3353,P 4224 2279 6952 3979,P 4234 4056 5174 2248,P 4240 2196 7015 4395,P 4248 1990 7290 5099,P 4265 4272 4949 368,P 4287 4113 4991 4671,P 4329 2196 6697 2773,P 4422 3427 5314 3668,P 4453 3313 5366 357,P 4571 3212 5367 1597,P 4575 3240 5302 5611,P 4698 2115 6244 4010,P 4914 2223 6026 2412,P 4949 2823 5352 5319,P 5010 2182 5865 4896,P 5073 2719 5324 816,P 5103 2014 5949 5113,P 5397 2356 5548 2978,P 5403 2316 5560 720,P 5438 3440 4622 3514,P 5517 3357 4632 2081,P 5600 3277 4648 2724,P 5760 3185 4632 2739,P 5937 2627 4861 4814,P 635 6577 10199 1448,P 694 6795 9711 2792,P 730 5857 10867 2743,P 770 6776 9586 488,P 805 6655 9669 7168,P 909 7336 8271 186,P 932 5275 11026 4214,P 982 4786 11788 4113,P 1001 6247 9003 4196,P 1016 6327 8808 2651,P 1059 6673 8391 2161,P 1083 4810 11487 1622,P 1102 4778 11537 2350,P 1137 6983 7985 1112,P 1150 5838 9144 7168,P 1175 4563 11862 1590,P 1202 4612 11684 1216,P 1216 5753 9016 4164,P 1226 6663 7990 3695,P 1245 6607 8057 4410,P 1274 6925 7746 2556,P 1300 5315 9875 2857,P 1313 5170 9943 2048,P 1324 5089 10017 4701,P 1411 5941 8345 461,P 1443 7023 7500 6585,P 1472 5202 9586 3072,P 1487 6319 7887 4411,P 1512 6845 7534 1580,P 1529 5032 9711 2281,P 1547 6751 7550 1066,P 1555 5753 8385 1692,P 1578 6720 7550 2006,P 1598 5709 8382 2872,P 1652 5982 8125 3568,P 1679 4995 9586 3608,P 1689 6174 7828 533,P 1707 5013 9563 5877,P 1728 4782 9939 1671,P 1741 6602 7540 956,P 1757 5891 8125 3600]
private def c12_5 : List ZigzagEntry := [P 1780 4840 9873 6902,P 1788 4913 9663 1969,P 1798 6629 7485 1458,P 1803 5876 8118 7168,P 1874 3834 11039 1416,P 1890 3350 11667 940,P 1938 2602 12277 4946,P 1959 2686 11974 186,P 2010 4066 9670 4938,P 2042 3826 9710 2035,P 2064 2405 12160 7168,P 2093 3490 9936 1539,P 2117 3755 9614 1454,P 2123 3654 9709 1987,P 2136 4022 9446 6893,P 2144 2693 11039 1914,P 2155 3390 9941 7168,P 2163 3388 9938 4946,P 2177 2837 10786 3754,P 2216 1894 12281 7168,P 2231 3779 9001 6079,P 2237 1912 12173 4221,P 2248 2268 11487 438,P 2309 1814 11862 1367,P 2465 3380 8648 874,P 2483 2098 10615 1731,P 2498 2056 10599 2766,P 2515 2897 9054 7168,P 2571 2114 10189 6763,P 2742 3334 8041 6016,P 3060 2229 9412 4546,P 3288 4006 6436 4186,P 3328 3809 6437 7168,P 3355 3844 6356 6118,P 3371 3655 6491 5166,P 3385 3314 6819 1900,P 3419 3271 6829 1565,P 3434 3960 6181 4077,P 3456 3605 6456 4861,P 3460 3946 6174 3947,P 3468 3173 6943 3358,P 3496 2829 7214 2273,P 3508 3951 5996 6531,P 3519 4020 5911 2809,P 3734 2903 6489 3874,P 3860 3024 6231 6646,P 4194 2265 7200 2406,P 4220 4071 5186 7168,P 4227 2056 7273 306,P 4236 2213 7001 7168,P 4288 3889 5115 4249,P 4418 3526 5221 1783,P 4455 3520 5140 2890,P 4515 3309 5233 1423,P 4608 3442 5016 4552,P 4914 2944 5305 2460,P 5069 2739 5309 4396,P 5276 2130 5669 6219,P 5404 2356 5527 1156,P 5522 1843 5858 4296,P 5606 2846 4788 639,P 5866 2693 4785 3070,P 673 6908 9665 1520,P 696 5712 11222 483,P 732 6844 9591 2472,P 756 6354 10019 2992,P 777 6354 9998 1627,P 804 5802 10820 7168,P 938 6457 8975 371,P 1014 6996 8236 1977,P 1067 6334 8725 2031,P 1151 5943 9000 4274,P 1188 6069 8707 3139,P 1200 6732 7997 2823,P 1230 5988 8658 7168,P 1252 5919 8682 2494,P 1273 5860 8720 6326,P 1288 6669 7892 1983,P 1345 7144 7584 2781,P 1389 5816 8526 1262,P 1427 5827 8429 7168,P 1448 6279 7984 5451,P 1478 5780 8459 795,P 1531 5737 8429 3930,P 1560 6395 7731 4047,P 1581 5501 8794 3612,P 1596 5905 8187 2347,P 1630 6660 7558 1234,P 1662 5809 8212 970,P 1695 6354 7670 4096,P 1714 6275 7723 3186,P 1777 6111 7892 1486,P 1972 2526 12237 1156,P 2042 3767 9768 4230,P 2049 2726 11219 2010,P 2089 3807 9618 6285,P 2110 3763 9618 4950,P 2121 3767 9604 7168,P 2135 3639 9713 891,P 2164 3722 9606 2531,P 2392 3671 8436 3850,P 2571 3080 8651 3124,P 2893 3767 7567 3072,P 3406 3729 6354 3874,P 3516 2849 7128 6052,P 4206 4363 5052 1312,P 4952 2825 5344 2476,Z 353 8684 9758 [(F,8683),(T,9973),(F,9618),(T,9758)] 9799,Z 312 7989 10848 [(T,7999),(F,7998),(T,9815),(F,9814),(T,10144),(F,10109),(T,10901),(F,10845),(T,10848)] 1333,Z 327 7970 10838 [(F,7969),(T,9766),(F,9765),(T,9769),(F,9713),(T,10838)] 4955,Z 339 8684 9810 [(F,8683),(T,9973),(F,9633),(T,9810)] 784,Z 1907 4155 10347 [(F,4153),(T,10445),(F,10435),(T,10470),(F,10344),(T,10347)] 8768,Z 1134 6970 8002 [(F,6968),(T,6978),(F,6438),(T,6495),(F,6000),(T,8002)] 3757,Z 3352 3859 6360 [(F,3683),(T,6686),(F,6354),(T,6360)] 12882,Z 1883 3758 11090 [(F,3742),(T,10034),(F,10032),(T,11090)] 10240,Z 1125 5957 9066 [(F,5952),(T,7954),(F,7863),(T,8358),(F,8356),(T,8686),(F,8681),(T,9066)] 1248,Z 1840 4198 11099 [(F,4175),(T,7178),(F,7143),(T,10432),(F,10306),(T,11099)] 7168,Z 1124 5242 10373 [(T,5957),(F,5955),(T,7957),(F,7956),(T,9738),(F,9733),(T,9824),(F,9818),(T,9838),(F,9834),(T,10164),(F,10163),(T,10373)] 1823,Z 405 7902 10755 [(F,7818),(T,7839),(F,7838),(T,9635),(F,9633),(T,10755)] 3652,Z 1116 5298 10373 [(T,6013),(F,6011),(T,8013),(F,8012),(T,9829),(F,9818),(T,9838),(F,9834),(T,10164),(F,10163),(T,10373)] 5345,Z 2305 3879 8537 [(F,3548),(T,6551),(F,6549),(T,6555),(F,6535),(T,8537)] 5409,Z 1109 7138 8062 [(F,6802),(T,6803),(F,6473),(T,6488),(F,6487),(T,6497),(F,6002),(T,8004),(F,8003),(T,8533),(F,8531),(T,8557),(F,8062)] 541,Z 3230 3799 6984 [(F,3798),(T,3823),(F,3767),(T,6770),(F,6768),(T,6984)] 7288,Z 1950 3809 10244 [(T,4145),(F,4129),(T,10424),(F,10242),(T,10244)] 3818,Z 2190 4186 9035 [(F,4184),(T,7187),(F,7149),(T,9151),(F,9025),(T,9035)] 7168,Z 4196 4087 5327 [(T,4089),(F,3053),(T,6056),(F,5341),(T,5347),(F,5327)] 7483,Z 1922 4288 9951 [(F,4268),(T,4270),(F,4184),(T,7187),(F,7137),(T,7138),(F,6956),(T,6957),(F,6663),(T,8665),(F,8664),(T,9951)] 3216,Z 2226 3877 8931 [(F,3873),(T,6876),(F,6755),(T,6965),(F,6929),(T,8931)] 6575]
private def c12_6 : List ZigzagEntry := [Z 590 7009 10041 [(T,7135),(F,7128),(T,9131),(F,8949),(T,8964),(F,8754),(T,10041)] 2644,Z 654 6077 10926 [(F,6063),(T,8065),(F,8064),(T,8559),(F,8553),(T,9840),(F,9834),(T,10164),(F,10134),(T,10926)] 932,Z 1245 6671 7946 [(T,8673),(F,8343),(T,8353),(F,7858),(T,7946)] 6854,Z 847 6877 9010 [(F,6875),(T,7085),(F,7065),(T,9067),(F,9057),(T,9060),(F,9010)] 5447,Z 3209 4040 6849 [(T,4043),(F,3832),(T,6835),(F,6816),(T,6851),(F,6849)] 31285,Z 2393 3743 8362 [(F,3658),(T,8678),(F,8676),(T,8686),(F,8356),(T,8362)] 7664,Z 862 6966 8825 [(T,6976),(F,6974),(T,8976),(F,8766),(T,8825)] 20586,Z 4409 2323 6486 [(T,2343),(F,2336),(T,5339),(F,5336),(T,6546),(F,6481),(T,6486)] 18905,Z 218 8831 10236 [(F,8825),(T,9035),(F,9032),(T,10319),(F,10294),(T,10295),(F,10291),(T,10306),(F,9766),(T,9767),(F,9752),(T,10082),(F,10026),(T,10236)] 1721,Z 1178 6816 7952 [(F,6486),(T,6496),(F,6001),(T,8003),(F,7945),(T,7952)] 7168,Z 575 5950 11560 [(F,5866),(T,7868),(F,7859),(T,8354),(F,8344),(T,8674),(F,8673),(T,9960),(F,9945),(T,11031),(F,11027),(T,11560)] 551,Z 900 6502 9055 [(F,6496),(T,6531),(F,6529),(T,6549),(F,6546),(T,6876),(F,6856),(T,8858),(F,8848),(T,9184),(F,9180),(T,9181),(F,9055)] 1649,Z 1505 6535 7698 [(F,6529),(T,6531),(F,6001),(T,8003),(F,7697),(T,7698)] 3916,Z 4241 3882 5322 [(F,3552),(T,3554),(F,2338),(T,5342),(F,5322)] 10143,Z 112 9202 11099 [(F,9193),(T,9194),(F,9180),(T,9181),(F,9146),(T,11225),(F,11099)] 1793,Z 34 10468 11120 [(F,10467),(T,10481),(F,10480),(T,11272),(F,11237),(T,11240),(F,11114),(T,11120)] 4799,Z 3266 4008 6547 [(T,7011),(F,6801),(T,6816),(F,6486),(T,6531),(F,6529),(T,6549),(F,6546),(T,6547)] 802,Z 851 5346 11498 [(F,5345),(T,6885),(F,6859),(T,6861),(F,6851),(T,8853),(F,8803),(T,10090),(F,10034),(T,11498)] 7168,Z 3219 3689 7179 [(F,3683),(T,3977),(F,3975),(T,4031),(F,4028),(T,7031),(F,7021),(T,7182),(F,7178),(T,7179)] 2080,Z 3217 3987 6846 [(F,3776),(T,6779),(F,6776),(T,6832),(F,6814),(T,6849),(F,6846)] 7074,Z 3579 3068 6640 [(F,2343),(T,2345),(F,2344),(T,3554),(F,3518),(T,3848),(F,3637),(T,6640)] 3647,Z 1964 4285 9824 [(F,4088),(T,7091),(F,6551),(T,8553),(F,8531),(T,9824)] 8100,Z 519 6803 11045 [(F,6662),(T,9951),(F,9949),(T,10741),(F,10740),(T,10824),(F,10823),(T,10879),(F,10876),(T,10891),(F,10835),(T,11045)] 1112,Z 2185 4103 9259 [(F,4093),(T,4095),(F,4089),(T,4285),(F,4284),(T,7287),(F,7257),(T,9259)] 4993,Z 565 7203 9964 [(F,7187),(T,11268),(F,10755),(T,10756),(F,9964)] 14030]
private def s12 : List ZigzagEntry := ((c12_0 ++ (c12_1 ++ c12_2)) ++ ((c12_3 ++ c12_4) ++ (c12_5 ++ c12_6)))
private def c13_0 : List ZigzagEntry := [B 25 11375 179200,B 50 11153 93184,B 78 11106 82708,B 175 10487 79385,B 207 10332 87504,B 231 10310 67540,B 309 10116 64512,B 334 10099 44882,B 393 10045 67564,B 434 10028 45056,B 825 9200 78848,B 857 9045 74113,B 881 9023 34298,B 959 8829 14336,B 984 8812 45056,B 1043 8758 21504,B 1084 8741 33893,B 1331 8532 69557,B 1359 8486 35840,B 1419 8433 28672,B 1459 8415 33792,B 1612 8359 51244,B 1637 8342 11264,B 1686 8324 8855,B 1805 8299 7168,B 3208 7078 57344,B 3236 7027 69307,B 3310 6862 28672,B 3338 6815 14336,B 3393 6768 30023,B 3438 6744 14336,B 3697 6530 34531,B 3772 6447 35840,B 4901 6063 57071,B 4924 5999 21670,B 5186 5868 30051,B 5739 5732 19789,A 2274 12112 22528,A 2286 11957 21504,A 2300 11914 48148,A 2324 11307 11264,A 2336 11218 22528,A 2361 10962 21504,A 2373 10877 11264,A 2397 10760 45056,A 2422 10688 22528,A 2455 10660 50176,A 2544 9228 22528,A 2556 9139 33394,A 2581 8883 21504,A 2593 8798 11264,A 2617 8681 45056,A 2642 8609 22528,A 2675 8581 86016,A 2753 7998 22528,A 2779 7872 43008,A 2791 7822 22528,A 2826 7762 56320,A 2905 7553 45056,A 2928 7497 45056,A 3010 7423 101282,A 3034 7392 132669,A 3537 4342 31744,A 3547 4209 44109,A 3559 4127 101376,A 3584 3871 90112,A 3598 3784 45056,A 3622 3653 22528,A 3647 3595 45056,A 3746 3062 45056,A 3758 2973 45056,A 3782 2853 28672,A 3906 2548 45056,A 4467 1291 111288,A 4479 1241 145396,A 4615 866 123904,A 5111 351 150528,P 516 6118 12191 262,P 596 5612 12201 563,P 642 5498 12049 1362,P 669 5538 11773 4773,P 680 5578 11674 53,P 690 5528 11722 430,P 705 5565 11608 1506,P 716 5578 11548 5519,P 722 5553 11562 750,P 733 5416 12041 3509,P 758 5417 11972 3288,P 775 5500 11561 3897,P 877 4917 12167 1740,P 953 4867 11722 1748,P 967 4817 11733 1069,P 990 4869 11593 530,P 1002 4753 11804 2988,P 1009 4705 12046 3354,P 1044 4702 11972 1414,P 1137 4563 12079 3465,P 1149 4529 12172 4747,P 1181 4646 11686 1073,P 1192 4645 11667 5286,P 1212 4607 11637 1812,P 1232 4593 11596 2053,P 1255 4633 11492 3594,P 1299 4562 11546 432,P 1367 4427 12167 2746,P 1437 4637 11013 2995,P 1520 4590 10924 763,P 1681 4430 11537 4818,P 1888 3161 12042 5565,P 1942 2659 12079 369,P 1959 2620 12172 1762,P 2002 2495 12059 744,P 2035 2554 11743 709,P 2045 2550 11699 1990,P 2070 2547 11628 1565,P 2078 2416 12076 1422,P 2091 2526 11595 2699,P 2111 2455 11743 1631,P 2136 2558 11476 3981,P 2217 2120 11757 1927,P 2233 1941 12065 1239,P 2276 1828 12009 2838,P 2337 1866 11664 2686,P 2479 1623 12185 1742,P 2504 2071 10559 3048,P 2610 1646 11502 684,P 2856 1835 10183 2725,P 647 6024 11005 3222]
private def c13_1 : List ZigzagEntry := [P 692 6017 10802 2390,P 760 5835 10829 1287,P 778 5578 11460 1596,P 794 5547 11467 1115,P 801 5563 11458 3766,P 815 5538 11465 2395,P 968 5320 10799 2201,P 1070 4873 11455 1442,P 1142 5207 10318 799,P 1153 5134 10416 4093,P 1158 5112 10434 4254,P 1191 5222 10084 2245,P 1202 4972 10469 2294,P 1214 5297 9959 2479,P 1218 5151 10095 7168,P 1222 5288 9944 7168,P 1230 5001 10308 346,P 1236 5012 10290 4525,P 1250 5123 10053 306,P 1261 4993 10256 1653,P 1267 4950 10338 4045,P 1297 4642 11455 2392,P 1374 5323 9629 3072,P 1387 5154 9750 2477,P 1401 4832 10305 2846,P 1426 4788 10339 1096,P 1468 4611 11004 1741,P 1500 5273 9527 2659,P 1508 4982 9813 3437,P 1523 4811 10129 406,P 1544 4853 10024 1484,P 1572 4637 10789 1785,P 1628 4837 9956 2447,P 1685 4621 10702 4295,P 1894 3518 11465 1538,P 1981 3354 10539 1432,P 2008 3036 11001 331,P 2031 3540 10038 4631,P 2045 3034 10800 2550,P 2056 3015 10802 3072,P 2069 3345 10143 5243,P 2086 3041 10706 1557,P 2107 3245 10237 6144,P 2125 2847 10814 1785,P 2143 2559 11468 1524,P 2165 2562 11457 1507,P 2238 2307 11471 1452,P 2353 3244 9053 7168,P 2485 2330 10303 863,P 2505 2239 10289 2122,P 2607 2151 10046 1976,P 2703 2320 9713 1247,P 2714 2260 9732 5913,P 2750 2260 9648 1255,P 2861 2019 9807 7168,P 2977 2015 9642 5298,P 3313 3200 7290 1447,P 718 7008 9521 1977,P 726 6843 9597 2071,P 751 6534 9888 1814,P 772 6342 10010 2392,P 792 6202 10220 2274,P 802 6226 10201 604,P 817 6184 10226 1081,P 975 6843 8396 1296,P 999 6545 8640 5918,P 1007 7005 8230 3226,P 1032 6528 8610 3631,P 1042 6346 8736 1611,P 1052 6241 8927 2200,P 1060 6236 8923 828,P 1078 6233 8916 2438,P 1083 6209 8924 920,P 1088 6208 8922 2872,P 1101 6198 8924 3185,P 1175 6843 7950 3801,P 1225 5319 9923 1389,P 1250 5321 9897 2549,P 1301 5001 10211 2472,P 1348 5336 9680 695,P 1409 5343 9565 1469,P 1428 5141 9691 1024,P 1441 5137 9678 3595,P 1471 4850 10203 515,P 1505 5289 9502 180,P 1513 5259 9511 866,P 1530 5218 9521 522,P 1540 5199 9517 3415,P 1562 5012 9681 2643,P 1592 4833 10000 5894,P 1605 4826 9997 5075,P 1635 5000 9623 3084,P 1664 5002 9590 1994,P 1679 4832 9914 2383,P 1706 4860 9887 1570,P 1744 4827 9885 2381,P 1792 4702 10201 1223,P 2015 3513 10213 1363,P 2055 3527 9999 3631,P 2076 3562 9916 3823,P 2085 3520 9926 1688,P 2094 3510 9924 7168,P 2106 3552 9891 4706,P 2122 3514 9892 2890,P 2139 3344 10004 1783,P 2151 3324 10011 1676,P 2173 3205 10206 452,P 2213 4094 8792 1099,P 2290 3505 8941 2804,P 2467 3173 8945 2749,P 2530 3814 8033 1954,P 2698 2352 9745 4344,P 2721 2233 9747 398,P 2778 2323 9571 3689,P 2893 2226 9515 1564,P 3024 1869 9908 2929,P 3248 3601 7250 1657,P 3283 3339 7159 1589,P 3297 3326 7144 4387,P 3326 3429 6820 6900,P 3356 3345 6854 2192,P 3370 3186 7065 2124,P 3379 3184 7053 3462,P 3397 3161 7064 1603,P 3422 3188 6965 4096,P 3442 3158 7002 4042,P 3495 2934 7064 4669,P 3575 2850 6855 3072]
private def c13_2 : List ZigzagEntry := [P 4203 2142 7251 3637,P 781 6958 9478 1300,P 1065 6930 8218 3165,P 1087 6798 8271 838,P 1230 6798 7848 1212,P 1251 6688 7915 403,P 1264 6653 7931 2215,P 1277 6639 7932 2982,P 1284 6631 7933 4005,P 1295 6640 7914 1701,P 1301 6649 7901 2365,P 1307 6648 7898 4005,P 1390 6490 7836 3395,P 1398 6468 7845 1567,P 1472 5122 9667 1981,P 1546 5217 9492 3093,P 1561 5216 9479 1217,P 1570 5210 9475 3052,P 1588 5179 9489 636,P 1630 5145 9485 1222,P 1651 5101 9504 2764,P 1675 5098 9487 4691,P 1696 5141 9452 5014,P 1708 5069 9506 3468,P 1744 5005 9551 4459,P 1778 4944 9583 2339,P 1796 4908 9662 882,P 1812 4902 9660 1552,P 2045 4171 9488 2049,P 2083 4036 9492 1827,P 2138 3689 9667 1405,P 2164 3813 9552 1144,P 2357 4066 8222 189,P 2429 3808 8276 2628,P 2510 4025 7919 3882,P 2536 3886 7919 1074,P 2612 3689 7926 4075,P 2708 3551 7903 3464,P 2743 3561 7819 3290,P 2892 2346 9448 2497,P 3287 3530 6928 3928,P 3304 3478 6944 1555,P 3333 3442 6792 2616,P 3343 3426 6791 2126,P 3356 3517 6681 2457,P 3367 3365 6790 1365,P 3380 3325 6807 2108,P 3424 3236 6921 2659,P 3431 3217 6926 2813,P 3453 3209 6918 3649,P 3488 4019 6033 850,P 3514 2989 6948 1081,P 3696 2999 6516 3072,P 3779 2863 6415 4695,P 4233 2280 6942 2216,P 4265 2321 6726 165,P 4413 2286 6513 963,P 4456 2139 6519 3331,P 473 6297 12262 4405,P 630 5761 11432 2074,P 645 5840 11220 4743,P 673 7244 9461 1103,P 704 7351 9396 3115,P 731 7261 9401 3579,P 777 7023 9442 5471,P 908 7363 8260 5941,P 921 5046 11419 3600,P 952 7334 8153 7116,P 998 6118 9292 5529,P 1057 6219 8938 5950,P 1111 7334 7889 3072,P 1133 7243 7801 7168,P 1171 7364 7646 9371,P 1206 7347 7623 7168,P 1253 7074 7660 3438,P 1285 6974 7684 1870,P 1312 5928 8623 5243,P 1389 7074 7524 329,P 1438 6983 7524 6839,P 1449 6421 7813 4055,P 1468 6326 7890 5116,P 1487 6398 7808 3339,P 1512 6465 7735 599,P 1541 6425 7717 4287,P 1573 5928 8183 1925,P 1598 6408 7683 1978,P 1607 5903 8183 2643,P 1646 6345 7692 1024,P 1665 6322 7696 5406,P 1687 5300 9389 1361,P 1693 5109 9463 5408,P 1709 5926 8124 6221,P 1714 6276 7722 1790,P 1728 5112 9444 2914,P 1734 6317 7665 2596,P 1739 5106 9444 2564,P 1757 5812 8156 2286,P 1768 5812 8150 1597,P 1777 5170 9405 1708,P 1790 6263 7691 4373,P 1800 5079 9440 2076,P 1809 5052 9463 1760,P 1867 3089 12349 7168,P 1893 3601 11332 1628,P 1932 2765 11896 2091,P 1945 2793 11776 5004,P 1957 2915 11559 2430,P 1970 2909 11374 2248,P 1981 2808 11400 5502,P 1992 2780 11377 2303,P 1996 2883 11185 3468,P 1999 2888 11161 1024,P 2003 2891 11149 6326,P 2012 2930 11082 7168,P 2016 2811 11256 6421,P 2023 4356 9457 3800,P 2039 4232 9464 1786,P 2102 4109 9436 1622,P 2139 4025 9441 557,P 2217 2125 11749 3158,P 2224 2084 11779 4539,P 2230 2078 11779 2629,P 2241 3837 8938 687,P 2256 2194 11374 4381,P 2268 3341 9263 1859,P 2289 3270 9272 1351,P 2350 4358 8119 776,P 2482 4365 7795 7168]
private def c13_3 : List ZigzagEntry := [P 2532 4299 7703 1366,P 2737 3322 8069 5038,P 2940 3414 7694 5842,P 3243 4065 6711 5038,P 3298 4022 6405 4517,P 3344 3740 6476 2760,P 3364 3812 6350 3354,P 3375 4052 6189 3475,P 3386 4047 6184 4136,P 3407 3657 6420 4222,P 3416 3682 6394 3313,P 3426 3684 6380 1580,P 3441 3723 6321 1301,P 3449 3943 6183 664,P 3457 3736 6296 5332,P 3464 3912 6215 4593,P 3497 4049 5948 569,P 3504 3958 6004 3393,P 3513 4057 5894 4096,P 3520 4049 5895 2409,P 3531 4292 5706 5026,P 3614 3688 5920 6058,P 3779 2950 6328 897,P 3861 3029 6224 3199,P 3893 3238 5935 3620,P 4060 2742 6283 4406,P 4207 4226 5114 1387,P 4218 4032 5214 7168,P 4226 4022 5205 7168,P 4230 3965 5255 3279,P 4237 3946 5267 2026,P 4257 3842 5228 3475,P 4350 3723 5149 4785,P 4422 3424 5316 3636,P 4449 2193 6479 4566,P 4459 3492 5152 2704,P 4578 2313 6223 1429,P 4614 2201 6242 3734,P 4775 2027 6283 2762,P 4916 2300 5948 3272,P 4947 4070 4644 2264,P 4961 2325 5813 2751,P 5067 2737 5327 1659,P 5074 2285 5744 6362,P 5192 2725 5141 1130,P 5276 2131 5668 1436,P 5401 2322 5558 4173,P 5417 1847 5976 730,P 5438 2212 5573 3820,P 5522 1846 5855 5516,P 5600 2068 5582 3244,P 5732 1843 5738 2872,P 5755 1859 5693 1149,P 5831 1996 5503 3367,P 5957 1611 6127 2717,P 582 5605 12256 1851,P 624 5447 12271 2091,P 637 5463 12184 491,P 661 5408 12312 738,P 681 5511 11774 4052,P 703 5413 12123 633,P 712 5627 11365 2659,P 724 5525 11601 1032,P 730 5737 11077 3238,P 761 5626 11257 5077,P 807 5681 11029 3665,P 902 4743 12302 2130,P 931 4761 12115 3165,P 955 6143 9352 6012,P 966 4779 11816 3827,P 976 6723 8514 2504,P 988 4732 11899 2130,P 1000 7013 8241 2133,P 1012 6469 8670 9672,P 1019 4971 11135 4148,P 1046 6524 8601 1981,P 1062 6429 8632 2089,P 1103 6289 8750 2765,P 1129 4548 12146 7168,P 1142 4576 12026 2130,P 1156 5058 10550 1440,P 1173 4554 11881 3925,P 1184 4576 11783 5038,P 1203 6029 8712 3934,P 1223 5746 9004 7168,P 1237 5810 8843 3726,P 1263 5916 8669 2527,P 1280 5722 8937 4117,P 1295 5976 8606 1305,P 1313 5711 8920 6230,P 1320 5888 8648 3588,P 1360 6430 7970 2213,P 1399 5976 8337 5132,P 1420 6949 7570 1104,P 1431 5068 9799 3852,P 1445 6284 7983 4467,P 1462 6913 7577 2035,P 1476 6262 7987 2666,P 1488 5794 8420 5351,P 1503 5723 8501 2080,P 1513 6787 7583 2443,P 1542 5931 8210 7168,P 1560 6174 7959 2688,P 1574 5661 8477 7168,P 1587 6382 7717 2881,P 1595 6730 7528 4849,P 1607 5675 8420 1817,P 1650 5630 8479 2150,P 1672 5804 8208 1777,P 1683 6294 7712 1329,P 1691 6170 7841 2016,P 1706 5720 8286 581,P 1718 5663 8330 2361,P 1729 5544 8604 5695,P 1741 6261 7725 4097,P 1746 5654 8321 4560,P 1763 6271 7692 4408,P 1768 6148 7814 3729,P 1774 5625 8380 5163,P 1782 6135 7841 4277,P 1788 6169 7787 4235,P 1795 5675 8276 2215,P 1806 5511 8599 3116,P 1813 5766 8175 2702,P 1860 3220 12058 2044,P 1875 3097 12271 5077,P 1886 3276 11796 2343,P 1895 3408 11558 3665]
private def c13_4 : List ZigzagEntry := [P 1939 2651 12098 3422,P 1946 2673 12026 2056,P 1953 2828 11692 4300,P 1961 2972 11501 7168,P 1988 2486 12131 1906,P 1997 2803 11301 1460,P 2008 2779 11335 2477,P 2024 2535 11846 1228,P 2033 2410 12247 5159,P 2041 2684 11301 4298,P 2045 2673 11314 1075,P 2056 3741 9765 7168,P 2066 3104 10649 4467,P 2075 3115 10582 7168,P 2083 2688 11149 842,P 2090 2814 10922 2054,P 2099 2809 10920 3987,P 2113 3397 9986 1856,P 2126 2708 11040 4593,P 2135 3478 9902 1024,P 2145 3273 10096 4403,P 2152 2710 11011 2810,P 2162 3274 10079 1386,P 2167 3371 9962 2273,P 2171 3303 10018 5443,P 2176 3297 10020 7168,P 2181 3265 10078 4758,P 2212 1969 12120 1617,P 2229 2050 11853 7168,P 2239 2188 11582 868,P 2257 1808 12241 2979,P 2283 2172 11175 5151,P 2308 1829 11839 6056,P 2322 3155 9308 2387,P 2387 2214 10775 3727,P 2469 3331 8704 2319,P 2479 2188 10589 6300,P 2490 1612 12028 3639,P 2504 1591 11998 3441,P 2527 1588 11884 5065,P 2531 2673 9353 3005,P 2570 1909 10645 2776,P 2655 3928 7720 6476,P 2725 3376 8040 2695,P 2820 3465 7791 3881,P 2870 3466 7750 801,P 2977 3670 7580 2155,P 3273 4241 6313 4096,P 3330 4309 6141 6293,P 3353 4344 6111 3015,P 3369 3657 6491 2946,P 3413 3323 6749 3890,P 3450 3301 6734 6487,P 3477 4351 5879 3886,P 3494 4054 5945 7168,P 3517 2986 6947 7168,P 3738 4113 5536 2497,P 3858 3193 6081 1610,P 4192 4352 5163 4916,P 4201 4301 5107 3199,P 4208 4330 5062 4916,P 4213 4115 5172 4064,P 4216 3973 5276 1767,P 4225 2067 7261 1894,P 4235 2223 6997 1302,P 4244 1958 7360 4096,P 4250 4354 4947 1994,P 4283 2210 6793 3517,P 4287 4114 4990 3161,P 4350 3772 5100 5697,P 4424 3441 5277 2484,P 4456 3326 5337 1470,P 4571 3575 5004 6958,P 4577 1820 6894 2824,P 4698 2112 6247 2972,P 4916 2902 5356 1773,P 4950 2823 5349 1849,P 5067 2707 5362 2085,P 5074 3073 4975 2854,P 5130 2175 5752 1024,P 5398 2349 5545 3159,P 5404 3071 4812 1257,P 5439 3441 4617 4894,P 5517 2126 5588 6905,P 5601 2144 5500 2703,P 5810 2746 4784 3506,P 5942 1845 5633 1342,P 667 6728 9862 7168,P 696 5972 10830 2711,P 733 6659 9763 1691,P 774 6726 9625 5507,P 812 6665 9664 4641,P 921 5294 11026 2954,P 937 5260 11039 3838,P 983 6719 8512 318,P 1001 7264 8130 3309,P 1018 5279 10729 1875,P 1059 6674 8390 874,P 1086 5182 10729 1986,P 1104 6214 8914 5707,P 1139 6912 8084 2338,P 1150 5937 9003 2535,P 1182 4564 11826 1040,P 1202 5938 8790 1620,P 1218 5008 10328 810,P 1227 5978 8672 5798,P 1246 6974 7732 7168,P 1279 6607 7990 2758,P 1302 6029 8588 3234,P 1314 5066 10074 4134,P 1324 5799 8735 1680,P 1417 7191 7467 5588,P 1443 5866 8381 551,P 1473 5133 9663 3955,P 1488 5908 8297 1779,P 1514 6829 7540 2984,P 1537 6734 7585 1661,P 1547 4998 9710 5133,P 1557 5024 9679 3072,P 1578 6375 7746 4612,P 1599 5700 8390 2513,P 1654 5727 8302 3376,P 1680 4590 10727 1143,P 1689 5799 8203 2256,P 1708 4564 10748 1855,P 1730 5191 9416 2441,P 1742 5702 8274 1373,P 1760 6718 7460 6016]
private def c13_5 : List ZigzagEntry := [P 1780 5776 8177 4362,P 1789 5165 9410 4134,P 1798 5540 8588 3200,P 1803 5775 8171 5199,P 1875 3271 11833 1438,P 1890 3490 11485 5629,P 1941 2661 12078 4556,P 1960 2778 11791 4177,P 2022 2399 12337 10577,P 2044 3779 9749 1089,P 2075 2459 11830 2853,P 2097 2829 10886 4895,P 2117 4181 9410 3034,P 2124 3751 9611 4024,P 2137 3980 9466 1140,P 2146 2837 10801 3414,P 2156 2524 11490 2620,P 2165 3756 9579 2889,P 2179 3177 10228 1024,P 2217 1900 12262 2158,P 2232 2183 11607 6387,P 2238 2274 11491 1526,P 2255 1771 12318 7168,P 2310 1829 11830 1112,P 2465 3213 8914 1461,P 2484 3064 9003 437,P 2498 3960 8015 3091,P 2523 2271 10232 5301,P 2577 3036 8669 4641,P 2799 2869 8390 3781,P 3080 2831 8165 4305,P 3289 4005 6436 2982,P 3333 3766 6466 2590,P 3357 3320 6884 2895,P 3373 3469 6671 4373,P 3386 3181 7050 2803,P 3426 3474 6613 3582,P 3434 3173 6973 1060,P 3456 3322 6711 2130,P 3462 3399 6630 7168,P 3469 3400 6625 5389,P 3500 4294 5778 3369,P 3509 2965 6983 7168,P 3521 3963 5966 4249,P 3738 3038 6346 1965,P 3862 3015 6239 4096,P 4202 4060 5279 4889,P 4222 3947 5287 5453,P 4227 4018 5206 3765,P 4238 2250 6963 1041,P 4289 3856 5137 3573,P 4419 3518 5226 4720,P 4457 2300 6359 3896,P 4576 3237 5303 4027,P 4614 2231 6212 2634,P 4916 2939 5307 2829,P 5069 2024 6024 430,P 5397 3035 4864 3092,P 5410 2995 4846 3758,P 5523 2831 4868 2863,P 5621 2546 5073 2803,P 5936 2027 5467 4406,P 679 6573 9991 2527,P 710 6573 9912 723,P 740 5934 10761 3123,P 766 6765 9598 3031,P 777 5885 10764 2505,P 866 4882 12315 5388,P 964 6907 8374 6372,P 1014 6997 8235 1188,P 1077 5165 10764 412,P 1156 5985 8948 4707,P 1189 6743 7997 11264,P 1200 5963 8766 7168,P 1231 5718 9018 3995,P 1253 5834 8766 1592,P 1274 5943 8636 3731,P 1295 6946 7698 3252,P 1353 7191 7531 7168,P 1389 6330 7997 3312,P 1429 5113 9713 2678,P 1449 6278 7984 5120,P 1484 5904 8303 5825,P 1536 5943 8209 1714,P 1562 5987 8162 7168,P 1587 6794 7496 3522,P 1597 5559 8707 539,P 1635 7049 7422 2503,P 1665 6354 7678 2219,P 1696 5633 8436 5318,P 1720 6273 7719 7168,P 1786 6914 7422 154,P 1991 4311 9559 3948,P 2045 2740 11212 2750,P 2050 2990 10820 4889,P 2092 2832 10887 3626,P 2110 3766 9615 1833,P 2122 2928 10733 7168,P 2138 3718 9630 4664,P 2175 2825 10790 4096,P 2392 3767 8341 2667,P 2610 2148 10040 2207,P 2979 2844 8236 4184,P 3417 3767 6306 4874,P 3518 2960 6977 2873,P 4231 4141 5121 2377,P 5606 2785 4849 3042,Z 312 7999 10838 [(F,7997),(T,8492),(F,8482),(T,8485),(F,8429),(T,10838)] 26624,Z 327 8439 10077 [(F,8436),(T,9723),(F,9713),(T,9769),(F,9765),(T,9766),(F,9746),(T,10077)] 8019,Z 403 7943 10718 [(F,7858),(T,8353),(F,8343),(T,8673),(F,8658),(T,9945),(F,9944),(T,10736),(F,10715),(T,10718)] 7168,Z 340 8684 9808 [(F,8683),(T,9973),(F,9633),(T,9808)] 13552,Z 226 8964 10088 [(F,8949),(T,9131),(F,9130),(T,10424),(F,10088)] 1460,Z 1172 6851 7946 [(F,6486),(T,6496),(F,6494),(T,6495),(F,6000),(T,8002),(F,7946)] 1733,Z 3352 3864 6355 [(F,3683),(T,6686),(F,6354),(T,6355)] 6631,Z 1110 6057 9137 [(F,6037),(T,8039),(F,7978),(T,9013),(F,9011),(T,9137)] 5594,Z 2072 3503 9970 [(F,3362),(T,6365),(F,6362),(T,8364),(F,8362),(T,9649),(F,9643),(T,9973),(F,9970)] 6185,Z 4241 3877 5327 [(F,3876),(T,3884),(F,2344),(T,5347),(F,5327)] 7682,Z 1169 5956 8877 [(F,5955),(T,7957),(F,7956),(T,8451),(F,8448),(T,8539),(F,8537),(T,8557),(F,8550),(T,8880),(F,8877)] 5345,Z 3359 3500 6684 [(F,3444),(T,3447),(F,3362),(T,6365),(F,6354),(T,6684)] 10723,Z 1873 3690 11224 [(F,3689),(T,4039),(F,4037),(T,4163),(F,4140),(T,11224)] 6566,Z 1050 6237 8934 [(F,5742),(T,7744),(F,7743),(T,8358),(F,8348),(T,8678),(F,8642),(T,8936),(F,8934)] 7168,Z 1505 5975 8244 [(T,5977),(F,5921),(T,5936),(F,5852),(T,7864),(F,7863),(T,8358),(F,8238),(T,8244)] 7168,Z 204 8037 11508 [(T,8057),(F,8053),(T,10165),(F,10145),(T,11609),(F,11508)] 16679,Z 1385 6470 7869 [(T,6472),(F,6416),(T,6431),(F,5852),(T,7864),(F,7863),(T,7869)] 1787,Z 1374 6356 8024 [(F,6354),(T,6355),(F,5860),(T,5944),(F,5934),(T,5990),(F,5987),(T,8024)] 1514,Z 1926 4064 10102 [(T,4084),(F,4082),(T,7085),(F,6875),(T,10164),(F,10099),(T,10102)] 5136,Z 1191 6796 7938 [(F,6740),(T,6745),(F,6661),(T,6662),(F,6332),(T,6431),(F,5936),(T,7938)] 5918,Z 3694 3518 6006 [(F,3483),(T,6496),(F,6494),(T,6495),(F,6000),(T,6006)] 2288]
private def c13_6 : List ZigzagEntry := [Z 307 8004 10855 [(F,8003),(T,9791),(F,9733),(T,10855)] 2700,Z 4415 2343 6440 [(F,2342),(T,6060),(F,6034),(T,6036),(F,5945),(T,6440)] 2670,Z 3259 3547 7131 [(F,3542),(T,7085),(F,7020),(T,7146),(F,7131)] 21236,Z 294 8880 9762 [(F,8547),(T,9836),(F,9756),(T,9762)] 7168,Z 4415 3547 5236 [(F,3546),(T,3552),(F,3057),(T,6060),(F,6040),(T,6042),(F,5236)] 1615,Z 3330 3469 6774 [(T,3799),(F,3798),(T,3823),(F,3767),(T,6770),(F,6768),(T,6774)] 3072,Z 112 8556 11924 [(F,8550),(T,9216),(F,9213),(T,10501),(F,10481),(T,11273),(F,11263),(T,11977),(F,11923),(T,11924)] 13312,Z 1529 5945 8224 [(F,5943),(T,7945),(F,7858),(T,7859),(F,7739),(T,8234),(F,8224)] 8983,Z 272 7868 11209 [(F,7859),(T,8354),(F,8344),(T,8674),(F,8673),(T,9960),(F,9945),(T,11031),(F,11027),(T,11209)] 6144,Z 994 6505 8674 [(F,5954),(T,5955),(F,5952),(T,7954),(F,7859),(T,8354),(F,8344),(T,8674)] 11350,Z 271 7954 11083 [(F,7859),(T,8354),(F,8344),(T,8674),(F,8673),(T,9960),(F,9945),(T,11031),(F,11027),(T,11083)] 1644,Z 2350 3691 8550 [(F,3690),(T,3774),(F,3768),(T,3824),(F,3823),(T,4068),(F,4066),(T,4086),(F,3872),(T,8877),(F,8547),(T,8550)] 5987,Z 2322 2294 10845 [(F,2292),(T,6010),(F,6001),(T,8003),(F,8000),(T,8495),(F,8492),(T,10109),(F,10053),(T,10845)] 6784,Z 2193 4180 9035 [(F,4178),(T,4188),(F,4153),(T,9158),(F,9032),(T,9035)] 17391,Z 2258 4130 8550 [(F,4129),(T,4144),(F,4143),(T,7149),(F,7023),(T,9025),(F,8485),(T,8550)] 10518,Z 507 7162 10756 [(F,6770),(T,8772),(F,8770),(T,10849),(F,10755),(T,10756)] 7168,Z 3266 4023 6527 [(F,3813),(T,6816),(F,6486),(T,6531),(F,6529),(T,6549),(F,6546),(T,6547),(F,6527)] 3499,Z 512 7201 10722 [(F,7075),(T,7077),(F,6851),(T,8853),(F,8803),(T,10090),(F,10034),(T,10826),(F,10721),(T,10722)] 7168,Z 3535 3775 6053 [(F,3768),(T,3824),(F,3823),(T,4068),(F,4066),(T,4086),(F,3050),(T,6053)] 9083,Z 3311 3819 6521 [(F,3818),(T,6821),(F,6811),(T,6816),(F,6486),(T,6521)] 5645,Z 1533 6535 7670 [(F,6529),(T,6531),(F,6001),(T,8003),(F,7669),(T,7670)] 3072,Z 523 6802 11042 [(F,6662),(T,9951),(F,9949),(T,10741),(F,10740),(T,10824),(F,10821),(T,11031),(F,11027),(T,11042)] 4492,Z 3274 3977 6517 [(F,3975),(T,4031),(F,3818),(T,6821),(F,6491),(T,6492),(F,6482),(T,6517)] 11264,Z 2185 2358 12047 [(F,2357),(T,5360),(F,5347),(T,6062),(F,6056),(T,6881),(F,6851),(T,11604),(F,11602),(T,11980),(F,11977),(T,12047)] 6591,Z 463 6881 11928 [(T,7091),(F,7061),(T,11604),(F,11602),(T,11980),(F,11927),(T,11928)] 6853]
private def s13 : List ZigzagEntry := ((c13_0 ++ (c13_1 ++ c13_2)) ++ ((c13_3 ++ c13_4) ++ (c13_5 ++ c13_6)))
private def certEntries : List ZigzagEntry := (((s0 ++ (s1 ++ s2)) ++ ((s3 ++ s4) ++ (s5 ++ s6))) ++ ((s7 ++ (s8 ++ s9)) ++ ((s10 ++ s11) ++ (s12 ++ s13))))
private theorem v0 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s0 = true := by decide +kernel
private theorem v1 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s1 = true := by decide +kernel
private theorem v2 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s2 = true := by decide +kernel
private theorem v3 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s3 = true := by decide +kernel
private theorem v4 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s4 = true := by decide +kernel
private theorem v5 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s5 = true := by decide +kernel
private theorem v6 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s6 = true := by decide +kernel
private theorem v7 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s7 = true := by decide +kernel
private theorem v8 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s8 = true := by decide +kernel
private theorem v9 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s9 = true := by decide +kernel
private theorem v10 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s10 = true := by decide +kernel
private theorem v11 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s11 = true := by decide +kernel
private theorem v12 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s12 = true := by decide +kernel
private theorem v13 : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) s13 = true := by decide +kernel
private theorem certFit : (decide ((combos 17 5).length ≤ 2 ^ 13) && decide ((combos 17 6).length ≤ 2 ^ 14) && decide (0 < certD)) = true := by decide +kernel
private theorem certValid : checkZigzagEntriesValid 17 2 (2 ^ 13) (2 ^ 14) (BinTree.ofListTopDown 13 (combos 17 5)) (BinTree.ofListTopDown 14 (combos 17 6)) certEntries = true := (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v0 (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v1 v2)) (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v3 v4) (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v5 v6))) (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v7 (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v8 v9)) (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v10 v11) (checkZigzagEntriesValid_append _ _ _ _ _ _ _ _ v12 v13))))
private theorem certBalL : slackLTree 2 (Int.ofNat certD * Int.ofNat certNum) (BinTree.ofListTopDown 13 (combos 17 5)) (termsLOfZigzagAux certEntries []) ≤ 238 := by decide +kernel
private theorem certBalM : slackMTree (Int.ofNat certD * Int.ofNat certDen) 14 (termsMOfZigzagAux certEntries []) ≤ 392 := by decide +kernel
theorem cert_ok : checkZigzagDualCert 6 2 13 14 certD certNum certDen certEntries = true := checkZigzagDualCert_of_parts (sL := 238) (sM := 392) certFit certValid certBalL certBalM (by decide)
end KS62Zig

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  have hks : KS62Support.KSHyp 6 2 :=
    KS62Zig.ks_of_zigzag_dual_cert (r := 6) (s := 2) (dL := 13) (dM := 14)
      (D := KS62Zig.certD) (num_c := KS62Zig.certNum) (den_c := KS62Zig.certDen)
      (by decide) (by decide) (by decide) (by decide)
      (by unfold KS62Support.starCard KS62Zig.certNum KS62Zig.certDen; decide)
      KS62Zig.certEntries KS62Zig.cert_ok
  intro F hFr hFsh hFM
  have hres := hks (by omega) F hFr hFsh hFM
  simpa [KS62Support.starCard] using hres
