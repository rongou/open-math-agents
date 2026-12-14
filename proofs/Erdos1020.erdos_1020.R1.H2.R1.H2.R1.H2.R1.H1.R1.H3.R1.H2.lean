import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Pure-kernel proof of `(KS_{4, 4})` (`OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2`), closing the `(r = 4, s = 4)`
Kleitman-point inequality at `n = 20` via Track 98's general `(s + 1)`-way Hall dual kernel
(`3,098` rows, `D = 1,009`, zero partition rows).
-/

namespace KS44SupR1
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

end KS44SupR1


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

namespace KS44KerR1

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

end KS44KerR1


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

namespace KS44KerR1

open Finset Nat
open KS44SupR1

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

end KS44KerR1


/-
# Auto-generated Pure-Kernel Dual Certificate Data for `(KS_{4, 4})`
- Rank `r = 4`, matching number `s = 4`, `nB = 19`, `dL = 10`, `dM = 12`
- `num_c = 1365`, `den_c = 514`, `D = 1009` (10 bits)
- Total entries: `3098` (zero partition rows, zero branching)
-/

namespace KS44KerR1

def certR4S4D : Nat := 1009
def certR4S4Num : Nat := 1365
def certR4S4Den : Nat := 514

private def certR4S4Chunk0 : List DualEntry := [
  .shL 1 0 19281990,
  .shL 17 1 2754570,
  .shL 153 17 1377285,
  .shL 2 1 15150135,
  .shL 18 2 6886425,
  .shL 154 18 4131855,
  .shL 33 18 1377285,
  .shL 169 154 1377285,
  .shL 3 2 6886425,
  .shL 19 3 5509140,
  .shL 155 154 1377285,
  .shL 34 19 4131855,
  .shL 290 170 7542070,
  .shL 48 34 2754570,
  .shL 184 170 1377285,
  .shL 304 290 2235944,
  .shL 409 304 858659,
  .shL 20 4 2720264,
  .shL 156 20 1342979,
  .shL 171 170 17368926,
  .shL 291 290 3928841,
  .shL 49 48 1377285,
  .shL 185 171 3434636,
  .shL 305 291 2551556,
  .shL 410 305 1377285,
  .shL 198 185 2057351,
  .shL 318 198 680066,
  .shL 423 318 1377285,
  .shL 5 4 26324094,
  .shL 21 5 16181626,
  .shL 157 21 2754570,
  .shL 36 21 12049771,
  .shL 172 171 12557005,
  .shL 292 172 5670580,
  .shL 50 36 2754570,
  .shL 186 172 5509140,
  .shL 306 292 4293295,
  .shL 411 306 2916010,
  .shL 63 62 7745084,
  .shL 199 186 4131855,
  .shL 424 319 697219,
  .shL 424 411 1538725,
  .shL 515 514 4131855,
  .shL 75 63 1377285,
  .shL 211 199 2754570,
  .shL 331 211 1377285,
  .shL 436 424 1377285,
  .shL 527 515 2754570,
  .shL 605 527 1377285,
  .shL 6 5 8765183,
  .shL 22 6 1377285,
  .shL 158 157 1377285,
  .shL 37 36 7917916,
  .shL 293 173 1377285,
  .shL 51 50 1377285,
  .shL 187 173 5509140,
  .shL 307 187 2754570,
  .shL 412 307 1377285,
  .shL 64 63 4990514,
  .shL 200 187 1377285,
  .shL 425 320 1377285,
  .shL 76 64 1377285,
  .shL 332 212 4990514,
  .shL 437 332 3613229,
  .shL 606 528 5509140,
  .shL 223 212 1377285,
  .shL 448 437 1377285,
  .shL 539 528 1377285,
  .shL 617 606 4131855,
  .shL 683 617 2754570,
  .shL 7 6 6010613,
  .shL 23 7 4633328,
  .shL 159 23 3256043,
  .shL 38 37 7237850,
  .shL 174 173 15507321,
  .shL 294 174 5526293,
  .shL 52 38 1377285,
  .shL 188 174 4990514,
  .shL 308 294 4149008,
  .shL 413 308 1054405,
  .shL 65 64 2754570,
  .shL 201 188 3613229,
  .shL 321 201 858659,
  .shL 517 516 195746,
  .shL 77 65 1377285,
  .shL 213 212 7549338,
  .shL 438 437 858659,
  .shL 607 529 1377285,
  .shL 88 87 2862851,
  .shL 224 213 3417483,
  .shL 684 683 1377285,
  .shL 98 88 1485566,
  .shL 234 224 2040198,
  .shL 354 344 1377285,
  .shL 459 449 858659,
  .shL 628 618 2754570,
  .shL 694 628 1377285,
  .shL 24 8 1377285,
  .shL 160 159 1878758,
  .shL 39 38 4483280,
  .shL 175 174 3613229,
  .shL 295 175 858659,
  .shL 53 39 1377285,
  .shL 189 175 1377285,
  .shL 309 308 1717318,
  .shL 414 309 340033,
  .shL 202 201 1377285,
  .shL 427 322 2042622,
  .shL 78 66 1377285,
  .shL 214 213 2754570,
  .shL 608 530 1377285,
  .shL 225 214 1377285,
  .shL 619 541 5883479,
  .shL 685 619 4506194,
  .shL 99 89 36006,
  .shL 99 98 1341279,
  .shL 235 234 662913,
  .shL 460 450 1717318,
  .shL 629 551 1377285,
  .shL 695 685 3826128,
  .shL 750 695 4116921,
  .shL 244 108 1377285,
  .shL 469 460 858659,
  .shL 638 560 1377285,
  .shL 704 695 1377285,
  .shL 759 750 1362351,
  .shL 804 759 1377285,
  .shL 9 8 5849173
]

private def certR4S4Chunk1 : List DualEntry := [
  .shL 25 9 1377285,
  .shL 161 160 1377285,
  .shL 40 39 3284588,
  .shL 296 176 1377285,
  .shL 54 40 1907303,
  .shL 190 176 2754570,
  .shL 415 310 1377285,
  .shL 67 66 10211080,
  .shL 203 190 1377285,
  .shL 323 322 1717318,
  .shL 428 427 988217,
  .shL 519 518 858659,
  .shL 79 67 5134801,
  .shL 335 215 1377285,
  .shL 609 531 1377285,
  .shL 90 79 2380231,
  .shL 226 215 2573553,
  .shL 346 345 979971,
  .shL 620 542 3918956,
  .shL 686 620 3578923,
  .shL 100 90 1002946,
  .shL 236 226 1196268,
  .shL 356 346 138465,
  .shL 696 630 2057351,
  .shL 751 750 1377285,
  .shL 109 108 2708872,
  .shL 639 630 6886425,
  .shL 705 639 1377285,
  .shL 805 760 4131855,
  .shL 117 109 340033,
  .shL 253 245 1377285,
  .shL 373 365 1717318,
  .shL 478 373 340033,
  .shL 569 561 1377285,
  .shL 647 639 4131855,
  .shL 713 647 2754570,
  .shL 768 713 1377285,
  .shL 813 805 2754570,
  .shL 849 813 1377285,
  .shL 10 9 3094603,
  .shL 26 10 858659,
  .shL 177 176 8493762,
  .shL 55 54 1048644,
  .shL 191 177 5739192,
  .shL 311 297 1717318,
  .shL 416 311 1377285,
  .shL 68 67 3698994,
  .shL 204 191 4361907,
  .shL 324 323 340033,
  .shL 429 428 340033,
  .shL 80 79 1377285,
  .shL 216 215 1555878,
  .shL 336 216 178593,
  .shL 610 532 3128909,
  .shL 452 451 1377285,
  .shL 621 543 178593,
  .shL 621 610 1751624,
  .shL 687 621 552932,
  .shL 687 686 2201638,
  .shL 101 91 2421417,
  .shL 357 347 2754570,
  .shL 553 552 857755,
  .shL 631 553 1377285,
  .shL 697 696 2754570,
  .shL 752 697 1377285,
  .shL 110 109 991554,
  .shL 471 366 2545879,
  .shL 471 462 1585976,
  .shL 640 562 2754570,
  .shL 761 706 2754570,
  .shL 806 761 1377285,
  .shL 374 366 2754570,
  .shL 479 471 2754570,
  .shL 570 562 4833755,
  .shL 648 640 1377285,
  .shL 714 706 11693665,
  .shL 769 714 6886425,
  .shL 814 769 5509140,
  .shL 850 814 4131855,
  .shL 261 125 1377285,
  .shL 381 374 1377285,
  .shL 486 479 1377285,
  .shL 577 570 3456470,
  .shL 655 577 2079185,
  .shL 721 655 701900,
  .shL 721 714 3429955,
  .shL 776 721 2754570,
  .shL 821 776 1377285,
  .shL 857 850 2754570,
  .shL 885 857 1377285,
  .shL 11 10 858659,
  .shL 42 27 1527333,
  .shL 178 177 1377285,
  .shL 298 297 1377285,
  .shL 56 42 668674,
  .shL 56 55 189985,
  .shL 417 312 858659,
  .shL 69 68 4131855,
  .shL 205 204 2984622,
  .shL 325 205 587238,
  .shL 325 312 790047,
  .shL 521 520 3115468,
  .shL 81 69 2754570,
  .shL 217 205 1317063,
  .shL 611 533 1377285,
  .shL 92 81 1377285,
  .shL 228 217 118371,
  .shL 348 337 1377285,
  .shL 544 533 2754570,
  .shL 622 544 1377285,
  .shL 688 687 1377285,
  .shL 102 101 1044132,
  .shL 358 357 1377285,
  .shL 632 554 4131855,
  .shL 698 632 2754570,
  .shL 753 698 1377285,
  .shL 111 110 132895,
  .shL 367 366 5509140,
  .shL 472 463 429415,
  .shL 641 563 6443474,
  .shL 707 641 4131855,
  .shL 762 707 2754570,
  .shL 807 762 1377285,
  .shL 119 118 1377285,
  .shL 375 367 4131855,
  .shL 480 472 4131855,
  .shL 571 563 4131855,
  .shL 649 641 24791130
]

private def certR4S4Chunk2 : List DualEntry := [
  .shL 715 649 5509140,
  .shL 770 715 4131855,
  .shL 815 770 2754570,
  .shL 851 815 1377285,
  .shL 126 125 1377285,
  .shL 382 375 2754570,
  .shL 487 480 2754570,
  .shL 578 571 2754570,
  .shL 656 649 17904705,
  .shL 722 656 6886425,
  .shL 777 722 5509140,
  .shL 822 777 4131855,
  .shL 858 822 2754570,
  .shL 886 858 1377285,
  .shL 268 262 1377285,
  .shL 388 382 1377285,
  .shL 493 487 1377285,
  .shL 584 578 1377285,
  .shL 662 656 9640995,
  .shL 728 662 8263710,
  .shL 783 728 6886425,
  .shL 828 783 5509140,
  .shL 864 828 4131855,
  .shL 892 864 2754570,
  .shL 913 892 1377285,
  .shL 28 12 5739076,
  .shL 164 28 1812570,
  .shL 57 43 858659,
  .shL 193 179 2235944,
  .shL 418 313 340033,
  .shL 431 326 374339,
  .shL 431 430 1002946,
  .shL 522 521 3588517,
  .shL 218 206 322880,
  .shL 338 218 1377285,
  .shL 443 442 2754570,
  .shL 534 533 1683012,
  .shL 612 534 4131855,
  .shL 623 545 4131855,
  .shL 689 623 2754570,
  .shL 103 93 1487471,
  .shL 359 349 2754570,
  .shL 633 555 4131855,
  .shL 699 633 2754570,
  .shL 754 699 1377285,
  .shL 120 112 2218791,
  .shL 256 248 518626,
  .shL 376 256 1377285,
  .shL 488 481 4131855,
  .shL 389 383 2754570,
  .shL 494 488 2754570,
  .shL 274 269 1377285,
  .shL 394 389 1377285,
  .shL 499 494 1377285,
  .shL 13 12 1377285,
  .shL 29 28 2549221,
  .shL 165 164 1198692,
  .shL 44 29 1171936,
  .shL 44 43 205349,
  .shL 180 179 4131855,
  .shL 300 180 1377285,
  .shL 194 193 858659,
  .shL 419 314 340033,
  .shL 207 206 340033,
  .shL 327 326 4131855,
  .shL 432 327 1377285,
  .shL 523 522 4131855,
  .shL 219 218 1317231,
  .shL 339 327 1377285,
  .shL 444 443 1377285,
  .shL 535 534 2754570,
  .shL 613 612 2754570,
  .shL 350 230 357186,
  .shL 350 349 1020099,
  .shL 546 545 2754570,
  .shL 624 546 1377285,
  .shL 690 689 1377285,
  .shL 104 103 110186,
  .shL 360 359 1377285,
  .shL 465 464 1215845,
  .shL 556 555 7320986,
  .shL 634 556 8263710,
  .shL 700 634 6886425,
  .shL 755 700 5509140,
  .shL 113 112 1377285,
  .shL 369 368 1377285,
  .shL 474 473 1821417,
  .shL 121 120 841506,
  .shL 377 257 1377285,
  .shL 128 127 695000,
  .shL 384 383 5509140,
  .shL 489 482 5024820,
  .shL 270 264 8263710,
  .shL 390 384 4131855,
  .shL 495 489 4131855,
  .shL 139 138 906790,
  .shL 275 270 6886425,
  .shL 395 390 2754570,
  .shL 500 495 2754570,
  .shL 279 143 1377285,
  .shL 399 395 1377285,
  .shL 504 500 1377285,
  .shL 30 14 1377285,
  .shL 181 180 1377285,
  .shL 59 45 1215845,
  .shL 59 58 161440,
  .shL 420 315 9496274,
  .shL 433 420 2754570,
  .shL 524 523 2754570,
  .shL 84 72 1377285,
  .shL 220 208 971171,
  .shL 340 220 1377285,
  .shL 445 433 1377285,
  .shL 536 535 1377285,
  .shL 614 613 1377285,
  .shL 456 351 680066,
  .shL 456 455 697219,
  .shL 625 547 4131855,
  .shL 691 625 2754570,
  .shL 105 95 1377285,
  .shL 241 231 178593,
  .shL 361 351 1377285,
  .shL 466 465 4131855,
  .shL 557 556 9089763,
  .shL 635 557 6886425,
  .shL 701 635 2754570,
  .shL 756 755 4131855,
  .shL 475 474 13316954
]

private def certR4S4Chunk3 : List DualEntry := [
  .shL 122 114 1377285,
  .shL 378 370 1377285,
  .shL 483 475 1377285,
  .shL 265 264 3791822,
  .shL 490 489 5220566,
  .shL 135 129 1377285,
  .shL 271 265 1377285,
  .shL 391 385 4131855,
  .shL 496 391 2754570,
  .shL 140 139 1085383,
  .shL 276 275 5509140,
  .shL 501 396 1377285,
  .shL 144 140 2123985,
  .shL 280 276 4131855,
  .shL 400 396 9640995,
  .shL 505 400 2754570,
  .shL 283 280 1377285,
  .shL 403 400 5509140,
  .shL 508 403 1377285,
  .shL 302 182 2754570,
  .shL 196 182 5509140,
  .shL 316 302 1377285,
  .shL 421 420 5364419,
  .shL 209 196 2754570,
  .shL 329 328 6070835,
  .shL 434 329 3316265,
  .shL 525 524 1377285,
  .shL 341 221 1377285,
  .shL 446 434 1377285,
  .shL 615 537 1377285,
  .shL 232 221 3089939,
  .shL 352 232 658201,
  .shL 352 351 3056680,
  .shL 457 352 2337596,
  .shL 548 547 10192227,
  .shL 626 548 1377285,
  .shL 692 691 1377285,
  .shL 106 96 178593,
  .shL 242 106 1700165,
  .shL 242 241 1054405,
  .shL 362 242 1377285,
  .shL 467 466 2754570,
  .shL 558 548 551232,
  .shL 558 557 826053,
  .shL 636 635 2754570,
  .shL 702 701 1377285,
  .shL 757 756 2754570,
  .shL 371 370 5509140,
  .shL 476 475 10562384,
  .shL 259 123 1198692,
  .shL 259 258 178593,
  .shL 379 371 1377285,
  .shL 484 476 7807814,
  .shL 130 123 726390,
  .shL 130 129 650895,
  .shL 266 265 2754570,
  .shL 386 385 7630895,
  .shL 491 386 2121755,
  .shL 491 490 3843281,
  .shL 392 386 1377285,
  .shL 497 496 1377285,
  .shL 277 272 1377285,
  .shL 397 396 8263710,
  .shL 502 397 1377285,
  .shL 145 141 630585,
  .shL 145 144 746700,
  .shL 281 280 1377285,
  .shL 401 397 1377285,
  .shL 506 505 1377285,
  .shL 148 147 186152,
  .shL 404 403 2754570,
  .shL 509 404 1377285,
  .shL 286 284 9640995,
  .shL 406 286 2754570,
  .shL 511 406 1377285,
  .shL 183 47 1089699,
  .shL 183 168 3042156,
  .shL 303 183 2754570,
  .shL 197 196 1377285,
  .shL 317 303 1377285,
  .shL 422 421 3987134,
  .shL 210 209 1377285,
  .shL 330 329 1377285,
  .shL 435 422 2609849,
  .shL 435 434 561695,
  .shL 86 74 1496473,
  .shL 222 86 5509140,
  .shL 342 222 4131855,
  .shL 447 435 1794259,
  .shL 538 537 2754570,
  .shL 616 538 1377285,
  .shL 233 97 1700117,
  .shL 233 232 1054453,
  .shL 353 342 2754570,
  .shL 458 447 416974,
  .shL 458 457 960311,
  .shL 549 548 6886425,
  .shL 627 549 4131855,
  .shL 693 627 2754570,
  .shL 107 97 1037252,
  .shL 243 233 1377285,
  .shL 363 353 1377285,
  .shL 468 467 1377285,
  .shL 559 549 1377285,
  .shL 637 636 1377285,
  .shL 703 693 1377285,
  .shL 758 757 1377285,
  .shL 252 251 1377285,
  .shL 372 371 2754570,
  .shL 477 476 1377285,
  .shL 124 116 2057351,
  .shL 260 124 1377285,
  .shL 380 372 1377285,
  .shL 485 484 6430529,
  .shL 267 266 1377285,
  .shL 387 386 2754570,
  .shL 492 485 5053244,
  .shL 492 491 4587751,
  .shL 273 137 1377285,
  .shL 393 387 1377285,
  .shL 498 492 8263710,
  .shL 278 142 1377285,
  .shL 398 397 4131855,
  .shL 503 498 6886425,
  .shL 282 146 1377285,
  .shL 402 398 2754570,
  .shL 507 503 5509140,
  .shL 285 149 1377285
]

private def certR4S4Chunk4 : List DualEntry := [
  .shL 405 402 1377285,
  .shL 510 507 4131855,
  .shL 287 286 5509140,
  .shL 407 287 1377285,
  .shL 512 510 2754570,
  .shL 152 151 1377285,
  .shL 288 287 2754570,
  .shL 408 288 1377285,
  .shL 513 512 1377285,
  .shM 2511 2512 5186260,
  .shM 2512 2523 4667634,
  .shM 2523 2589 1037252,
  .shM 2589 2875 518626,
  .shM 2523 2524 3111756,
  .shM 2524 2590 1555878,
  .shM 2590 2876 1037252,
  .shM 2534 2600 1037252,
  .shM 2600 2886 518626,
  .shM 2655 2941 518626,
  .shM 2524 2525 1037252,
  .shM 2525 2591 518626,
  .shM 2876 2877 518626,
  .shM 2534 2535 518626,
  .shM 2601 2887 518626,
  .shM 2601 2656 6137747,
  .shM 2656 2942 5619121,
  .shM 2942 3162 518626,
  .shM 2601 2610 7260764,
  .shM 2610 2896 1037252,
  .shM 2610 2665 5704886,
  .shM 2665 2951 1037252,
  .shM 2951 3171 518626,
  .shM 2665 2710 1555878,
  .shM 2710 2996 1037252,
  .shM 2996 3216 518626,
  .shM 2515 2526 1734471,
  .shM 2526 2592 1037252,
  .shM 2592 2878 518626,
  .shM 2526 2536 178593,
  .shM 2601 2602 6223512,
  .shM 2602 2888 1037252,
  .shM 2602 2657 518626,
  .shM 2942 2943 4581869,
  .shM 2943 3163 4063243,
  .shM 2536 2545 518626,
  .shM 2602 2611 518626,
  .shM 2896 2897 518626,
  .shM 2665 2666 2593130,
  .shM 2666 2952 2074504,
  .shM 2952 3172 518626,
  .shM 2711 2997 1717318,
  .shM 2997 3217 1198692,
  .shM 3217 3382 499049,
  .shM 3381 3382 19577,
  .shM 2553 2619 7346529,
  .shM 2619 2905 518626,
  .shM 1855 2310 518626,
  .shM 2619 2674 518626,
  .shM 2952 2960 1037252,
  .shM 1855 1900 518626,
  .shM 2711 2719 518626,
  .shM 2960 3005 518626,
  .shM 3180 3225 856235,
  .shM 3217 3225 181017,
  .shM 3225 3390 518626,
  .shM 696 1376 3630382,
  .shM 1376 1936 3111756,
  .shM 1936 2391 518626,
  .shM 2755 3041 518626,
  .shM 3261 3426 518626,
  .shM 2515 2516 4149008,
  .shM 2516 2527 3111756,
  .shM 2527 2593 2074504,
  .shM 2593 2879 1037252,
  .shM 2536 2537 518626,
  .shM 2602 2603 3630382,
  .shM 2888 2889 518626,
  .shM 2603 2658 1037252,
  .shM 2658 2944 518626,
  .shM 3163 3164 3544617,
  .shM 2603 2612 2074504,
  .shM 2612 2898 518626,
  .shM 2612 2667 1037252,
  .shM 2667 2953 518626,
  .shM 3164 3173 3025991,
  .shM 2712 2998 518626,
  .shM 3173 3218 2507365,
  .shM 3218 3383 518626,
  .shM 2553 2554 5007667,
  .shM 2619 2620 5790651,
  .shM 2620 2906 518626,
  .shM 2620 2675 4753399,
  .shM 2675 2961 518626,
  .shM 3180 3181 518626,
  .shM 2675 2720 2160269,
  .shM 2720 3006 1123017,
  .shM 3006 3226 85765,
  .shM 3218 3226 1470113,
  .shM 3226 3391 518626,
  .shM 696 697 7260764,
  .shM 697 1377 518626,
  .shM 1936 1937 2074504,
  .shM 2755 2756 3256043,
  .shM 2756 3042 1700165,
  .shM 3042 3262 1181539,
  .shM 3262 3427 662913,
  .shM 3546 3547 1555878,
  .shM 2554 2561 1555878,
  .shM 2561 2627 1037252,
  .shM 2627 2913 518626,
  .shM 2675 2682 1555878,
  .shM 2682 2968 1037252,
  .shM 2968 3188 518626,
  .shM 668 1348 499254,
  .shM 2720 2727 518626,
  .shM 3006 3013 518626,
  .shM 3226 3233 518626,
  .shM 697 704 2593130,
  .shM 704 1384 1037252,
  .shM 1384 1944 518626,
  .shM 2756 2763 518626,
  .shM 3049 3269 518626,
  .shM 3427 3434 518626,
  .shM 3547 3554 1037252,
  .shM 704 732 1037252,
  .shM 732 1412 518626,
  .shM 2791 3077 714372,
  .shM 3077 3297 518626
]

private def certR4S4Chunk5 : List DualEntry := [
  .shM 3554 3582 518626,
  .shM 2516 2517 518626,
  .shM 2527 2528 518626,
  .shM 2593 2594 518626,
  .shM 2879 2880 518626,
  .shM 2604 2890 518626,
  .shM 1840 2295 518626,
  .shM 2604 2659 5360645,
  .shM 2659 2945 5182052,
  .shM 2945 3165 3626174,
  .shM 2604 2613 1037252,
  .shM 2613 2899 518626,
  .shM 1840 1849 1037252,
  .shM 1849 2304 518626,
  .shM 2945 2954 1037252,
  .shM 3165 3174 2588922,
  .shM 2954 2999 518626,
  .shM 3174 3219 2070296,
  .shM 2554 2555 2933163,
  .shM 2555 2621 858659,
  .shM 2621 2907 518626,
  .shM 2676 2962 1037252,
  .shM 2962 3182 518626,
  .shM 1902 2357 516926,
  .shM 2676 2721 2074504,
  .shM 2721 3007 1555878,
  .shM 3384 3392 1037252,
  .shM 697 698 3630382,
  .shM 698 1378 1037252,
  .shM 1937 1938 1555878,
  .shM 1938 2393 518626,
  .shM 2756 2757 518626,
  .shM 3007 3043 1037252,
  .shM 3392 3428 518626,
  .shM 2555 2562 1037252,
  .shM 2628 2914 1849841,
  .shM 2676 2683 3456817,
  .shM 2914 2969 1331215,
  .shM 2969 3189 812589,
  .shM 1909 2364 518626,
  .shM 2683 2728 1382313,
  .shM 2728 3014 863687,
  .shM 3014 3234 345061,
  .shM 3189 3234 293963,
  .shM 3234 3399 1215845,
  .shM 698 705 1555878,
  .shM 1385 1945 2074504,
  .shM 1945 2400 1555878,
  .shM 2764 3050 2074504,
  .shM 3050 3270 1555878,
  .shM 3435 3555 518626,
  .shM 705 733 518626,
  .shM 1385 1413 1037252,
  .shM 1413 1973 518626,
  .shM 2400 2428 518626,
  .shM 2764 2792 2074504,
  .shM 2792 3078 1555878,
  .shM 3270 3298 1037252,
  .shM 3435 3463 1555878,
  .shM 3463 3583 1037252,
  .shM 3583 3667 518626,
  .shM 1580 1671 2030772,
  .shM 1671 2126 1512146,
  .shM 1749 2204 1037252,
  .shM 2204 2270 518626,
  .shM 2628 2634 1037252,
  .shM 2634 2920 518626,
  .shM 630 1310 518626,
  .shM 1870 2325 518626,
  .shM 2683 2689 1555878,
  .shM 2689 2975 1037252,
  .shM 630 675 680066,
  .shM 1355 1915 662708,
  .shM 1870 1915 374544,
  .shM 1915 2370 518626,
  .shM 2975 3020 518626,
  .shM 3195 3240 518626,
  .shM 3399 3405 178593,
  .shM 1385 1391 3111756,
  .shM 2400 2406 518626,
  .shM 2770 3056 518626,
  .shM 3435 3441 2261860,
  .shM 3441 3561 1224608,
  .shM 711 739 518626,
  .shM 1391 1419 2593130,
  .shM 1419 1979 2074504,
  .shM 1979 2434 1037252,
  .shM 2770 2798 1037252,
  .shM 3078 3084 1037252,
  .shM 3276 3304 518626,
  .shM 3441 3469 518626,
  .shM 3561 3589 1895911,
  .shM 3589 3673 1037252,
  .shM 1979 2000 518626,
  .shM 2434 2455 518626,
  .shM 2798 2819 518626,
  .shM 3084 3105 518626,
  .shM 3589 3610 340033,
  .shM 3610 3694 518626,
  .shM 2595 2881 381898,
  .shM 2529 2539 858659,
  .shM 2604 2605 5704886,
  .shM 2605 2891 518626,
  .shM 2605 2660 1037252,
  .shM 2660 2946 518626,
  .shM 3165 3166 518626,
  .shM 2539 2548 340033,
  .shM 2605 2614 1037252,
  .shM 2614 2900 518626,
  .shM 2955 3175 1560086,
  .shM 2305 2350 1037252,
  .shM 2669 2714 161440,
  .shM 2955 3000 518626,
  .shM 3175 3220 1041460,
  .shM 3219 3220 1551670,
  .shM 3220 3385 518626,
  .shM 2555 2556 518626,
  .shM 2622 2908 518626,
  .shM 2305 2313 518626,
  .shM 2676 2677 3931081,
  .shM 2677 2963 2893829,
  .shM 2963 3183 2375203,
  .shM 1903 2358 501473,
  .shM 2722 3008 518626,
  .shM 3183 3228 300699,
  .shM 698 699 518626,
  .shM 1378 1379 518626,
  .shM 1938 1939 518626
]

private def certR4S4Chunk6 : List DualEntry := [
  .shM 2722 2758 518626,
  .shM 3043 3044 518626,
  .shM 3228 3264 518626,
  .shM 2562 2563 518626,
  .shM 2628 2629 4857991,
  .shM 2629 2915 1037252,
  .shM 2677 2684 518626,
  .shM 3183 3190 1555878,
  .shM 2722 2729 518626,
  .shM 3399 3400 518626,
  .shM 705 706 518626,
  .shM 1385 1386 8959229,
  .shM 2764 2765 1823682,
  .shM 3235 3271 518626,
  .shM 3435 3436 2593130,
  .shM 3436 3556 1555878,
  .shM 1386 1414 1555878,
  .shM 1414 1974 1037252,
  .shM 1974 2429 518626,
  .shM 2765 2793 1555878,
  .shM 2793 3079 518626,
  .shM 3298 3299 518626,
  .shM 3436 3464 518626,
  .shM 3556 3584 1037252,
  .shM 3584 3668 518626,
  .shM 916 1021 3111756,
  .shM 1021 1581 1037252,
  .shM 1021 1112 1037252,
  .shM 2126 2127 993520,
  .shM 1189 1190 518626,
  .shM 2568 2569 2593130,
  .shM 2629 2635 2074504,
  .shM 2915 2921 518626,
  .shM 630 631 518626,
  .shM 1870 1871 2074504,
  .shM 2635 2690 1555878,
  .shM 3190 3196 1037252,
  .shM 675 676 161440,
  .shM 3015 3021 1191133,
  .shM 3235 3241 2094081,
  .shM 3241 3406 518626,
  .shM 1386 1392 4291595,
  .shM 1952 2407 518626,
  .shM 3051 3057 518626,
  .shM 3442 3562 2074504,
  .shM 1420 1980 161440,
  .shM 1980 2435 112512,
  .shM 3277 3305 1555878,
  .shM 3673 3674 518626,
  .shM 760 761 1555878,
  .shM 1441 2001 1037252,
  .shM 2435 2456 518626,
  .shM 2799 2820 518626,
  .shM 3085 3106 518626,
  .shM 3305 3326 1555878,
  .shM 3470 3491 518626,
  .shM 3590 3611 1555878,
  .shM 3611 3695 1037252,
  .shM 3695 3751 518626,
  .shM 1021 1026 518626,
  .shM 1581 1586 518626,
  .shM 1112 1117 518626,
  .shM 2127 2132 474894,
  .shM 2205 2210 518626,
  .shM 2569 2574 1037252,
  .shM 1195 1261 199192,
  .shM 2271 2276 518626,
  .shM 1871 1876 1555878,
  .shM 1876 2331 1037252,
  .shM 2690 2695 1037252,
  .shM 2695 2981 518626,
  .shM 3196 3201 518626,
  .shM 1361 1921 518626,
  .shM 2331 2376 518626,
  .shM 2735 2740 1037252,
  .shM 3021 3026 672507,
  .shM 3241 3246 1037252,
  .shM 3246 3411 518626,
  .shM 1392 1397 3772969,
  .shM 1397 1957 2217091,
  .shM 1952 1957 376039,
  .shM 1957 2412 2074504,
  .shM 2740 2776 518626,
  .shM 3026 3062 153881,
  .shM 3277 3282 518626,
  .shM 3442 3447 518626,
  .shM 1397 1425 1037252,
  .shM 1425 1985 518626,
  .shM 2412 2440 1555878,
  .shM 2799 2804 1555878,
  .shM 3085 3090 518626,
  .shM 3305 3310 3111756,
  .shM 3310 3475 2593130,
  .shM 3590 3595 1037252,
  .shM 3595 3679 518626,
  .shM 761 766 1037252,
  .shM 2001 2006 518626,
  .shM 2440 2461 1037252,
  .shM 2804 2825 1037252,
  .shM 2825 3111 518626,
  .shM 3326 3331 1037252,
  .shM 3475 3496 2074504,
  .shM 3496 3616 1555878,
  .shM 3616 3700 1037252,
  .shM 3700 3756 518626,
  .shM 1461 2021 518626,
  .shM 2461 2476 518626,
  .shM 3331 3346 518626,
  .shM 3631 3715 518626,
  .shM 2519 2530 2916010,
  .shM 2530 2596 518626,
  .shM 2881 2882 518626,
  .shM 2530 2540 2074504,
  .shM 2605 2606 2593130,
  .shM 2606 2892 518626,
  .shM 1842 2297 357186,
  .shM 2606 2661 1555878,
  .shM 2661 2947 518626,
  .shM 2540 2549 518626,
  .shM 2615 2901 518626,
  .shM 2305 2306 518626,
  .shM 2661 2670 518626,
  .shM 3167 3176 518626,
  .shM 2350 2351 518626,
  .shM 2956 3001 518626,
  .shM 3220 3221 1555878,
  .shM 2557 2623 444132,
  .shM 1859 2314 518626
]

private def certR4S4Chunk7 : List DualEntry := [
  .shM 2678 2964 2074504,
  .shM 2964 3184 518626,
  .shM 1904 2359 1432190,
  .shM 2678 2723 161440,
  .shM 2723 3009 518626,
  .shM 3229 3394 518626,
  .shM 700 1380 2474759,
  .shM 1380 1940 1956133,
  .shM 1940 2395 1258914,
  .shM 2759 3045 518626,
  .shM 3229 3265 518626,
  .shM 2557 2564 518626,
  .shM 2629 2630 1227609,
  .shM 2630 2916 1555878,
  .shM 1859 1866 1037252,
  .shM 2964 2971 1037252,
  .shM 2971 3191 518626,
  .shM 2359 2366 394938,
  .shM 3016 3236 1037252,
  .shM 3236 3401 518626,
  .shM 700 707 5186260,
  .shM 1386 1387 2593130,
  .shM 2366 2402 518626,
  .shM 3016 3052 655957,
  .shM 3437 3557 195746,
  .shM 3550 3557 841506,
  .shM 707 735 2593130,
  .shM 1387 1415 518626,
  .shM 1947 1975 518626,
  .shM 2793 2794 518626,
  .shM 3052 3080 655957,
  .shM 3080 3300 137331,
  .shM 3272 3300 899921,
  .shM 3300 3465 518626,
  .shM 3557 3585 518626,
  .shM 916 917 3757516,
  .shM 917 1022 2201638,
  .shM 1022 1113 518626,
  .shM 1582 1673 858659,
  .shM 1673 2128 1829723,
  .shM 2128 2206 518626,
  .shM 2569 2570 1037252,
  .shM 511 577 1198692,
  .shM 577 1257 680066,
  .shM 1817 2272 421590,
  .shM 2916 2922 1037252,
  .shM 1257 1312 161440,
  .shM 2691 2977 1717318,
  .shM 2977 3197 1198692,
  .shM 3022 3242 824353,
  .shM 3197 3242 193322,
  .shM 3241 3242 19577,
  .shM 3242 3407 518626,
  .shM 707 713 2074504,
  .shM 1387 1393 1555878,
  .shM 3278 3443 518626,
  .shM 3562 3563 1555878,
  .shM 735 741 2074504,
  .shM 1393 1421 1037252,
  .shM 1953 1981 3434636,
  .shM 1981 2436 697219,
  .shM 2772 2800 3324655,
  .shM 3085 3086 518626,
  .shM 3278 3306 8603743,
  .shM 3306 3471 3231765,
  .shM 3471 3591 1675887,
  .shM 3591 3675 1566908,
  .shM 1421 1442 518626,
  .shM 1981 2002 1037252,
  .shM 2002 2457 518626,
  .shM 2800 2821 1555878,
  .shM 2821 3107 1037252,
  .shM 3306 3327 4334726,
  .shM 3327 3492 2074504,
  .shM 3492 3612 1555878,
  .shM 3612 3696 1037252,
  .shM 3696 3752 518626,
  .shM 921 922 858659,
  .shM 922 1027 1198692,
  .shM 1027 1587 680066,
  .shM 2128 2133 518626,
  .shM 2574 2575 518626,
  .shM 1822 2277 526280,
  .shM 2272 2277 421590,
  .shM 2922 2927 518626,
  .shM 1877 2332 428492,
  .shM 2691 2696 518626,
  .shM 3197 3202 1037252,
  .shM 2372 2377 518626,
  .shM 2741 3027 518626,
  .shM 3247 3412 518626,
  .shM 713 718 1555878,
  .shM 1953 1958 1555878,
  .shM 1958 2413 518626,
  .shM 2772 2777 2001228,
  .shM 2777 3063 883371,
  .shM 3448 3568 1544848,
  .shM 741 746 1555878,
  .shM 1398 1426 518626,
  .shM 1981 1986 1181539,
  .shM 1986 2441 1037252,
  .shM 3063 3091 518626,
  .shM 3311 3476 518626,
  .shM 3568 3596 1026222,
  .shM 3596 3680 507596,
  .shM 3675 3680 1048282,
  .shM 766 767 518626,
  .shM 1986 2007 354655,
  .shM 2441 2462 518626,
  .shM 3327 3332 1222970,
  .shM 3332 3497 723135,
  .shM 3701 3757 2074504,
  .shM 2007 2022 1555878,
  .shM 2022 2477 518626,
  .shM 2826 2841 518626,
  .shM 3112 3127 1037252,
  .shM 3127 3347 518626,
  .shM 3497 3512 2074504,
  .shM 3512 3632 518626,
  .shM 3701 3716 518626,
  .shM 3757 3772 1037252,
  .shM 126 246 3111756,
  .shM 246 926 1555878,
  .shM 246 351 1037252,
  .shM 351 1031 518626,
  .shM 442 1122 1037252,
  .shM 1122 1682 518626,
  .shM 520 1200 518626
]

private def certR4S4Chunk8 : List DualEntry := [
  .shM 1760 2215 518626,
  .shM 520 586 3163010,
  .shM 586 1266 518626,
  .shM 1822 1826 518626,
  .shM 2579 2645 2809475,
  .shM 2645 2931 518626,
  .shM 641 1321 518626,
  .shM 2645 2700 1772223,
  .shM 2700 2986 518626,
  .shM 1366 1926 518626,
  .shM 2336 2381 581356,
  .shM 2700 2745 1037252,
  .shM 2745 3031 518626,
  .shM 3247 3251 518626,
  .shM 722 1402 1215845,
  .shM 2381 2417 62730,
  .shM 2777 2781 599231,
  .shM 2781 3067 1368679,
  .shM 722 750 4582612,
  .shM 1402 1430 697219,
  .shM 1962 1990 518626,
  .shM 2417 2445 178593,
  .shM 2781 2809 518626,
  .shM 3067 3095 850053,
  .shM 3095 3315 331427,
  .shM 3311 3315 187199,
  .shM 750 771 518626,
  .shM 1430 1451 178593,
  .shM 2445 2466 518626,
  .shM 2826 2830 357186,
  .shM 2830 3116 518626,
  .shM 3332 3336 1215845,
  .shM 3336 3501 518626,
  .shM 3701 3705 1544794,
  .shM 3336 3351 518626,
  .shM 3636 3720 518626,
  .shM 2855 3141 518626,
  .shM 3516 3526 802394,
  .shM 3646 3730 697219,
  .shM 3786 3821 988217,
  .shM 3821 3841 2610283,
  .shM 2519 2520 2074504,
  .shM 2520 2531 1555878,
  .shM 2531 2597 1037252,
  .shM 2597 2883 518626,
  .shM 2540 2541 1037252,
  .shM 2607 2893 518626,
  .shM 603 1283 484115,
  .shM 1842 1843 518626,
  .shM 2607 2662 4149008,
  .shM 2662 2948 1037252,
  .shM 2948 3168 518626,
  .shM 2541 2550 518626,
  .shM 2607 2616 3578923,
  .shM 2616 2902 1037252,
  .shM 2662 2671 2593130,
  .shM 2671 2957 1037252,
  .shM 2957 3177 518626,
  .shM 2671 2716 1037252,
  .shM 2716 3002 518626,
  .shM 3221 3222 1037252,
  .shM 3222 3387 518626,
  .shM 2557 2558 1717318,
  .shM 2616 2624 1555878,
  .shM 2902 2910 518626,
  .shM 1859 1860 858659,
  .shM 1860 2315 340033,
  .shM 2307 2315 161440,
  .shM 2679 2965 1037252,
  .shM 2965 3185 518626,
  .shM 2359 2360 518626,
  .shM 2679 2724 178593,
  .shM 2724 3010 518626,
  .shM 3230 3395 1555878,
  .shM 700 701 4650481,
  .shM 701 1381 1037252,
  .shM 1940 1941 518626,
  .shM 2395 2396 740288,
  .shM 2759 2760 1555878,
  .shM 2760 3046 1037252,
  .shM 3230 3266 1037252,
  .shM 3266 3431 518626,
  .shM 3550 3551 17153,
  .shM 2558 2565 518626,
  .shM 2631 2917 2057351,
  .shM 1866 1867 518626,
  .shM 2917 2972 1020099,
  .shM 2972 3192 518626,
  .shM 1905 1912 405210,
  .shM 2686 2731 518626,
  .shM 3017 3237 858659,
  .shM 3230 3237 178593,
  .shM 3237 3402 518626,
  .shM 701 708 3094603,
  .shM 1388 1948 484320,
  .shM 1948 2403 20321,
  .shM 2767 3053 3808975,
  .shM 3438 3558 4846227,
  .shM 708 736 518626,
  .shM 1388 1416 3630382,
  .shM 1416 1976 1037252,
  .shM 1976 2431 518626,
  .shM 2767 2795 824353,
  .shM 3053 3081 4149008,
  .shM 3081 3301 518626,
  .shM 3438 3466 518626,
  .shM 3558 3586 4327601,
  .shM 3586 3670 3808975,
  .shM 917 918 1037252,
  .shM 1022 1023 1164386,
  .shM 1023 1114 127134,
  .shM 2128 2129 273845,
  .shM 434 512 1555878,
  .shM 512 1192 1037252,
  .shM 1674 1752 508498,
  .shM 2570 2571 518626,
  .shM 1192 1258 518626,
  .shM 1817 1818 518626,
  .shM 2631 2637 178593,
  .shM 2637 2923 518626,
  .shM 1872 1873 486744,
  .shM 2327 2328 34306,
  .shM 2692 2978 1734471,
  .shM 2978 3198 518626,
  .shM 3023 3243 518626,
  .shM 3243 3408 518626,
  .shM 708 714 1538725,
  .shM 1388 1394 3630382
]

private def certR4S4Chunk9 : List DualEntry := [
  .shM 3563 3564 1037252,
  .shM 714 742 1020099,
  .shM 742 1422 501473,
  .shM 2436 2437 178593,
  .shM 2795 2801 305727,
  .shM 2800 2801 1250151,
  .shM 3306 3307 518626,
  .shM 3471 3472 1037252,
  .shM 3592 3676 340033,
  .shM 3670 3676 3290349,
  .shM 762 763 462361,
  .shM 763 1443 518626,
  .shM 1982 2003 518626,
  .shM 2437 2458 518626,
  .shM 2801 2822 1037252,
  .shM 3107 3108 518626,
  .shM 3327 3328 518626,
  .shM 3472 3493 518626,
  .shM 3592 3613 518626,
  .shM 3676 3697 3111756,
  .shM 3697 3753 1555878,
  .shM 918 923 518626,
  .shM 1023 1028 518626,
  .shM 1587 1588 161440,
  .shM 439 1119 518626,
  .shM 439 517 518626,
  .shM 1756 1757 518626,
  .shM 517 583 340033,
  .shM 2277 2278 429244,
  .shM 2642 2928 518626,
  .shM 1317 1318 377785,
  .shM 2697 2983 518626,
  .shM 3202 3203 518626,
  .shM 1358 1363 340033,
  .shM 1362 1363 178593,
  .shM 2333 2378 501473,
  .shM 3028 3248 2074504,
  .shM 3248 3413 1555878,
  .shM 718 719 1037252,
  .shM 1394 1399 2593130,
  .shM 1958 1959 518626,
  .shM 3279 3284 451002,
  .shM 3284 3449 697219,
  .shM 3449 3569 1555878,
  .shM 746 747 1037252,
  .shM 1399 1427 1555878,
  .shM 1986 1987 518626,
  .shM 2806 3092 1377285,
  .shM 3312 3477 610466,
  .shM 3569 3597 518626,
  .shM 3680 3681 1037252,
  .shM 1427 1448 518626,
  .shM 2442 2463 1700165,
  .shM 2806 2827 1037252,
  .shM 3092 3113 1555878,
  .shM 3757 3758 518626,
  .shM 2022 2023 518626,
  .shM 2827 2842 518626,
  .shM 3113 3128 1037252,
  .shM 3128 3348 518626,
  .shM 3512 3513 1037252,
  .shM 3702 3717 569803,
  .shM 3772 3773 518626,
  .shM 126 127 20226414,
  .shM 127 247 6223512,
  .shM 926 927 1037252,
  .shM 247 352 5186260,
  .shM 1032 1592 518626,
  .shM 352 443 4149008,
  .shM 1032 1123 8024171,
  .shM 1123 1683 2074504,
  .shM 1683 2138 518626,
  .shM 520 521 7752352,
  .shM 1123 1201 1800659,
  .shM 1201 1761 1037252,
  .shM 2579 2580 1751624,
  .shM 586 587 2125758,
  .shM 1267 1827 1207268,
  .shM 2646 2932 2074504,
  .shM 587 642 518626,
  .shM 1827 1882 929889,
  .shM 2646 2701 1814354,
  .shM 2987 3207 518626,
  .shM 1882 1927 518626,
  .shM 2701 2746 1814354,
  .shM 2746 3032 1037252,
  .shM 3413 3417 518626,
  .shM 722 723 747935,
  .shM 3064 3068 2074504,
  .shM 3572 3573 1555878,
  .shM 750 751 3545360,
  .shM 1427 1431 518626,
  .shM 3068 3096 1037252,
  .shM 3477 3481 3486300,
  .shM 3481 3601 893170,
  .shM 3601 3685 374544,
  .shM 3684 3685 662708,
  .shM 751 772 1037252,
  .shM 2463 2467 1181539,
  .shM 3481 3502 1037252,
  .shM 3502 3622 518626,
  .shM 3705 3706 1026168,
  .shM 3761 3762 1037252,
  .shM 2012 2027 2100881,
  .shM 2026 2027 518626,
  .shM 2467 2482 1555878,
  .shM 2831 2846 2185028,
  .shM 3131 3132 1037252,
  .shM 3132 3352 518626,
  .shM 3517 3637 986075,
  .shM 3637 3721 467449,
  .shM 3717 3721 51177,
  .shM 3777 3812 518626,
  .shM 796 797 1378189,
  .shM 1476 1477 518626,
  .shM 2027 2037 2100881,
  .shM 2482 2492 1037252,
  .shM 2846 2856 3260251,
  .shM 2855 2856 2444635,
  .shM 2856 3142 1555878,
  .shM 3142 3362 1037252,
  .shM 3517 3527 178593,
  .shM 3526 3527 858659,
  .shM 3527 3647 518626,
  .shM 3730 3731 518626,
  .shM 3777 3787 680066,
  .shM 3786 3787 357186,
  .shM 3787 3822 518626
]

private def certR4S4Chunk10 : List DualEntry := [
  .shM 3841 3842 3111756,
  .shM 127 130 518626,
  .shM 247 250 518626,
  .shM 927 930 518626,
  .shM 352 355 518626,
  .shM 1032 1035 3613229,
  .shM 1035 1595 518626,
  .shM 443 446 518626,
  .shM 1035 1126 2575977,
  .shM 1683 1686 1037252,
  .shM 1686 2141 518626,
  .shM 521 524 1037252,
  .shM 1126 1204 518626,
  .shM 1761 1764 518626,
  .shM 2216 2219 518626,
  .shM 2580 2583 518626,
  .shM 587 590 1088506,
  .shM 1267 1270 4623841,
  .shM 1827 1830 1037252,
  .shM 1830 2285 518626,
  .shM 2646 2649 7779390,
  .shM 2649 2935 518626,
  .shM 590 645 569880,
  .shM 1270 1325 4105215,
  .shM 1882 1885 518626,
  .shM 2649 2704 6742138,
  .shM 2987 2990 2074504,
  .shM 2990 3210 1555878,
  .shM 645 690 51254,
  .shM 1325 1370 1037252,
  .shM 1370 1930 518626,
  .shM 2382 2385 518626,
  .shM 2746 2749 518626,
  .shM 3032 3035 518626,
  .shM 3252 3255 518626,
  .shM 1403 1406 1037252,
  .shM 1406 1966 518626,
  .shM 2418 2421 518626,
  .shM 2782 2785 3613229,
  .shM 3068 3071 518626,
  .shM 3288 3291 843930,
  .shM 3453 3456 518626,
  .shM 3573 3576 1037252,
  .shM 751 754 2508108,
  .shM 754 1434 518626,
  .shM 1991 1994 1346307,
  .shM 2446 2449 849065,
  .shM 2785 2813 3094603,
  .shM 3096 3099 518626,
  .shM 3291 3319 325304,
  .shM 3316 3319 997918,
  .shM 3481 3484 518626,
  .shM 3576 3604 518626,
  .shM 3685 3688 518626,
  .shM 772 775 518626,
  .shM 1452 1455 518626,
  .shM 1994 2015 827681,
  .shM 2012 2015 397758,
  .shM 2449 2470 330439,
  .shM 2813 2834 2575977,
  .shM 2831 2834 1792343,
  .shM 2834 3120 3849694,
  .shM 3117 3120 2716056,
  .shM 3120 3340 243740,
  .shM 3319 3340 804596,
  .shM 3337 3340 518626,
  .shM 3340 3505 1048336,
  .shM 3505 3625 529710,
  .shM 3625 3709 11084,
  .shM 3706 3709 507542,
  .shM 3762 3765 518626,
  .shM 787 790 178593,
  .shM 1467 1470 6742138,
  .shM 2015 2030 706813,
  .shM 2030 2485 188187,
  .shM 2470 2485 330439,
  .shM 2846 2849 518626,
  .shM 3120 3135 5803384,
  .shM 3135 3355 4766132,
  .shM 3355 3520 4247506,
  .shM 3517 3520 3453931,
  .shM 3520 3640 6145559,
  .shM 3640 3724 5626933,
  .shM 3777 3780 1037252,
  .shM 3780 3815 518626,
  .shM 1470 1480 6223512,
  .shM 1480 2040 1555878,
  .shM 2492 2495 518626,
  .shM 2856 2859 3630382,
  .shM 3135 3145 518626,
  .shM 3362 3365 518626,
  .shM 3520 3530 1037252,
  .shM 3530 3650 518626,
  .shM 3724 3734 5108307,
  .shM 3734 3790 1037252,
  .shM 3790 3825 518626,
  .shM 3842 3845 2593130,
  .shM 1480 1486 518626,
  .shM 2040 2046 1037252,
  .shM 2046 2501 518626,
  .shM 2859 2865 3111756,
  .shM 2865 3151 2593130,
  .shM 3151 3371 1555878,
  .shM 3371 3536 1037252,
  .shM 3536 3656 518626,
  .shM 3734 3740 3552429,
  .shM 3740 3796 3033803,
  .shM 3796 3831 2515177,
  .shM 3845 3851 2074504,
  .shM 3851 3861 1037252,
  .shM 829 843 858659,
  .shM 843 856 340033,
  .shM 462 1142 270433,
  .shM 1702 2157 518626,
  .shM 304 984 1307685,
  .shM 984 1544 270433,
  .shM 1533 1544 1285445,
  .shM 984 1075 518626,
  .shM 1544 1635 1037252,
  .shM 1635 2090 518626,
  .shM 1702 1713 1037252,
  .shM 1713 1779 518626,
  .shM 2168 2234 671303,
  .shM 2532 2598 1037252,
  .shM 2598 2884 518626,
  .shM 1645 2100 518626,
  .shM 2607 2608 875812,
  .shM 2608 2894 518626
]

private def certR4S4Chunk11 : List DualEntry := [
  .shM 2244 2299 518626,
  .shM 2663 2949 746147,
  .shM 898 1003 824353,
  .shM 1554 1563 662913,
  .shM 1003 1094 305727,
  .shM 1563 1654 144287,
  .shM 1645 1654 187199,
  .shM 1654 2109 518626,
  .shM 1172 1238 504983,
  .shM 2187 2253 17153,
  .shM 2616 2617 467167,
  .shM 2617 2903 518626,
  .shM 1798 1853 357186,
  .shM 2949 2958 227521,
  .shM 2958 3178 1037252,
  .shM 1853 1898 1394438,
  .shM 2308 2353 1852842,
  .shM 2672 2717 1037252,
  .shM 2717 3003 518626,
  .shM 3178 3223 518626,
  .shM 906 1011 2031979,
  .shM 1011 1102 1513353,
  .shM 1571 1662 1921670,
  .shM 1662 2117 1555878,
  .shM 1102 1180 994727,
  .shM 2558 2559 680066,
  .shM 1180 1246 476101,
  .shM 2624 2625 1037252,
  .shM 2625 2911 518626,
  .shM 621 1301 697219,
  .shM 1301 1861 178593,
  .shM 2308 2316 518626,
  .shM 2680 2966 1343086,
  .shM 2958 2966 48928,
  .shM 1898 1906 357186,
  .shM 2353 2361 815590,
  .shM 2680 2725 892858,
  .shM 2725 3011 552825,
  .shM 3011 3231 34199,
  .shM 3230 3231 144394,
  .shM 3395 3396 1037252,
  .shM 1381 1382 518626,
  .shM 2361 2397 296964,
  .shM 2396 2397 221662,
  .shM 3046 3047 518626,
  .shM 3396 3432 518626,
  .shM 2117 2124 1037252,
  .shM 1180 1187 518626,
  .shM 1669 1747 365792,
  .shM 2559 2566 518626,
  .shM 2917 2918 518626,
  .shM 1813 1868 364745,
  .shM 2966 2973 873388,
  .shM 2973 3193 518626,
  .shM 1346 1353 518626,
  .shM 3238 3403 518626,
  .shM 708 709 518626,
  .shM 3273 3274 927271,
  .shM 3439 3559 212899,
  .shM 3552 3559 305727,
  .shM 1416 1417 2074504,
  .shM 1949 1977 518626,
  .shM 2404 2432 518626,
  .shM 2768 2796 518626,
  .shM 3081 3082 3111756,
  .shM 3274 3302 1607337,
  .shM 3302 3467 1088711,
  .shM 3439 3467 2023045,
  .shM 3467 3587 2593130,
  .shM 3587 3671 2074504,
  .shM 119 239 2074504,
  .shM 239 919 518626,
  .shM 344 1024 1037252,
  .shM 1024 1115 518626,
  .shM 1675 2130 518626,
  .shM 1675 1753 271421,
  .shM 513 579 2235944,
  .shM 2638 2924 2771723,
  .shM 1819 1874 1555878,
  .shM 2693 2979 1377285,
  .shM 2978 2979 697219,
  .shM 2979 3199 1555878,
  .shM 634 679 2074504,
  .shM 1874 1919 518626,
  .shM 2732 2738 199192,
  .shM 2737 2738 838060,
  .shM 3023 3024 518626,
  .shM 3199 3244 1037252,
  .shM 3244 3409 518626,
  .shM 1394 1395 518626,
  .shM 1955 2410 518626,
  .shM 3059 3060 3630382,
  .shM 3279 3280 2074504,
  .shM 3444 3445 1037252,
  .shM 3564 3565 518626,
  .shM 715 743 518626,
  .shM 1417 1423 1555878,
  .shM 1955 1983 5543446,
  .shM 1983 2438 1037252,
  .shM 2774 2802 518626,
  .shM 3060 3088 2593130,
  .shM 3280 3308 8782336,
  .shM 3308 3473 5670580,
  .shM 3473 3593 5151954,
  .shM 3671 3677 1037252,
  .shM 1423 1444 1037252,
  .shM 1983 2004 518626,
  .shM 2438 2459 518626,
  .shM 2822 2823 518626,
  .shM 3088 3109 1555878,
  .shM 3308 3329 1037252,
  .shM 3329 3494 518626,
  .shM 3593 3614 4633328,
  .shM 3697 3698 1037252,
  .shM 3753 3754 1037252,
  .shM 123 124 518626,
  .shM 239 244 518626,
  .shM 924 1029 518626,
  .shM 1584 1589 518626,
  .shM 439 440 518626,
  .shM 1680 2135 1037252,
  .shM 513 518 518626,
  .shM 1753 1758 432861,
  .shM 2572 2577 518626,
  .shM 579 584 1198692,
  .shM 2924 2929 2253097,
  .shM 584 639 518626,
  .shM 1314 1319 308151
]

private def certR4S4Chunk12 : List DualEntry := [
  .shM 1874 1879 518626,
  .shM 2697 2698 1555878,
  .shM 2698 2984 1037252,
  .shM 2984 3204 518626,
  .shM 679 684 518626,
  .shM 2738 2743 518626,
  .shM 3028 3029 2639286,
  .shM 3029 3249 2120660,
  .shM 3413 3414 518626,
  .shM 719 720 518626,
  .shM 1399 1400 518626,
  .shM 2774 2779 2711669,
  .shM 3064 3065 178593,
  .shM 3065 3285 1037252,
  .shM 3285 3450 518626,
  .shM 3569 3570 518626,
  .shM 747 748 518626,
  .shM 1983 1988 1913064,
  .shM 2415 2443 1037252,
  .shM 2779 2807 5024936,
  .shM 3092 3093 895389,
  .shM 3312 3313 3111756,
  .shM 3477 3478 1555878,
  .shM 3478 3598 518626,
  .shM 3681 3682 518626,
  .shM 768 769 963834,
  .shM 1988 2009 1037252,
  .shM 2807 2828 1555878,
  .shM 3109 3114 518626,
  .shM 3313 3334 2593130,
  .shM 3478 3499 518626,
  .shM 3614 3619 3596076,
  .shM 3702 3703 1555878,
  .shM 3703 3759 1037252,
  .shM 783 784 518626,
  .shM 1449 1464 178593,
  .shM 2009 2024 518626,
  .shM 2464 2479 518626,
  .shM 2828 2843 1037252,
  .shM 2843 3129 518626,
  .shM 3334 3349 518626,
  .shM 3513 3514 518626,
  .shM 3619 3634 3077450,
  .shM 3634 3718 2558824,
  .shM 3759 3774 518626,
  .shM 3808 3809 2494420,
  .shM 127 128 12965650,
  .shM 128 248 4667634,
  .shM 248 928 3111756,
  .shM 1032 1033 3150868,
  .shM 1033 1593 1594990,
  .shM 443 444 3111756,
  .shM 1123 1124 3630382,
  .shM 1593 1684 56265,
  .shM 2135 2139 518626,
  .shM 521 522 6196474,
  .shM 1201 1202 518626,
  .shM 1762 2217 322880,
  .shM 2580 2581 714372,
  .shM 522 588 5677848,
  .shM 1267 1268 2615875,
  .shM 1762 1828 2074504,
  .shM 2932 2933 1555878,
  .shM 588 643 4121970,
  .shM 1268 1323 1037252,
  .shM 2334 2338 357186,
  .shM 2647 2702 340033,
  .shM 2702 2988 1538725,
  .shM 2987 2988 489623,
  .shM 2988 3208 1509722,
  .shM 643 688 1901044,
  .shM 1323 1368 518626,
  .shM 2702 2747 1037252,
  .shM 2747 3033 518626,
  .shM 3208 3253 991096,
  .shM 3249 3253 1602034,
  .shM 3253 3418 1555878,
  .shM 688 724 345166,
  .shM 723 724 229309,
  .shM 2415 2419 518626,
  .shM 2783 3069 518626,
  .shM 3289 3454 5186260,
  .shM 3454 3574 2593130,
  .shM 724 752 518626,
  .shM 1404 1432 1895911,
  .shM 1964 1992 680066,
  .shM 1988 1992 357186,
  .shM 2443 2447 2600689,
  .shM 2446 2447 188187,
  .shM 2783 2811 660489,
  .shM 2811 3097 141863,
  .shM 3093 3097 376763,
  .shM 3289 3317 3630382,
  .shM 3481 3482 518626,
  .shM 3574 3602 2074504,
  .shM 3602 3686 1555878,
  .shM 2013 2468 518626,
  .shM 2832 3118 3884650,
  .shM 3118 3338 3366024,
  .shM 3338 3503 518626,
  .shM 3623 3707 1037252,
  .shM 3707 3763 518626,
  .shM 773 788 518626,
  .shM 1453 1468 518626,
  .shM 2013 2028 1037252,
  .shM 2028 2483 518626,
  .shM 2832 2847 2074504,
  .shM 2847 3133 1037252,
  .shM 3338 3353 2074504,
  .shM 3353 3518 1037252,
  .shM 3623 3638 3210466,
  .shM 3638 3722 1135962,
  .shM 3722 3778 617336,
  .shM 3778 3813 98710,
  .shM 3809 3813 1975794,
  .shM 797 798 859563,
  .shM 798 1478 2566753,
  .shM 2037 2038 1582255,
  .shM 2038 2493 518626,
  .shM 2847 2857 518626,
  .shM 3133 3143 518626,
  .shM 3353 3363 518626,
  .shM 3518 3528 518626,
  .shM 3638 3648 1555878,
  .shM 3648 3732 1037252,
  .shM 3732 3788 518626,
  .shM 3813 3823 1555878,
  .shM 3823 3843 1037252
]

private def certR4S4Chunk13 : List DualEntry := [
  .shM 128 131 2593130,
  .shM 248 251 1037252,
  .shM 928 931 2074504,
  .shM 251 356 518626,
  .shM 1033 1036 518626,
  .shM 1593 1596 518626,
  .shM 444 447 518626,
  .shM 1126 1127 1538725,
  .shM 1687 2142 518626,
  .shM 524 525 518626,
  .shM 1127 1205 501473,
  .shM 1762 1765 1555878,
  .shM 2581 2584 518626,
  .shM 588 591 518626,
  .shM 1268 1271 861083,
  .shM 1828 1831 1037252,
  .shM 2283 2286 106364,
  .shM 2650 2936 518626,
  .shM 643 646 518626,
  .shM 1325 1326 2549337,
  .shM 1883 1886 2235944,
  .shM 1886 2341 72229,
  .shM 2704 2705 6223512,
  .shM 2705 2991 518626,
  .shM 3210 3211 1037252,
  .shM 688 691 1037252,
  .shM 1326 1371 1037252,
  .shM 2383 2386 518626,
  .shM 2705 2750 1555878,
  .shM 2750 3036 1037252,
  .shM 3253 3256 518626,
  .shM 3418 3421 1037252,
  .shM 724 727 518626,
  .shM 1931 1967 518626,
  .shM 2386 2422 518626,
  .shM 2783 2786 5186260,
  .shM 2786 3072 1037252,
  .shM 3289 3292 1555878,
  .shM 3454 3457 2074504,
  .shM 3457 3577 1555878,
  .shM 754 755 1470856,
  .shM 1432 1435 340033,
  .shM 1992 1995 518626,
  .shM 2447 2450 2270250,
  .shM 2786 2814 518626,
  .shM 3072 3100 518626,
  .shM 3317 3320 3111756,
  .shM 3320 3485 2593130,
  .shM 3485 3605 2074504,
  .shM 3605 3689 1037252,
  .shM 773 776 518626,
  .shM 2013 2016 5151954,
  .shM 2450 2471 1751624,
  .shM 2832 2835 8816642,
  .shM 2835 3121 1037252,
  .shM 3338 3341 24025299,
  .shM 3341 3506 518626,
  .shM 3623 3626 12875100,
  .shM 3626 3710 5704886,
  .shM 3710 3766 5186260,
  .shM 790 791 1037252,
  .shM 1456 1471 1037252,
  .shM 2016 2031 3596076,
  .shM 2471 2486 518626,
  .shM 2835 2850 6223512,
  .shM 3121 3136 518626,
  .shM 3341 3356 9503771,
  .shM 3356 3521 518626,
  .shM 3626 3641 3539832,
  .shM 3641 3725 518626,
  .shM 3766 3781 4667634,
  .shM 3781 3816 3630382,
  .shM 800 801 6869272,
  .shM 1480 1481 3630382,
  .shM 1481 2041 2593130,
  .shM 2041 2496 1555878,
  .shM 2850 2860 4667634,
  .shM 2860 3146 1037252,
  .shM 3356 3366 8466519,
  .shM 3366 3531 518626,
  .shM 3641 3651 2502580,
  .shM 3651 3735 518626,
  .shM 3781 3791 518626,
  .shM 3816 3826 2593130,
  .shM 3843 3846 518626,
  .shM 806 807 2593130,
  .shM 807 1487 1037252,
  .shM 1487 2047 518626,
  .shM 2496 2502 518626,
  .shM 2860 2866 518626,
  .shM 3151 3152 518626,
  .shM 3366 3372 7429267,
  .shM 3372 3537 6910641,
  .shM 3537 3657 6392015,
  .shM 3651 3657 1465328,
  .shM 3657 3741 7338717,
  .shM 3741 3797 6820091,
  .shM 3797 3832 6301465,
  .shM 3831 3832 1996551,
  .shM 3851 3852 518626,
  .shM 3861 3862 518626,
  .shM 131 133 2074504,
  .shM 133 253 518626,
  .shM 358 1038 518626,
  .shM 358 449 518626,
  .shM 1127 1129 518626,
  .shM 1598 1689 1037252,
  .shM 1689 2144 518626,
  .shM 2220 2222 1037252,
  .shM 527 593 694795,
  .shM 593 1273 176169,
  .shM 1271 1273 342457,
  .shM 1831 1833 518626,
  .shM 2286 2288 624990,
  .shM 2586 2652 1037252,
  .shM 2652 2938 518626,
  .shM 648 1328 43793,
  .shM 1326 1328 993459,
  .shM 1886 1888 1645089,
  .shM 2288 2343 106364,
  .shM 2341 2343 930888,
  .shM 2705 2707 2593130,
  .shM 2707 2993 1555878,
  .shM 2993 3213 1037252,
  .shM 648 693 518626,
  .shM 1328 1373 518626,
  .shM 1888 1933 1037252,
  .shM 1931 1933 518626
]

private def certR4S4Chunk14 : List DualEntry := [
  .shM 2343 2388 518626,
  .shM 2707 2752 518626,
  .shM 3036 3038 518626,
  .shM 3213 3258 518626,
  .shM 3421 3423 518626,
  .shM 1407 1409 2593130,
  .shM 1933 1969 1037252,
  .shM 1969 2424 518626,
  .shM 2786 2788 3111756,
  .shM 2788 3074 2074504,
  .shM 3292 3294 1037252,
  .shM 3294 3459 518626,
  .shM 3577 3579 1037252,
  .shM 755 757 952230,
  .shM 1409 1437 2074504,
  .shM 1437 1997 1037252,
  .shM 1997 2452 518626,
  .shM 2788 2816 518626,
  .shM 3074 3102 1555878,
  .shM 3102 3322 1037252,
  .shM 3322 3487 518626,
  .shM 3605 3607 518626,
  .shM 3689 3691 518626,
  .shM 1437 1458 518626,
  .shM 2016 2018 1037252,
  .shM 2471 2473 714372,
  .shM 2835 2837 1037252,
  .shM 2837 3123 518626,
  .shM 3341 3343 13484276,
  .shM 3343 3508 518626,
  .shM 3626 3628 3111756,
  .shM 3628 3712 1037252,
  .shM 3712 3768 518626,
  .shM 778 793 518626,
  .shM 1471 1473 518626,
  .shM 2031 2033 2558824,
  .shM 2033 2488 518626,
  .shM 2850 2852 1037252,
  .shM 2852 3138 518626,
  .shM 3343 3358 12447024,
  .shM 3358 3523 518626,
  .shM 3628 3643 1555878,
  .shM 3643 3727 1037252,
  .shM 3727 3783 518626,
  .shM 3816 3818 518626,
  .shM 801 803 5832020,
  .shM 1481 1483 518626,
  .shM 2041 2043 518626,
  .shM 2496 2498 518626,
  .shM 2860 2862 2593130,
  .shM 3146 3148 518626,
  .shM 3358 3368 11409772,
  .shM 3368 3533 2074504,
  .shM 3533 3653 1555878,
  .shM 3653 3737 1037252,
  .shM 3737 3793 518626,
  .shM 3826 3828 2074504,
  .shM 3828 3848 1555878,
  .shM 803 809 3630382,
  .shM 809 1489 3111756,
  .shM 1489 2049 2074504,
  .shM 2049 2504 1037252,
  .shM 2862 2868 2074504,
  .shM 2868 3154 1037252,
  .shM 3368 3374 8816642,
  .shM 3374 3539 6223512,
  .shM 3539 3659 5704886,
  .shM 3659 3743 4667634,
  .shM 3743 3799 3630382,
  .shM 3799 3834 518626,
  .shM 3848 3854 1037252,
  .shM 3854 3864 518626,
  .shM 1489 1492 518626,
  .shM 2049 2052 518626,
  .shM 2504 2507 518626,
  .shM 2868 2871 518626,
  .shM 3154 3157 518626,
  .shM 3374 3377 1037252,
  .shM 3377 3542 518626,
  .shM 3659 3662 518626,
  .shM 3743 3746 518626,
  .shM 3799 3802 2593130,
  .shM 3802 3837 2074504,
  .shM 3837 3857 1555878,
  .shM 3857 3867 1037252,
  .shM 3867 3871 518626,
  .shM 949 1509 461297,
  .shM 869 974 518626,
  .shM 1625 2080 1037252,
  .shM 1143 1703 518626,
  .shM 2080 2158 518626,
  .shM 2521 2522 518626,
  .shM 304 305 1555878,
  .shM 880 985 518626,
  .shM 305 396 1037252,
  .shM 396 1076 518626,
  .shM 1636 2091 518626,
  .shM 1143 1154 1037252,
  .shM 1636 1714 151837,
  .shM 1714 1780 518626,
  .shM 2169 2235 365949,
  .shM 2234 2235 152677,
  .shM 2599 2885 340033,
  .shM 880 890 861083,
  .shM 890 995 342457,
  .shM 1636 1646 508382,
  .shM 1646 2101 518626,
  .shM 1154 1164 518626,
  .shM 1714 1724 1037252,
  .shM 1724 2179 518626,
  .shM 2533 2543 662913,
  .shM 1220 1230 858659,
  .shM 2244 2245 1037252,
  .shM 2609 2895 1555878,
  .shM 604 605 2074504,
  .shM 605 1285 518626,
  .shM 1844 1845 518626,
  .shM 2245 2300 518626,
  .shM 2663 2664 518626,
  .shM 2895 2950 1037252,
  .shM 2950 3170 518626,
  .shM 899 1004 2349724,
  .shM 1004 1564 518626,
  .shM 1004 1095 793846,
  .shM 1655 2110 1037252,
  .shM 2187 2188 204509,
  .shM 2543 2552 144287,
  .shM 2551 2552 374339
]

private def certR4S4Chunk15 : List DualEntry := [
  .shM 1230 1239 340033,
  .shM 2617 2618 2337535,
  .shM 2618 2904 2431690,
  .shM 605 614 1037252,
  .shM 2308 2309 518626,
  .shM 2618 2673 248409,
  .shM 2904 2959 1555878,
  .shM 2959 3179 518626,
  .shM 614 659 518626,
  .shM 1338 1339 12641,
  .shM 1898 1899 518626,
  .shM 2353 2354 518626,
  .shM 2673 2718 518626,
  .shM 2959 3004 1555878,
  .shM 3004 3224 1037252,
  .shM 3224 3389 518626,
  .shM 1004 1012 518626,
  .shM 1571 1572 1037252,
  .shM 1095 1103 275220,
  .shM 2110 2118 518626,
  .shM 1173 1181 518626,
  .shM 1733 1741 518626,
  .shM 2195 2196 518626,
  .shM 2559 2560 1037252,
  .shM 1799 1807 1222801,
  .shM 2626 2912 518626,
  .shM 2904 2912 357186,
  .shM 621 622 1037252,
  .shM 622 1302 518626,
  .shM 1854 1862 518626,
  .shM 2673 2681 144492,
  .shM 2681 2967 2559029,
  .shM 2967 3187 1037252,
  .shM 1347 1907 519,
  .shM 2317 2362 1037252,
  .shM 2967 3012 518626,
  .shM 3232 3397 518626,
  .shM 702 703 1037252,
  .shM 2362 2398 518626,
  .shM 2761 2762 518626,
  .shM 3232 3268 1037252,
  .shM 3268 3433 518626,
  .shM 1572 1579 518626,
  .shM 2124 2125 518626,
  .shM 1670 1748 518626,
  .shM 2560 2567 518626,
  .shM 508 574 518626,
  .shM 1188 1254 518626,
  .shM 1807 1814 1037252,
  .shM 2912 2919 518626,
  .shM 1814 1869 518626,
  .shM 2688 2974 1071353,
  .shM 2967 2974 484525,
  .shM 3187 3194 518626,
  .shM 1347 1354 339514,
  .shM 2733 3019 1037252,
  .shM 3019 3239 1800659,
  .shM 3239 3404 518626,
  .shM 703 710 518626,
  .shM 1383 1390 1002946,
  .shM 1943 1950 697219,
  .shM 3055 3275 340033,
  .shM 3440 3560 1555878,
  .shM 1390 1418 484320,
  .shM 1950 1978 518626,
  .shM 2405 2433 518626,
  .shM 2769 2797 1555878,
  .shM 3082 3083 2593130,
  .shM 3083 3303 2074504,
  .shM 3303 3468 1555878,
  .shM 3560 3588 518626,
  .shM 3671 3672 518626,
  .shM 239 240 518626,
  .shM 1584 1585 1037252,
  .shM 1676 2131 518626,
  .shM 1116 1194 178593,
  .shM 1188 1194 340033,
  .shM 1676 1754 518626,
  .shM 2208 2209 1037252,
  .shM 579 580 518626,
  .shM 2639 2925 518626,
  .shM 634 635 518626,
  .shM 2639 2694 1037252,
  .shM 2974 2980 1037252,
  .shM 2980 3200 518626,
  .shM 679 680 1037252,
  .shM 2330 2375 153881,
  .shM 3019 3025 518626,
  .shM 3239 3245 1037252,
  .shM 3245 3410 518626,
  .shM 715 716 2094081,
  .shM 2739 2775 518626,
  .shM 3060 3061 518626,
  .shM 3280 3281 518626,
  .shM 3445 3446 518626,
  .shM 3560 3566 518626,
  .shM 716 744 1575455,
  .shM 1983 1984 1555878,
  .shM 2411 2439 518626,
  .shM 2797 2803 1037252,
  .shM 3088 3089 518626,
  .shM 3308 3309 1555878,
  .shM 3468 3474 1037252,
  .shM 3474 3594 518626,
  .shM 3677 3678 518626,
  .shM 764 765 518626,
  .shM 1444 1445 518626,
  .shM 1984 2005 1037252,
  .shM 2005 2460 518626,
  .shM 2803 2824 518626,
  .shM 3109 3110 518626,
  .shM 3309 3330 1037252,
  .shM 3330 3495 518626,
  .shM 3614 3615 518626,
  .shM 3698 3699 518626,
  .shM 3754 3755 518626,
  .shM 1585 1590 518626,
  .shM 1681 2136 518626,
  .shM 1681 1759 518626,
  .shM 2209 2214 518626,
  .shM 584 585 161440,
  .shM 1264 1265 121264,
  .shM 2929 2930 1734471,
  .shM 585 640 501473,
  .shM 1315 1320 518626,
  .shM 2334 2335 161440,
  .shM 2694 2699 518626,
  .shM 2930 2985 1215845
]

private def certR4S4Chunk16 : List DualEntry := [
  .shM 2985 3205 697219,
  .shM 680 685 518626,
  .shM 1920 1925 190357,
  .shM 2744 3030 2074504,
  .shM 3030 3250 1555878,
  .shM 3250 3415 1037252,
  .shM 1396 1401 178593,
  .shM 3066 3286 1555878,
  .shM 3286 3451 1037252,
  .shM 3451 3571 518626,
  .shM 744 749 1056829,
  .shM 1401 1429 518626,
  .shM 2416 2444 1401997,
  .shM 2807 2808 2950432,
  .shM 3066 3094 5900516,
  .shM 3094 3314 4183314,
  .shM 3314 3479 3664688,
  .shM 3479 3599 3146062,
  .shM 3599 3683 2627436,
  .shM 749 770 73418,
  .shM 769 770 445208,
  .shM 2444 2465 1037252,
  .shM 2808 2829 2431806,
  .shM 3094 3115 1198576,
  .shM 3334 3335 1555878,
  .shM 3335 3500 1037252,
  .shM 3500 3620 518626,
  .shM 3683 3704 2108810,
  .shM 3704 3760 518626,
  .shM 2010 2025 518626,
  .shM 2465 2480 518626,
  .shM 2829 2844 1913180,
  .shM 2844 3130 1394554,
  .shM 3115 3130 679950,
  .shM 3130 3350 1555878,
  .shM 3350 3515 1037252,
  .shM 3515 3635 518626,
  .shM 3704 3719 1071558,
  .shM 3718 3719 2040198,
  .shM 3719 3775 2593130,
  .shM 3775 3810 2074504,
  .shM 128 129 5186260,
  .shM 129 249 1037252,
  .shM 928 929 518626,
  .shM 249 354 518626,
  .shM 1033 1034 518626,
  .shM 1593 1594 518626,
  .shM 444 445 2074504,
  .shM 1124 1125 3111756,
  .shM 1685 2140 1555878,
  .shM 445 523 1555878,
  .shM 1125 1203 518626,
  .shM 1762 1763 1037252,
  .shM 1763 2218 518626,
  .shM 2581 2582 1037252,
  .shM 588 589 518626,
  .shM 1268 1269 198914,
  .shM 1828 1829 518626,
  .shM 2933 2934 1037252,
  .shM 643 644 1555878,
  .shM 1269 1324 20321,
  .shM 2338 2339 501473,
  .shM 2648 2703 1377285,
  .shM 2703 2989 858659,
  .shM 2989 3209 340033,
  .shM 3205 3209 178593,
  .shM 644 689 518626,
  .shM 2380 2384 178593,
  .shM 2744 2748 241444,
  .shM 2748 3034 4149008,
  .shM 3034 3254 1555878,
  .shM 3415 3419 518626,
  .shM 724 725 1037252,
  .shM 1404 1405 518626,
  .shM 1964 1965 1037252,
  .shM 3289 3290 3111756,
  .shM 3290 3455 1555878,
  .shM 3455 3575 1037252,
  .shM 749 753 464785,
  .shM 1432 1433 1037252,
  .shM 1965 1993 518626,
  .shM 2444 2448 2754570,
  .shM 2812 3098 4454735,
  .shM 3098 3318 15687216,
  .shM 3318 3483 10720918,
  .shM 3483 3603 10202292,
  .shM 3686 3687 1037252,
  .shM 773 774 518626,
  .shM 1453 1454 1037252,
  .shM 2013 2014 1037252,
  .shM 2448 2469 7260764,
  .shM 2812 2833 4149008,
  .shM 3098 3119 5186260,
  .shM 3318 3339 2074504,
  .shM 3339 3504 518626,
  .shM 3603 3624 9683666,
  .shM 3623 3624 10024122,
  .shM 3624 3708 2593130,
  .shM 3708 3764 2074504,
  .shM 1454 1469 518626,
  .shM 2014 2029 518626,
  .shM 2469 2484 6742138,
  .shM 2833 2848 3630382,
  .shM 3119 3134 4667634,
  .shM 3339 3354 1037252,
  .shM 3354 3519 518626,
  .shM 3624 3639 2074504,
  .shM 3639 3723 518626,
  .shM 3764 3779 1555878,
  .shM 3810 3814 1555878,
  .shM 798 799 518626,
  .shM 1478 1479 2048127,
  .shM 2038 2039 545003,
  .shM 2484 2494 4667634,
  .shM 2848 2858 3111756,
  .shM 2858 3144 1555878,
  .shM 3144 3364 1037252,
  .shM 3364 3529 518626,
  .shM 3639 3649 1037252,
  .shM 3649 3733 518626,
  .shM 3779 3789 1037252,
  .shM 3814 3824 1037252,
  .shM 3824 3844 518626,
  .shM 129 132 3630382,
  .shM 132 252 3111756,
  .shM 931 932 1555878,
  .shM 252 357 1555878,
  .shM 932 1037 1037252
]

private def certR4S4Chunk17 : List DualEntry := [
  .shM 1037 1597 518626,
  .shM 357 448 1037252,
  .shM 1125 1128 2074504,
  .shM 2140 2143 1037252,
  .shM 523 526 1037252,
  .shM 1128 1206 1037252,
  .shM 1765 1766 1037252,
  .shM 1766 2221 518626,
  .shM 2582 2585 518626,
  .shM 526 592 518626,
  .shM 1269 1272 1037252,
  .shM 2284 2287 163659,
  .shM 2934 2937 518626,
  .shM 644 647 518626,
  .shM 1326 1327 518626,
  .shM 2705 2706 1037252,
  .shM 2706 2992 518626,
  .shM 3211 3212 518626,
  .shM 691 692 518626,
  .shM 1371 1372 518626,
  .shM 2342 2387 518626,
  .shM 2748 2751 1037252,
  .shM 3034 3037 2074504,
  .shM 3254 3257 1037252,
  .shM 3257 3422 518626,
  .shM 725 728 518626,
  .shM 1407 1408 518626,
  .shM 1932 1968 2397384,
  .shM 2420 2423 1717318,
  .shM 2784 2787 11928398,
  .shM 3070 3073 8085117,
  .shM 3290 3293 1037252,
  .shM 3293 3458 518626,
  .shM 3575 3578 518626,
  .shM 753 756 983411,
  .shM 1433 1436 518626,
  .shM 1968 1996 1878758,
  .shM 2423 2451 518626,
  .shM 2787 2815 1555878,
  .shM 3098 3101 13484276,
  .shM 3318 3321 22513817,
  .shM 3321 3486 3843281,
  .shM 3486 3606 518626,
  .shM 3687 3690 518626,
  .shM 756 777 464785,
  .shM 1456 1457 1037252,
  .shM 1996 2017 1360132,
  .shM 2017 2472 841506,
  .shM 2815 2836 1037252,
  .shM 3101 3122 518626,
  .shM 3321 3342 18151910,
  .shM 3342 3507 518626,
  .shM 3624 3627 14521528,
  .shM 3627 3711 1037252,
  .shM 3711 3767 518626,
  .shM 791 792 518626,
  .shM 1457 1472 518626,
  .shM 2031 2032 518626,
  .shM 2484 2487 1555878,
  .shM 2836 2851 518626,
  .shM 3134 3137 4149008,
  .shM 3342 3357 16077406,
  .shM 3357 3522 518626,
  .shM 3627 3642 3630382,
  .shM 3642 3726 3111756,
  .shM 3726 3782 2593130,
  .shM 3782 3817 2074504,
  .shM 801 802 518626,
  .shM 1479 1482 1529501,
  .shM 1482 2042 1010875,
  .shM 2039 2042 26377,
  .shM 2494 2497 4149008,
  .shM 2858 2861 1037252,
  .shM 3137 3147 3630382,
  .shM 3357 3367 15040154,
  .shM 3367 3532 14521528,
  .shM 3532 3652 1037252,
  .shM 3652 3736 518626,
  .shM 3789 3792 518626,
  .shM 3817 3827 1555878,
  .shM 3827 3847 1037252,
  .shM 807 808 1037252,
  .shM 808 1488 518626,
  .shM 2042 2048 518626,
  .shM 2497 2503 518626,
  .shM 2861 2867 518626,
  .shM 3147 3153 1037252,
  .shM 3153 3373 518626,
  .shM 3532 3538 2074504,
  .shM 3538 3658 1555878,
  .shM 3658 3742 1037252,
  .shM 3742 3798 518626,
  .shM 3832 3833 7779390,
  .shM 3833 3853 7260764,
  .shM 3853 3863 5186260,
  .shM 133 134 1037252,
  .shM 252 254 1037252,
  .shM 358 359 518626,
  .shM 934 1039 493914,
  .shM 1598 1599 518626,
  .shM 448 450 518626,
  .shM 1128 1130 518626,
  .shM 2143 2145 518626,
  .shM 527 528 1037252,
  .shM 1206 1208 518626,
  .shM 2222 2223 518626,
  .shM 528 594 518626,
  .shM 1272 1274 518626,
  .shM 1832 1834 1037252,
  .shM 2287 2289 1037252,
  .shM 648 649 1037252,
  .shM 1888 1889 89211,
  .shM 2342 2344 3987568,
  .shM 2653 2708 1555878,
  .shM 2708 2994 1037252,
  .shM 2994 3214 518626,
  .shM 649 694 518626,
  .shM 2344 2389 875812,
  .shM 2751 2753 518626,
  .shM 3037 3039 1555878,
  .shM 3039 3259 1037252,
  .shM 3259 3424 518626,
  .shM 729 730 518626,
  .shM 1934 1970 1555878,
  .shM 2389 2425 357186,
  .shM 2423 2425 680066,
  .shM 2787 2789 9853894,
  .shM 3073 3075 7566491
]

private def certR4S4Chunk18 : List DualEntry := [
  .shM 3075 3295 1555878,
  .shM 3295 3460 518626,
  .shM 3579 3580 518626,
  .shM 757 758 433604,
  .shM 1970 1998 1037252,
  .shM 2425 2453 518626,
  .shM 2789 2817 8816642,
  .shM 3101 3103 12447024,
  .shM 3295 3323 518626,
  .shM 3486 3488 2806029,
  .shM 3488 3608 2287403,
  .shM 3608 3692 518626,
  .shM 778 779 1160769,
  .shM 2018 2019 518626,
  .shM 2472 2474 322880,
  .shM 2473 2474 195746,
  .shM 2817 2838 7779390,
  .shM 3103 3124 9853894,
  .shM 3342 3344 1037252,
  .shM 3344 3509 518626,
  .shM 3627 3629 9335268,
  .shM 3629 3713 6742138,
  .shM 3713 3769 6223512,
  .shM 779 794 518626,
  .shM 1459 1474 3634590,
  .shM 2033 2034 1521572,
  .shM 2487 2489 1037252,
  .shM 2838 2853 2074504,
  .shM 3124 3139 2593130,
  .shM 3139 3359 2074504,
  .shM 3359 3524 1555878,
  .shM 3524 3644 1037252,
  .shM 3644 3728 518626,
  .shM 3769 3784 5704886,
  .shM 3784 3819 4149008,
  .shM 803 804 4179106,
  .shM 1474 1484 2078712,
  .shM 1484 2044 522834,
  .shM 2034 2044 1002946,
  .shM 2497 2499 3111756,
  .shM 2853 2863 1555878,
  .shM 3147 3149 2074504,
  .shM 3149 3369 518626,
  .shM 3532 3534 10891146,
  .shM 3534 3654 1037252,
  .shM 3654 3738 518626,
  .shM 3784 3794 1037252,
  .shM 3819 3829 3630382,
  .shM 3847 3849 518626,
  .shM 804 810 3660480,
  .shM 810 1490 2623228,
  .shM 1490 2050 1585976,
  .shM 2044 2050 488528,
  .shM 2499 2505 1037252,
  .shM 2863 2869 1037252,
  .shM 3149 3155 1037252,
  .shM 3374 3375 1037252,
  .shM 3534 3540 9335268,
  .shM 3540 3660 2593130,
  .shM 3660 3744 2074504,
  .shM 3744 3800 518626,
  .shM 3829 3835 3111756,
  .shM 3853 3855 1555878,
  .shM 3863 3865 4667634,
  .shM 812 813 518626,
  .shM 1490 1493 518626,
  .shM 2050 2053 518626,
  .shM 2505 2508 518626,
  .shM 2869 2872 518626,
  .shM 3155 3158 518626,
  .shM 3375 3378 518626,
  .shM 3540 3543 6223512,
  .shM 3543 3663 2074504,
  .shM 3663 3747 1555878,
  .shM 3747 3803 1037252,
  .shM 3835 3838 2074504,
  .shM 3855 3858 1037252,
  .shM 3865 3868 3630382,
  .shM 3868 3872 2074504,
  .shM 134 135 518626,
  .shM 254 255 518626,
  .shM 360 451 697219,
  .shM 1040 1131 1037252,
  .shM 1690 1691 518626,
  .shM 451 529 178593,
  .shM 1131 1209 518626,
  .shM 1768 1769 1037252,
  .shM 1769 2224 518626,
  .shM 1834 1835 518626,
  .shM 2289 2290 518626,
  .shM 2653 2654 4149008,
  .shM 1275 1330 830114,
  .shM 1889 1890 518626,
  .shM 2344 2345 2593130,
  .shM 2654 2709 3630382,
  .shM 2709 2995 2074504,
  .shM 2995 3215 1555878,
  .shM 1330 1375 311488,
  .shM 1934 1935 518626,
  .shM 2345 2390 2074504,
  .shM 2709 2754 1037252,
  .shM 2754 3040 518626,
  .shM 3215 3260 1037252,
  .shM 3260 3425 518626,
  .shM 1410 1411 704099,
  .shM 1411 1971 518626,
  .shM 2390 2426 1555878,
  .shM 2789 2790 518626,
  .shM 3075 3076 5491987,
  .shM 3076 3296 4973361,
  .shM 3296 3461 4454735,
  .shM 3461 3581 3936109,
  .shM 1438 1439 518626,
  .shM 1998 1999 518626,
  .shM 2426 2454 1037252,
  .shM 2817 2818 518626,
  .shM 3103 3104 2074504,
  .shM 3104 3324 1555878,
  .shM 3324 3489 1037252,
  .shM 3581 3609 3417483,
  .shM 3608 3609 1250151,
  .shM 3609 3693 4149008,
  .shM 759 780 395109,
  .shM 779 780 123517,
  .shM 1460 2020 518626,
  .shM 2454 2475 518626,
  .shM 2838 2839 5186260,
  .shM 3124 3125 6742138
]

private def certR4S4Chunk19 : List DualEntry := [
  .shM 3125 3345 518626,
  .shM 3489 3510 518626,
  .shM 3629 3630 2074504,
  .shM 3693 3714 3630382,
  .shM 3714 3770 3111756,
  .shM 1474 1475 1037252,
  .shM 1475 2035 518626,
  .shM 2489 2490 518626,
  .shM 2839 2854 4667634,
  .shM 3125 3140 5704886,
  .shM 3140 3360 1037252,
  .shM 3360 3525 518626,
  .shM 3630 3645 1555878,
  .shM 3645 3729 1037252,
  .shM 3770 3785 2593130,
  .shM 3785 3820 2074504,
  .shM 1484 1485 1037252,
  .shM 2044 2045 518626,
  .shM 2499 2500 1555878,
  .shM 2854 2864 4149008,
  .shM 3140 3150 4149008,
  .shM 3150 3370 1555878,
  .shM 3370 3535 1037252,
  .shM 3535 3655 518626,
  .shM 3729 3739 518626,
  .shM 3794 3795 518626,
  .shM 3820 3830 1555878,
  .shM 3830 3850 1037252,
  .shM 810 811 518626,
  .shM 1485 1491 518626,
  .shM 2050 2051 1037252,
  .shM 2500 2506 1037252,
  .shM 2864 2870 3630382,
  .shM 3150 3156 2074504,
  .shM 3156 3376 1555878,
  .shM 3376 3541 1037252,
  .shM 3541 3661 518626,
  .shM 3744 3745 1037252,
  .shM 3745 3801 518626,
  .shM 3835 3836 518626,
  .shM 3850 3856 518626,
  .shM 3865 3866 518626,
  .shM 814 1494 518626,
  .shM 2051 2054 518626,
  .shM 2506 2509 518626,
  .shM 2870 2873 3111756,
  .shM 2873 3159 2074504,
  .shM 3159 3379 518626,
  .shM 3543 3544 3630382,
  .shM 3544 3664 2593130,
  .shM 3664 3748 1555878,
  .shM 3803 3804 518626,
  .shM 3838 3839 1555878,
  .shM 3858 3859 518626,
  .shM 3868 3869 1037252,
  .shM 3872 3873 1555878,
  .shM 815 1495 1555878,
  .shM 1495 2055 1037252,
  .shM 2055 2510 518626,
  .shM 2873 2874 518626,
  .shM 3159 3160 1037252,
  .shM 3160 3380 518626,
  .shM 3544 3545 518626,
  .shM 3664 3665 518626,
  .shM 3748 3749 1037252,
  .shM 3749 3805 518626,
  .shM 3839 3840 1037252,
  .shM 3840 3860 518626,
  .shM 3869 3870 518626,
  .shM 3873 3874 1037252,
  .shM 3874 3875 518626,
  .force 138 1 [(2739, 4)] 1037252,
  .force 70 1 [(2780, 4)] 518626,
  .force 522 1 [(2416, 4)] 1920623,
  .force 0 1 [(3318, 4)] 20140649,
  .force 4 1 [(3098, 4)] 30421643,
  .force 16 1 [(3065, 4)] 1377285,
  .force 12 1 [(3066, 4)] 7975020,
  .force 526 1 [(2415, 4)] 1377285,
  .force 514 1 [(2448, 4)] 5024820,
  .force 66 1 [(2784, 4)] 12447024,
  .force 518 1 [(2420, 4)] 2235944,
  .force 8 1 [(3070, 4)] 8603743,
  .force 560 1 [(2384, 4)] 340033,
  .force 112 1 [(2744, 4)] 2834574,
  .force 74 1 [(2779, 4)] 2831893,
  .force 108 1 [(2748, 4)] 5463442,
  .force 62 1 [(2812, 4)] 9122369,
  .force 272 2 [(2678, 3)] 2754570,
  .force 537 2 [(1953, 3)] 5509140,
  .force 218 2 [(2774, 3)] 3748921,
  .force 176 2 [(3289, 3)] 14002902,
  .force 251 2 [(2691, 3)] 2754570,
  .force 182 2 [(3278, 3)] 9640995,
  .force 531 2 [(1964, 3)] 2235944,
  .force 284 2 [(2676, 3)] 11018280,
  .force 215 2 [(2783, 3)] 6884001,
  .force 269 2 [(2680, 3)] 2754570,
  .force 173 2 [(3338, 3)] 23771031,
  .force 170 2 [(3623, 3)] 27665566,
  .force 212 2 [(2832, 3)] 15294422,
  .force 561 2 [(1883, 3)] 2754570,
  .force 760 2 [(1762, 3)] 5509140,
  .force 179 2 [(3280, 3)] 7745084,
  .force 534 2 [(1955, 3)] 6580698,
  .force 528 2 [(2013, 3)] 8263710,
  .force 221 2 [(2772, 3)] 5844509,
  .force 248 2 [(2693, 3)] 1895911,
  .force 245 2 [(2702, 3)] 2754570,
  .force 385 3 [(2604, 2)] 13140035,
  .force 351 3 [(2764, 2)] 6491316,
  .force 562 3 [(1267, 2)] 8965610,
  .force 326 3 [(3438, 2)] 5883479,
  .force 545 3 [(1388, 2)] 8263710,
  .force 345 3 [(2846, 2)] 2112475,
  .force 547 3 [(1385, 2)] 15701367,
  .force 706 3 [(1032, 2)] 15825520,
  .force 383 3 [(2607, 2)] 9640995,
  .force 349 3 [(2767, 2)] 5151954,
  .force 368 3 [(2631, 2)] 2754570,
  .force 322 3 [(3517, 2)] 5137225,
  .force 328 3 [(3435, 2)] 7448120,
  .force 347 3 [(2782, 2)] 4131855,
  .force 366 3 [(2646, 2)] 12186874,
  .force 320 3 [(3777, 2)] 2754570,
  .force 396 3 [(2601, 2)] 20659275,
  .force 543 3 [(1403, 2)] 1555878,
  .force 324 3 [(3453, 2)] 1037252
]

private def certR4S4Chunk20 : List DualEntry := [
  .force 370 3 [(2628, 2)] 8263710,
  .force 541 3 [(1467, 2)] 7260764,
  .force 482 4 [(2515, 1)] 6402105,
  .force 489 4 [(2511, 1)] 5704886,
  .force 473 4 [(2557, 1)] 3198702,
  .force 464 4 [(2759, 1)] 2593130,
  .force 463 4 [(2781, 1)] 1806700,
  .force 455 4 [(3546, 1)] 2074504,
  .force 563 4 [(520, 1)] 11952614,
  .force 555 4 [(700, 1)] 12830126,
  .force 554 4 [(722, 1)] 5509140,
  .force 465 4 [(2755, 1)] 4293295,
  .force 553 4 [(796, 1)] 1896815,
  .force 462 4 [(2855, 1)] 2963261,
  .force 556 4 [(696, 1)] 11409772,
  .force 451 4 [(3841, 1)] 1020099,
  .force 474 4 [(2553, 1)] 12872822,
  .force 472 4 [(2579, 1)] 5079725,
  .force 641 4 [(126, 1)] 23856796,
  .force 453 4 [(3572, 1)] 1377285,
  .force 481 4 [(2519, 1)] 5509140,
  .force 454 4 [(3550, 1)] 1377285,
  .force 121 1 [(2335, 3), (2714, 1)] 357186,
  .force 136 1 [(2367, 3), (2578, 1)] 518626,
  .force 478 1 [(1884, 3), (2715, 1)] 518626,
  .force 106 1 [(2697, 3), (1383, 1)] 1521572,
  .force 143 1 [(2330, 3), (2713, 1)] 518626,
  .force 104 1 [(2280, 3), (3429, 1)] 518626,
  .force 759 1 [(2283, 3), (674, 1)] 374339,
  .force 168 1 [(3028, 3), (702, 1)] 518626,
  .force 151 1 [(2272, 3), (3388, 1)] 518626,
  .force 60 1 [(2414, 3), (2912, 1)] 161440,
  .force 146 1 [(2374, 3), (2547, 1)] 518626,
  .force 418 1 [(1961, 3), (2909, 1)] 518626,
  .force 148 1 [(2365, 3), (2587, 1)] 518626,
  .force 60 1 [(2408, 3), (2939, 1)] 518626,
  .force 560 1 [(2338, 3), (674, 1)] 144287,
  .force 86 1 [(2414, 3), (2559, 1)] 357186,
  .force 58 1 [(2375, 3), (3062, 1)] 364745,
  .force 32 1 [(3017, 3), (1464, 1)] 340033,
  .force 58 1 [(2369, 3), (3126, 1)] 518626,
  .force 100 1 [(2287, 3), (3427, 1)] 374339,
  .force 560 1 [(2383, 3), (508, 1)] 1037252,
  .force 143 1 [(2733, 3), (1189, 1)] 1037252,
  .force 521 1 [(1956, 3), (2281, 1)] 518626,
  .force 137 1 [(3016, 3), (933, 1)] 518626,
  .force 156 1 [(3092, 3), (650, 1)] 34306,
  .force 163 1 [(3023, 3), (731, 1)] 407657,
  .force 128 1 [(2284, 3), (3381, 1)] 163659,
  .force 54 1 [(2338, 3), (3553, 1)] 518626,
  .force 102 1 [(2692, 3), (1411, 1)] 333153,
  .force 42 1 [(3279, 3), (935, 1)] 518626,
  .force 519 1 [(1932, 3), (2392, 1)] 518626,
  .force 86 1 [(2778, 3), (1180, 1)] 518626,
  .force 115 1 [(3028, 3), (907, 1)] 518626,
  .force 419 1 [(1989, 3), (2881, 1)] 518626,
  .force 759 1 [(2287, 3), (668, 1)] 1017880,
  .force 128 1 [(2254, 3), (3771, 1)] 518626,
  .force 123 1 [(3028, 3), (899, 1)] 2868350,
  .force 32 1 [(3092, 3), (1219, 1)] 518626,
  .force 166 1 [(3015, 3), (814, 1)] 1037252,
  .force 83 1 [(2444, 3), (2529, 1)] 1377285,
  .force 86 1 [(3064, 3), (906, 1)] 2550605,
  .force 86 1 [(2442, 3), (2532, 1)] 1555878,
  .force 139 1 [(2681, 3), (1441, 1)] 1555878,
  .force 168 1 [(3312, 3), (304, 1)] 3382189,
  .force 57 1 [(2317, 3), (3807, 1)] 518626,
  .force 137 1 [(2366, 3), (2586, 1)] 123688,
  .force 97 1 [(2268, 3), (3631, 1)] 518626,
  .force 459 1 [(1832, 3), (3462, 1)] 518626,
  .force 418 1 [(1924, 3), (3048, 1)] 518626,
  .force 150 1 [(3016, 3), (920, 1)] 494517,
  .force 160 1 [(3028, 3), (731, 1)] 110969,
  .force 143 1 [(2380, 3), (2544, 1)] 518626,
  .force 150 1 [(3058, 3), (869, 1)] 178593,
  .force 143 1 [(2681, 3), (1440, 1)] 518626,
  .force 132 1 [(2679, 3), (1460, 1)] 1037252,
  .force 58 1 [(2411, 3), (2926, 1)] 518626,
  .force 73 1 [(2806, 3), (1220, 1)] 1377285,
  .force 118 1 [(2342, 3), (2711, 1)] 2754570,
  .force 550 1 [(2327, 3), (815, 1)] 552932,
  .force 137 1 [(2679, 3), (1449, 1)] 697219,
  .force 167 1 [(3059, 3), (585, 1)] 858659,
  .force 106 1 [(2692, 3), (1401, 1)] 858659,
  .force 165 1 [(3019, 3), (781, 1)] 178593,
  .force 517 1 [(2379, 3), (753, 1)] 518626,
  .force 111 1 [(2373, 3), (2588, 1)] 518626,
  .force 74 1 [(2443, 3), (2595, 1)] 41865,
  .force 11 1 [(3279, 3), (1600, 1)] 518626,
  .force 166 1 [(3058, 3), (595, 1)] 340033,
  .force 749 1 [(1832, 3), (2427, 1)] 518626,
  .force 143 1 [(2688, 3), (1355, 1)] 161440,
  .force 142 1 [(2737, 3), (1172, 1)] 504983,
  .force 121 1 [(2380, 3), (2548, 1)] 178593,
  .force 240 1 [(2688, 3), (781, 1)] 340033,
  .force 96 1 [(2806, 3), (1143, 1)] 1555878,
  .force 521 1 [(1920, 3), (2417, 1)] 634489,
  .force 146 1 [(2415, 3), (2514, 1)] 518626,
  .force 98 1 [(2342, 3), (2791, 1)] 1232998,
  .force 142 1 [(2692, 3), (1338, 1)] 531267,
  .force 749 1 [(2283, 3), (738, 1)] 250651,
  .force 133 1 [(3019, 3), (922, 1)] 858659,
  .force 136 1 [(3016, 3), (934, 1)] 340033,
  .force 146 1 [(2253, 3), (3750, 1)] 501473,
  .force 237 1 [(2685, 3), (815, 1)] 518626,
  .force 469 1 [(1832, 3), (3398, 1)] 518626,
  .force 46 1 [(3477, 3), (844, 1)] 518626,
  .force 71 1 [(2444, 3), (2595, 1)] 858659,
  .force 164 1 [(3018, 3), (785, 1)] 518626,
  .force 146 1 [(2274, 3), (3384, 1)] 178593,
  .force 146 1 [(2261, 3), (3490, 1)] 518626,
  .force 115 1 [(2697, 3), (1347, 1)] 858659,
  .force 137 1 [(2687, 3), (1361, 1)] 178593,
  .force 107 1 [(2687, 3), (1461, 1)] 340033,
  .force 106 1 [(2686, 3), (1465, 1)] 518626,
  .force 46 1 [(3312, 3), (880, 1)] 858659,
  .force 86 1 [(3059, 3), (924, 1)] 407657,
  .force 15 1 [(3028, 3), (1943, 1)] 1215845,
  .force 55 1 [(2317, 3), (3821, 1)] 518626,
  .force 27 1 [(3059, 3), (1275, 1)] 1348740,
  .force 517 1 [(2372, 3), (815, 1)] 144287,
  .force 82 1 [(2444, 3), (2530, 1)] 195746,
  .force 151 1 [(3022, 3), (898, 1)] 1342979,
  .force 111 1 [(2275, 3), (3416, 1)] 518626,
  .force 521 1 [(2368, 3), (789, 1)] 518626,
  .force 70 1 [(2443, 3), (2599, 1)] 858659,
  .force 162 1 [(3016, 3), (815, 1)] 858659,
  .force 111 1 [(2692, 3), (1375, 1)] 207138
]

private def certR4S4Chunk21 : List DualEntry := [
  .force 15 1 [(3059, 3), (1825, 1)] 161440,
  .force 132 1 [(2681, 3), (1451, 1)] 340033,
  .force 137 1 [(2730, 3), (1207, 1)] 518626,
  .force 413 1 [(1932, 3), (3077, 1)] 322880,
  .force 58 1 [(2444, 3), (2881, 1)] 136728,
  .force 31 1 [(3059, 3), (1265, 1)] 397362,
  .force 71 1 [(2411, 3), (2640, 1)] 518626,
  .force 133 1 [(2733, 3), (1196, 1)] 518626,
  .force 247 1 [(2692, 3), (695, 1)] 322880,
  .force 104 1 [(2324, 3), (2840, 1)] 518626,
  .force 26 1 [(3019, 3), (1476, 1)] 518626,
  .force 167 1 [(3023, 3), (721, 1)] 518626,
  .force 520 1 [(1914, 3), (2491, 1)] 518626,
  .force 749 1 [(2279, 3), (753, 1)] 518626,
  .force 61 1 [(3477, 3), (829, 1)] 1377285,
  .force 116 1 [(3023, 3), (924, 1)] 629595,
  .force 164 1 [(3019, 3), (782, 1)] 244781,
  .force 533 1 [(2409, 3), (529, 1)] 340033,
  .force 117 1 [(2342, 3), (2712, 1)] 1037252,
  .force 162 1 [(3017, 3), (805, 1)] 518626,
  .force 417 1 [(1954, 3), (2940, 1)] 518626,
  .force 550 1 [(2333, 3), (759, 1)] 824353,
  .force 137 1 [(2732, 3), (1195, 1)] 717818,
  .force 0 1 [(3477, 3), (2146, 1)] 518626,
  .force 168 1 [(3477, 3), (268, 1)] 518626,
  .force 148 1 [(3015, 3), (934, 1)] 672507,
  .force 56 1 [(2317, 3), (3811, 1)] 518626,
  .force 146 1 [(2323, 3), (2734, 1)] 518626,
  .force 160 1 [(3284, 3), (360, 1)] 764843,
  .force 60 1 [(2442, 3), (2885, 1)] 178593,
  .force 163 1 [(3279, 3), (360, 1)] 451002,
  .force 134 1 [(2681, 3), (1446, 1)] 518626,
  .force 150 1 [(2366, 3), (2573, 1)] 518626,
  .force 419 1 [(1875, 3), (3567, 1)] 518626,
  .force 551 1 [(1887, 3), (2399, 1)] 518626,
  .force 32 1 [(3477, 3), (948, 1)] 518626,
  .force 31 1 [(3477, 3), (949, 1)] 979923,
  .force 514 1 [(2442, 3), (650, 1)] 484320,
  .force 150 1 [(2736, 3), (1173, 1)] 185549,
  .force 560 1 [(2333, 3), (695, 1)] 195746,
  .force 409 1 [(1932, 3), (3666, 1)] 518626,
  .force 123 1 [(3064, 3), (869, 1)] 221118,
  .force 134 1 [(2688, 3), (1361, 1)] 858659,
  .force 104 1 [(2688, 3), (1461, 1)] 229847,
  .force 163 1 [(3017, 3), (795, 1)] 518626,
  .force 517 1 [(1929, 3), (2430, 1)] 518626,
  .force 478 1 [(1932, 3), (2546, 1)] 518626,
  .force 94 1 [(2444, 3), (2518, 1)] 340033,
  .force 414 1 [(1932, 3), (3049, 1)] 1037252,
  .force 85 1 [(3059, 3), (925, 1)] 337609,
  .force 124 1 [(2742, 3), (1172, 1)] 518626,
  .force 27 1 [(3279, 3), (1040, 1)] 1555878,
  .force 136 1 [(2686, 3), (1365, 1)] 518626,
  .force 124 1 [(2415, 3), (2518, 1)] 178593,
  .force 112 1 [(2330, 3), (2741, 1)] 153881,
  .force 94 1 [(2262, 3), (3806, 1)] 518626,
  .force 749 1 [(2278, 3), (759, 1)] 89382,
  .force 87 1 [(2284, 3), (3669, 1)] 518626,
  .force 141 1 [(3059, 3), (869, 1)] 637541,
  .force 60 1 [(3477, 3), (830, 1)] 518626,
  .force 123 1 [(2697, 3), (1339, 1)] 212899,
  .force 141 1 [(2737, 3), (1173, 1)] 851703,
  .force 521 1 [(2409, 3), (595, 1)] 178593,
  .force 82 1 [(2443, 3), (2533, 1)] 1181539,
  .force 151 1 [(2372, 3), (2551, 1)] 892965,
  .force 94 1 [(2269, 3), (3631, 1)] 518626,
  .force 85 1 [(3092, 3), (880, 1)] 1039676,
  .force 141 1 [(2773, 3), (1143, 1)] 518626,
  .force 14 1 [(2211, 2), (3440, 2)] 518626,
  .force 142 1 [(1675, 2), (3229, 2)] 1308673,
  .force 35 1 [(1934, 2), (3085, 2)] 1377285,
  .force 125 1 [(1685, 2), (3230, 2)] 2074504,
  .force 68 1 [(1882, 2), (2769, 2)] 625989,
  .force 66 1 [(1690, 2), (3442, 2)] 518626,
  .force 41 1 [(1950, 2), (2987, 2)] 340033,
  .force 39 1 [(1768, 2), (3442, 2)] 1555878,
  .force 93 1 [(1625, 2), (3702, 2)] 721640,
  .force 37 1 [(1889, 2), (3085, 2)] 697219,
  .force 297 1 [(1294, 2), (3117, 2)] 497265,
  .force 301 1 [(1199, 2), (3437, 2)] 518626,
  .force 95 1 [(1670, 2), (3283, 2)] 518626,
  .force 520 1 [(1410, 2), (2320, 2)] 364066,
  .force 129 1 [(1678, 2), (3232, 2)] 244781,
  .force 520 1 [(1322, 2), (2405, 2)] 518626,
  .force 127 1 [(1902, 2), (2653, 2)] 516926,
  .force 91 1 [(1946, 2), (2653, 2)] 518626,
  .force 91 1 [(1827, 2), (2769, 2)] 501397,
  .force 116 1 [(1789, 2), (2826, 2)] 518626,
  .force 95 1 [(2007, 2), (2618, 2)] 861190,
  .force 114 1 [(1678, 2), (3239, 2)] 273845,
  .force 45 1 [(1756, 2), (3440, 2)] 1037252,
  .force 87 1 [(1991, 2), (2639, 2)] 1864933,
  .force 114 1 [(1925, 2), (2630, 2)] 328269,
  .force 72 1 [(1681, 2), (3437, 2)] 109981,
  .force 47 1 [(1853, 2), (3112, 2)] 1555878,
  .force 301 1 [(1450, 2), (2956, 2)] 518626,
  .force 45 1 [(1733, 2), (3497, 2)] 1037252,
  .force 516 1 [(1422, 2), (2339, 2)] 17153,
  .force 127 1 [(1934, 2), (2621, 2)] 178593,
  .force 89 1 [(1952, 2), (2653, 2)] 1413291,
  .force 516 1 [(1315, 2), (2446, 2)] 1037252,
  .force 147 1 [(1980, 2), (2609, 2)] 308258,
  .force 685 1 [(1396, 2), (2216, 2)] 697219,
  .force 149 1 [(1819, 2), (2722, 2)] 2074504,
  .force 131 1 [(1645, 2), (3311, 2)] 1224451,
  .force 97 1 [(1798, 2), (2826, 2)] 875812,
  .force 110 1 [(1910, 2), (2653, 2)] 518626,
  .force 129 1 [(1825, 2), (2723, 2)] 357186,
  .force 91 1 [(1655, 2), (3337, 2)] 1037252,
  .force 295 1 [(1410, 2), (2976, 2)] 518626,
  .force 97 1 [(1960, 2), (2630, 2)] 518626,
  .force 297 1 [(1410, 2), (2970, 2)] 340033,
  .force 72 1 [(1877, 2), (2769, 2)] 947118,
  .force 45 1 [(1880, 2), (3052, 2)] 518626,
  .force 72 1 [(1636, 2), (3701, 2)] 1697471,
  .force 93 1 [(1679, 2), (3275, 2)] 178593,
  .force 520 1 [(1329, 2), (2401, 2)] 518626,
  .force 289 1 [(1269, 2), (3592, 2)] 1377285,
  .force 114 1 [(1911, 2), (2644, 2)] 67708,
  .force 343 1 [(1420, 2), (2653, 2)] 680066,
  .force 112 1 [(1912, 2), (2644, 2)] 113416,
  .force 14 1 [(2405, 2), (2982, 2)] 518626,
  .force 127 1 [(1907, 2), (2642, 2)] 518107,
  .force 129 1 [(1790, 2), (2805, 2)] 518626,
  .force 116 1 [(1669, 2), (3247, 2)] 884418,
  .force 95 1 [(1947, 2), (2644, 2)] 337502,
  .force 97 1 [(1654, 2), (3332, 2)] 705766,
  .force 318 1 [(1374, 2), (2799, 2)] 518626
]

private def certR4S4Chunk22 : List DualEntry := [
  .force 147 1 [(1816, 2), (2726, 2)] 518626,
  .force 43 1 [(1714, 2), (3702, 2)] 1922667,
  .force 149 1 [(1806, 2), (2735, 2)] 518626,
  .force 93 1 [(1681, 2), (3273, 2)] 1445897,
  .force 116 1 [(1813, 2), (2741, 2)] 883371,
  .force 112 1 [(1625, 2), (3618, 2)] 315612,
  .force 68 1 [(2012, 2), (2673, 2)] 933335,
  .force 125 1 [(1934, 2), (2622, 2)] 1037252,
  .force 14 1 [(2188, 2), (3497, 2)] 314117,
  .force 131 1 [(1662, 2), (3247, 2)] 152834,
  .force 43 1 [(1878, 2), (3055, 2)] 518626,
  .force 138 1 [(1905, 2), (2639, 2)] 209571,
  .force 560 1 [(1260, 2), (2382, 2)] 518626,
  .force 343 1 [(1116, 2), (3316, 2)] 697219,
  .force 87 1 [(1982, 2), (2648, 2)] 1037252,
  .force 129 1 [(1902, 2), (2651, 2)] 518626,
  .force 127 1 [(1679, 2), (3232, 2)] 340033,
  .force 41 1 [(1854, 2), (3117, 2)] 1037252,
  .force 47 1 [(1732, 2), (3497, 2)] 518626,
  .force 129 1 [(1986, 2), (2609, 2)] 1247620,
  .force 112 1 [(2008, 2), (2609, 2)] 518626,
  .force 364 1 [(1356, 2), (2653, 2)] 518626,
  .force 318 1 [(1438, 2), (2735, 2)] 1037252,
  .force 97 1 [(1822, 2), (2768, 2)] 977198,
  .force 97 1 [(1824, 2), (2766, 2)] 518626,
  .force 138 1 [(1663, 2), (3243, 2)] 518626,
  .force 520 1 [(1459, 2), (2305, 2)] 1555878,
  .force 129 1 [(1688, 2), (3227, 2)] 518626,
  .force 93 1 [(1655, 2), (3333, 2)] 518626,
  .force 12 1 [(2212, 2), (3440, 2)] 518626,
  .force 14 1 [(2203, 2), (3448, 2)] 518626,
  .force 140 1 [(1920, 2), (2623, 2)] 74494,
  .force 68 1 [(1889, 2), (2765, 2)] 250822,
  .force 142 1 [(1624, 2), (3591, 2)] 409647,
  .force 299 1 [(1188, 2), (3449, 2)] 1377285,
  .force 297 1 [(1452, 2), (2959, 2)] 1037252,
  .force 297 1 [(1459, 2), (2955, 2)] 2597338,
  .force 114 1 [(1625, 2), (3617, 2)] 518626,
  .force 560 1 [(1369, 2), (2273, 2)] 518626,
  .force 138 1 [(1918, 2), (2626, 2)] 518626,
  .force 114 1 [(1922, 2), (2633, 2)] 518626,
  .force 140 1 [(1807, 2), (2736, 2)] 333077,
  .force 301 1 [(1317, 2), (3055, 2)] 340033,
  .force 140 1 [(1820, 2), (2723, 2)] 518626,
  .force 91 1 [(1799, 2), (2831, 2)] 1741427,
  .force 149 1 [(1980, 2), (2608, 2)] 161440,
  .force 14 1 [(2169, 2), (3701, 2)] 884575,
  .force 127 1 [(1923, 2), (2626, 2)] 518626,
  .force 520 1 [(1309, 2), (2418, 2)] 518626,
  .force 112 1 [(1909, 2), (2653, 2)] 1037252,
  .force 147 1 [(1676, 2), (3228, 2)] 736553,
  .force 318 1 [(1360, 2), (2810, 2)] 518626,
  .force 114 1 [(1646, 2), (3332, 2)] 528870,
  .force 520 1 [(1324, 2), (2403, 2)] 498305,
  .force 47 1 [(1758, 2), (3437, 2)] 85765,
  .force 64 1 [(1690, 2), (3470, 2)] 518626,
  .force 47 1 [(1868, 2), (3063, 2)] 153881,
  .force 116 1 [(1913, 2), (2641, 2)] 518626,
  .force 516 1 [(1424, 2), (2337, 2)] 518626,
  .force 47 1 [(1747, 2), (3448, 2)] 152834,
  .force 140 1 [(1673, 2), (3232, 2)] 1489690,
  .force 125 1 [(1903, 2), (2653, 2)] 1020099,
  .force 87 1 [(1676, 2), (3316, 2)] 819325,
  .force 364 1 [(1358, 2), (2648, 2)] 858659,
  .force 114 1 [(1670, 2), (3247, 2)] 518626,
  .force 95 1 [(2010, 2), (2615, 2)] 1037252,
  .force 315 2 [(3442, 2), (500, 1)] 492867,
  .force 264 2 [(2244, 2), (2770, 1)] 2074504,
  .force 249 2 [(2973, 2), (1580, 1)] 163864,
  .force 195 2 [(3305, 2), (1844, 1)] 1037252,
  .force 355 2 [(2637, 2), (798, 1)] 858659,
  .force 533 2 [(1904, 2), (778, 1)] 1950816,
  .force 552 2 [(1823, 2), (724, 1)] 518626,
  .force 263 2 [(2958, 2), (1582, 1)] 1377285,
  .force 532 2 [(1404, 2), (1859, 1)] 2933163,
  .force 530 2 [(1916, 2), (812, 1)] 518626,
  .force 315 2 [(3470, 2), (483, 1)] 518626,
  .force 310 2 [(3448, 2), (527, 1)] 1392014,
  .force 470 2 [(1198, 2), (3206, 1)] 518626,
  .force 429 2 [(1293, 2), (3786, 1)] 518626,
  .force 192 2 [(3231, 2), (2011, 1)] 340033,
  .force 239 2 [(2437, 2), (2521, 1)] 858659,
  .force 533 2 [(1407, 2), (1855, 1)] 1218269,
  .force 618 2 [(2012, 2), (344, 1)] 334730,
  .force 228 2 [(2187, 2), (3761, 1)] 740288,
  .force 238 2 [(2220, 2), (3261, 1)] 1037252,
  .force 428 2 [(1364, 2), (3287, 1)] 518626,
  .force 430 2 [(1308, 2), (3572, 1)] 486744,
  .force 257 2 [(2274, 2), (2659, 1)] 340033,
  .force 460 2 [(1259, 2), (2855, 1)] 518626,
  .force 250 2 [(2205, 2), (3186, 1)] 518626,
  .force 255 2 [(2341, 2), (2536, 1)] 1377285,
  .force 227 2 [(2216, 2), (3552, 1)] 340033,
  .force 533 2 [(1949, 2), (641, 1)] 1037252,
  .force 470 2 [(1264, 2), (2700, 1)] 302281,
  .force 618 2 [(1447, 2), (1598, 1)] 518626,
  .force 365 2 [(2650, 2), (630, 1)] 1037252,
  .force 533 2 [(1389, 2), (1881, 1)] 518626,
  .force 247 2 [(2322, 2), (2581, 1)] 518626,
  .force 319 2 [(3701, 2), (358, 1)] 2074504,
  .force 262 2 [(2956, 2), (1598, 1)] 518626,
  .force 236 2 [(2643, 2), (1962, 1)] 181017,
  .force 230 2 [(2195, 2), (3610, 1)] 697219,
  .force 250 2 [(2319, 2), (2581, 1)] 161440,
  .force 429 2 [(1326, 2), (3548, 1)] 518626,
  .force 428 2 [(1319, 2), (3572, 1)] 210475,
  .force 529 2 [(1453, 2), (1872, 1)] 1005370,
  .force 695 2 [(1684, 2), (762, 1)] 462361,
  .force 532 2 [(1367, 2), (1942, 1)] 518626,
  .force 310 2 [(3288, 2), (634, 1)] 1362556,
  .force 258 2 [(2205, 2), (3169, 1)] 518626,
  .force 265 2 [(2305, 2), (2572, 1)] 1037252,
  .force 250 2 [(2326, 2), (2559, 1)] 518626,
  .force 532 2 [(1435, 2), (1840, 1)] 178593,
  .force 239 2 [(2207, 2), (3267, 1)] 518626,
  .force 264 2 [(2168, 2), (3561, 1)] 1189929,
  .force 315 2 [(3590, 2), (462, 1)] 789059,
  .force 207 2 [(2404, 2), (3195, 1)] 1037252,
  .force 235 2 [(2220, 2), (3325, 1)] 518626,
  .force 533 2 [(1905, 2), (773, 1)] 714265,
  .force 365 2 [(2647, 2), (632, 1)] 518626,
  .force 254 2 [(2701, 2), (1723, 1)] 518626,
  .force 247 2 [(2972, 2), (1593, 1)] 17153,
  .force 533 2 [(1947, 2), (648, 1)] 699750,
  .force 315 2 [(3234, 2), (724, 1)] 1095447,
  .force 449 2 [(1193, 2), (3786, 1)] 518626,
  .force 264 2 [(2617, 2), (1870, 1)] 2907620,
  .force 540 2 [(2007, 2), (527, 1)] 858659
]

private def certR4S4Chunk23 : List DualEntry := [
  .force 305 2 [(3618, 2), (724, 1)] 203014,
  .force 231 2 [(3051, 2), (1584, 1)] 1037252,
  .force 321 2 [(3498, 2), (353, 1)] 518626,
  .force 424 2 [(1428, 2), (3621, 1)] 518626,
  .force 258 2 [(2271, 2), (2663, 1)] 1037252,
  .force 262 2 [(2307, 2), (2581, 1)] 680066,
  .force 240 2 [(2202, 2), (3276, 1)] 518626,
  .force 336 2 [(2724, 2), (798, 1)] 858659,
  .force 241 2 [(2799, 2), (1702, 1)] 2074504,
  .force 227 2 [(2418, 2), (2559, 1)] 518626,
  .force 231 2 [(2771, 2), (1740, 1)] 518626,
  .force 695 2 [(1672, 2), (812, 1)] 518626,
  .force 254 2 [(2987, 2), (1554, 1)] 662913,
  .force 531 2 [(1931, 2), (711, 1)] 518626,
  .force 264 2 [(2213, 2), (3161, 1)] 518626,
  .force 533 2 [(1911, 2), (729, 1)] 450918,
  .force 229 2 [(3053, 2), (1584, 1)] 858659,
  .force 533 2 [(1948, 2), (643, 1)] 54627,
  .force 192 2 [(3439, 2), (1760, 1)] 1037252,
  .force 355 2 [(2636, 2), (803, 1)] 518626,
  .force 312 2 [(3230, 2), (773, 1)] 1360239,
  .force 540 2 [(1453, 2), (1751, 1)] 518626,
  .force 256 2 [(2638, 2), (1842, 1)] 1394438,
  .force 249 2 [(2643, 2), (1855, 1)] 337609,
  .force 449 2 [(1205, 2), (3750, 1)] 17153,
  .force 237 2 [(2647, 2), (1940, 1)] 340033,
  .force 250 2 [(2970, 2), (1584, 1)] 178593,
  .force 449 2 [(3117, 2), (119, 1)] 1700165,
  .force 426 2 [(1314, 2), (3786, 1)] 826777,
  .force 365 2 [(2987, 2), (344, 1)] 1221148,
  .force 257 2 [(2329, 2), (2538, 1)] 518626,
  .force 205 2 [(2308, 2), (3761, 1)] 296964,
  .force 314 2 [(3238, 2), (711, 1)] 518626,
  .force 264 2 [(2668, 2), (1767, 1)] 518626,
  .force 194 2 [(3238, 2), (1951, 1)] 518626,
  .force 365 2 [(2642, 2), (643, 1)] 317577,
  .force 220 2 [(2371, 2), (2761, 1)] 518626,
  .force 695 2 [(1674, 2), (798, 1)] 1027124,
  .force 249 2 [(2632, 2), (1870, 1)] 518626,
  .force 552 2 [(1822, 2), (729, 1)] 586334,
  .force 238 2 [(2195, 2), (3336, 1)] 340033,
  .force 264 2 [(2334, 2), (2534, 1)] 1037252,
  .force 206 2 [(3444, 2), (1571, 1)] 1555878,
  .force 551 2 [(1827, 2), (764, 1)] 777102,
  .force 426 2 [(1453, 2), (3197, 1)] 550508,
  .force 257 2 [(2638, 2), (1840, 1)] 1895911,
  .force 241 2 [(2435, 2), (2521, 1)] 178593,
  .force 220 2 [(3590, 2), (1508, 1)] 518626,
  .force 530 2 [(1917, 2), (803, 1)] 518626,
  .force 262 2 [(2386, 2), (2513, 1)] 518626,
  .force 530 2 [(1928, 2), (762, 1)] 518626,
  .force 220 2 [(2435, 2), (2663, 1)] 746147,
  .force 344 2 [(2831, 2), (513, 1)] 2754570,
  .force 230 2 [(2464, 2), (2534, 1)] 1037252,
  .force 235 2 [(2208, 2), (3361, 1)] 195746,
  .force 264 2 [(2672, 2), (1749, 1)] 1555878,
  .force 256 2 [(2208, 2), (3167, 1)] 841506,
  .force 470 2 [(1317, 2), (2586, 1)] 556378,
  .force 530 2 [(1359, 2), (2036, 1)] 161440,
  .force 532 2 [(1407, 2), (1857, 1)] 518626,
  .force 265 2 [(2669, 2), (1753, 1)] 680066,
  .force 334 2 [(2746, 2), (764, 1)] 260150,
  .force 264 2 [(2308, 2), (2568, 1)] 3111756,
  .force 618 2 [(1456, 2), (1580, 1)] 2385534,
  .force 254 2 [(2217, 2), (3167, 1)] 195746,
  .force 229 2 [(3087, 2), (1554, 1)] 518626,
  .force 551 2 [(1817, 2), (803, 1)] 1458842,
  .force 264 2 [(2178, 2), (3276, 1)] 518626,
  .force 312 2 [(3272, 2), (648, 1)] 1418547,
  .force 237 2 [(2282, 2), (2761, 1)] 518626,
  .force 620 2 [(1398, 2), (1598, 1)] 1037252,
  .force 696 2 [(1120, 2), (1962, 1)] 518626,
  .force 430 2 [(1407, 2), (3180, 1)] 1893487,
  .force 442 2 [(1346, 2), (2830, 1)] 680066,
  .force 315 2 [(3305, 2), (604, 1)] 2593130,
  .force 533 2 [(1456, 2), (1836, 1)] 207596,
  .force 695 2 [(1687, 2), (760, 1)] 1037252,
  .force 696 2 [(1680, 2), (722, 1)] 1555878,
  .force 315 2 [(3235, 2), (715, 1)] 3131333,
  .force 312 2 [(3229, 2), (778, 1)] 247205,
  .force 542 2 [(1963, 2), (513, 1)] 518626,
  .force 356 2 [(2642, 2), (724, 1)] 201568,
  .force 311 2 [(3252, 2), (702, 1)] 1037252,
  .force 247 2 [(2321, 2), (2586, 1)] 518626,
  .force 217 2 [(2725, 2), (2011, 1)] 178593,
  .force 314 2 [(3274, 2), (630, 1)] 1198692,
  .force 530 2 [(1931, 2), (760, 1)] 1037252,
  .force 529 2 [(2012, 2), (634, 1)] 1749200,
  .force 227 2 [(2446, 2), (2542, 1)] 518626,
  .force 240 2 [(2208, 2), (3263, 1)] 518626,
  .force 208 2 [(3590, 2), (1533, 1)] 1804071,
  .force 246 2 [(2987, 2), (1571, 1)] 1377285,
  .force 552 2 [(1264, 2), (1962, 1)] 337609,
  .force 262 2 [(2286, 2), (2655, 1)] 1037252,
  .force 249 2 [(2319, 2), (2586, 1)] 357186,
  .force 618 2 [(2467, 2), (119, 1)] 892965,
  .force 195 2 [(3277, 2), (1861, 1)] 340033,
  .force 313 2 [(3439, 2), (511, 1)] 1717318,
  .force 228 2 [(3054, 2), (1591, 1)] 518626,
  .force 206 2 [(2328, 2), (3552, 1)] 484320,
  .force 532 2 [(1346, 2), (2036, 1)] 357186,
  .force 219 2 [(2768, 2), (1870, 1)] 60054,
  .force 208 2 [(3442, 2), (1571, 1)] 544385,
  .force 315 2 [(3277, 2), (621, 1)] 2253097,
  .force 427 2 [(1359, 2), (3361, 1)] 322880,
  .force 552 3 [(782, 1), (1201, 1)] 273845,
  .force 542 3 [(687, 1), (1462, 1)] 518626,
  .force 440 3 [(806, 1), (3405, 1)] 340033,
  .force 630 3 [(800, 1), (916, 1)] 7387898,
  .force 442 3 [(806, 1), (3381, 1)] 374544,
  .force 356 3 [(2481, 1), (2576, 1)] 518626,
  .force 438 3 [(768, 1), (3776, 1)] 518626,
  .force 356 3 [(2134, 1), (3131, 1)] 518626,
  .force 337 3 [(2298, 1), (3684, 1)] 178593,
  .force 334 3 [(2470, 1), (3511, 1)] 518626,
  .force 333 3 [(2445, 1), (3808, 1)] 858659,
  .force 461 3 [(517, 1), (2845, 1)] 340033,
  .force 442 3 [(603, 1), (3684, 1)] 1002741,
  .force 337 3 [(2340, 1), (3549, 1)] 518626,
  .force 337 3 [(2336, 1), (3551, 1)] 501473,
  .force 346 3 [(2378, 1), (2845, 1)] 17153,
  .force 552 3 [(786, 1), (1197, 1)] 518626,
  .force 542 3 [(806, 1), (1355, 1)] 1019894,
  .force 461 3 [(439, 1), (3131, 1)] 1037252,
  .force 630 3 [(123, 1), (2026, 1)] 1037252,
  .force 542 3 [(787, 1), (1362, 1)] 697219,
  .force 450 3 [(434, 1), (3821, 1)] 1377285,
  .force 630 3 [(243, 1), (1466, 1)] 518626
]

private def certR4S4Chunk24 : List DualEntry := [
  .force 439 3 [(763, 1), (3526, 1)] 574891,
  .force 346 3 [(2137, 1), (3633, 1)] 518626,
  .force 333 3 [(2478, 1), (3761, 1)] 518626,
  .force 542 3 [(686, 1), (1463, 1)] 518626,
  .force 336 3 [(2298, 1), (3730, 1)] 340033,
  .force 439 3 [(768, 1), (3516, 1)] 802394,
  .force 542 3 [(678, 1), (1476, 1)] 518626,
  .force 442 3 [(612, 1), (3600, 1)] 518626,
  .force 442 3 [(751, 1), (3386, 1)] 518626,
  .force 440 3 [(683, 1), (3516, 1)] 518626,
  .force 542 3 [(783, 1), (1366, 1)] 1037252,
  .force 337 3 [(2352, 1), (3480, 1)] 518626,
  .force 337 3 [(2394, 1), (3420, 1)] 518626,
  .force 630 3 [(790, 1), (921, 1)] 1377285,
  .force 542 3 [(690, 1), (1461, 1)] 467372,
  .force 442 3 [(726, 1), (3393, 1)] 518626,
  .force 441 3 [(806, 1), (3384, 1)] 1377285,
  .force 337 3 [(2382, 1), (3430, 1)] 518626,
  .force 345 3 [(2129, 1), (3821, 1)] 244781,
  .force 440 3 [(633, 1), (3646, 1)] 518626,
  .force 451 3 [(439, 1), (3636, 1)] 1037252,
  .force 334 3 [(2336, 1), (3808, 1)] 598509,
  .force 442 3 [(665, 1), (3452, 1)] 518626,
  .force 450 3 [(768, 1), (2845, 1)] 161440,
  .force 451 3 [(434, 1), (3646, 1)] 697219,
  .force 450 3 [(442, 1), (3808, 1)] 1555878
]

def certR4S4Entries : List DualEntry :=
  ((((certR4S4Chunk0 ++ (certR4S4Chunk1 ++ certR4S4Chunk2)) ++ (certR4S4Chunk3 ++ (certR4S4Chunk4 ++ certR4S4Chunk5))) ++ ((certR4S4Chunk6 ++ (certR4S4Chunk7 ++ certR4S4Chunk8)) ++ (certR4S4Chunk9 ++ (certR4S4Chunk10 ++ certR4S4Chunk11)))) ++ (((certR4S4Chunk12 ++ (certR4S4Chunk13 ++ certR4S4Chunk14)) ++ (certR4S4Chunk15 ++ (certR4S4Chunk16 ++ certR4S4Chunk17))) ++ ((certR4S4Chunk18 ++ (certR4S4Chunk19 ++ certR4S4Chunk20)) ++ ((certR4S4Chunk21 ++ certR4S4Chunk22) ++ (certR4S4Chunk23 ++ certR4S4Chunk24)))))

theorem certR4S4_ok : checkGeneralDualCert 4 4 10 12 certR4S4D certR4S4Num certR4S4Den certR4S4Entries = true := by
  decide +kernel

end KS44KerR1

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  have hks : KS44SupR1.KSHyp 4 4 :=
    KS44KerR1.ks_of_general_dual_cert (r := 4) (s := 4) (dL := 10) (dM := 12)
      (D := KS44KerR1.certR4S4D) (num_c := KS44KerR1.certR4S4Num) (den_c := KS44KerR1.certR4S4Den)
      (by decide) (by decide) (by decide) (by decide)
      (by unfold KS44SupR1.starCard KS44KerR1.certR4S4Num KS44KerR1.certR4S4Den; decide)
      KS44KerR1.certR4S4Entries KS44KerR1.certR4S4_ok
  intro F hFr hFsh hFM
  have hres := hks (by omega) F hFr hFsh hFM
  simpa [KS44SupR1.starCard] using hres
