import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H2_R1_H4_R1_H1_R1.H2,
-- solved in proofs/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H2.R1.H4.R1.H1.R1.H2.lean (LTS 3a94032). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H2.R1.H4.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
Pure-kernel proof of `(KS_{4, 5})` (`OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2`), closing the `(r = 4, s = 5)`
Kleitman-point inequality at `n = 24` via Track 98's general `(s + 1)`-way Hall dual kernel
(`6,788` rows, `D = 52,118`, single `decide +kernel`).
-/

namespace KS45SupR3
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

end KS45SupR3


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

namespace KS45KerR3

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

end KS45KerR3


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

namespace KS45KerR3

open Finset Nat
open KS45SupR3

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

end KS45KerR3


/-
# Auto-generated Pure-Kernel Dual Certificate Data Definitions for `(KS_{4, 5})`
- Rank `r = 4`, matching number `s = 5`, `nB = 23`, `dL = 11`, `dM = 14`
- `num_c = 612`, `den_c = 191`, `D = 52118` (16 bits)
- Total entries: `6788` partitioned into `5` validity shards
-/

namespace KS45KerR3

def certR4S5D : Nat := 52118
def certR4S5Num : Nat := 612
def certR4S5Den : Nat := 191

private def certR4S5S0C0 : List DualEntry := [
  .shL 1 0 468488702,
  .shL 232 231 127584864,
  .shL 233 232 95688648,
  .shL 631 460 31896216,
  .shL 61 60 31896216,
  .shL 478 288 31896216,
  .shL 44 25 31896216,
  .shL 289 288 159481080,
  .shL 819 666 11987140,
  .shL 255 254 154848500,
  .shL 634 463 31896216,
  .shL 306 305 63792432,
  .shL 321 306 31896216,
  .shL 27 7 286064357,
  .shL 274 256 107675788,
  .shL 652 651 505919298,
  .shL 821 805 21941678,
  .shL 336 322 161554430,
  .shL 238 28 31896216,
  .shL 275 257 524359198,
  .shL 806 653 31896216,
  .shL 113 98 180990381,
  .shL 127 113 119662928,
  .shL 1212 1107 63792432,
  .shL 1000 987 71658187,
  .shL 48 47 100576395,
  .shL 466 465 63792432,
  .shL 807 654 31896216,
  .shL 959 958 13801969,
  .shL 1094 974 31896216,
  .shL 1108 988 21709298,
  .shL 541 528 171468220,
  .shL 153 141 63792432,
  .shL 1013 1001 68808498,
  .shL 240 30 72247671,
  .shL 467 277 153591746,
  .shL 655 654 95688648,
  .shL 115 100 21941678,
  .shL 700 686 31896216,
  .shL 542 529 97323509,
  .shL 554 542 75381831,
  .shL 375 165 22582640,
  .shL 1250 1239 11987140,
  .shL 241 31 23440977,
  .shL 278 260 149526542,
  .shL 656 655 31896216,
  .shL 961 960 21941678,
  .shL 130 116 104128939,
  .shL 1110 990 209670714,
  .shL 1228 1215 39472970,
  .shL 1015 1014 31896216,
  .shL 166 165 202395686,
  .shL 1486 1420 31896216,
  .shL 900 890 31896216,
  .shL 1430 1420 95688648,
  .shL 51 50 31896216,
  .shL 640 639 57903098,
  .shL 102 101 255169728,
  .shL 327 326 63792432,
  .shL 131 117 31896216,
  .shL 354 341 116981294,
  .shL 1124 1004 56215678,
  .shL 366 354 37785550,
  .shL 1241 1136 63792432,
  .shL 891 880 179616731,
  .shL 177 176 138603254,
  .shL 1157 1037 27622540,
  .shL 1497 1487 127584864,
  .shL 910 901 95688648,
  .shL 1440 1362 159481080,
  .shL 243 33 21941678,
  .shL 641 640 26006882,
  .shL 313 297 63792432,
  .shL 1098 978 191377296,
  .shL 1112 1098 63792432,
  .shL 1125 1005 127584864,
  .shL 367 366 31896216,
  .shL 1411 1333 31896216,
  .shL 1344 1253 191377296,
  .shL 749 739 159481080,
  .shL 1354 1263 318962160,
  .shL 397 396 17134618,
  .shL 1167 1047 31896216,
  .shL 1562 1507 63792432,
  .shL 919 911 31896216,
  .shL 1449 1371 159481080,
  .shL 34 14 33928818,
  .shL 88 71 31896216,
  .shL 104 103 95688648,
  .shL 690 689 79457565,
  .shL 704 533 16231083,
  .shL 1218 1113 31896216,
  .shL 1006 1005 95688648,
  .shL 729 728 95688648,
  .shL 1412 1334 104624579,
  .shL 1345 1254 54856501,
  .shL 389 179 11018390,
  .shL 1159 1039 274187125,
  .shL 1499 1489 31896216,
  .shL 759 750 31896216,
  .shL 1364 1273 414650808,
  .shL 196 188 31896216,
  .shL 1176 1175 63792432,
  .shL 1571 1516 95688648,
  .shL 774 767 31896216,
  .shL 1379 1288 31896216,
  .shL 1659 1623 63792432,
  .shL 299 282 33720346,
  .shL 676 675 159481080,
  .shL 1100 980 31896216,
  .shL 1219 1114 31896216,
  .shL 1323 1232 31896216,
  .shL 1335 1244 318962160,
  .shL 589 399 28039484,
  .shL 414 407 108599453,
  .shL 610 604 31896216,
  .shL 246 36 31896216,
  .shL 473 472 36169892,
  .shL 661 490 17826711,
  .shL 677 676 95688648,
  .shL 692 691 68172065,
  .shL 706 535 27516583,
  .shL 1220 1115 31896216,
  .shL 1233 1232 63792432,
  .shL 1140 1020 382754592,
  .shL 571 381 63792432,
  .shL 190 189 31896216,
  .shL 598 408 12821028
]

private def certR4S5S0C1 : List DualEntry := [
  .shL 415 408 31896216,
  .shL 611 605 159481080,
  .shL 787 782 63782165,
  .shL 284 283 31896216,
  .shL 662 491 31896216,
  .shL 678 507 31896216,
  .shL 982 967 89135950,
  .shL 707 693 192992954,
  .shL 149 136 21041213,
  .shL 1234 1129 63792432,
  .shL 885 884 191377296,
  .shL 1415 1337 95688648,
  .shL 392 382 63792432,
  .shL 915 762 161482507,
  .shL 770 762 31896216,
  .shL 930 777 31896216,
  .shL 936 783 31896216,
  .shL 788 787 31885949,
  .shL 792 788 127584864,
  .shL 646 475 31896216,
  .shL 679 508 95688648,
  .shL 694 693 31896216,
  .shL 708 707 31896216,
  .shL 550 537 31896216,
  .shL 1235 1130 127584864,
  .shL 733 721 95688648,
  .shL 1338 1337 63792432,
  .shL 754 753 159481080,
  .shL 916 907 191377296,
  .shL 607 600 159481080,
  .shL 784 778 127584864,
  .shL 789 784 31896216,
  .shL 793 622 31896216,
  .shL 949 946 31896216,
  .shL 476 475 191377296,
  .shL 664 493 31896216,
  .shL 833 817 63792432,
  .shL 348 347 127584864,
  .shL 998 997 191377296,
  .shL 551 538 127584864,
  .shL 1131 1011 31896216,
  .shL 734 733 63792432,
  .shL 1339 1338 31896216,
  .shL 394 384 142541556,
  .shL 403 394 78749124,
  .shL 411 403 46852908,
  .shL 608 607 31896216,
  .shL 614 613 63792432,
  .shL 619 618 606028104,
  .shL 623 619 382754592,
  .shL 797 626 127584864,
  .shL 952 950 95688648,
  .shL 459 269 31896216,
  .shL 304 303 37192457,
  .shL 510 494 159481080,
  .shL 335 334 31896216,
  .shL 1105 985 31896216,
  .shL 999 998 31896216,
  .shL 552 539 63792432,
  .shL 1237 1132 63792432,
  .shL 888 887 63792432,
  .shL 1418 1340 31896216,
  .shL 185 175 2056510,
  .shL 194 185 7945844,
  .shL 412 202 31896216,
  .shL 419 418 2552608,
  .shL 615 614 31896216,
  .shL 791 620 95688648,
  .shL 948 944 31896216,
  .shL 439 437 127584864,
  .shL 630 440 63792432,
  .shM 5810 5915 19909076,
  .shM 5916 5929 4482148,
  .shM 5930 6490 9954538,
  .shM 5942 6502 9954538,
  .shM 6111 6671 51642340,
  .shM 5918 6478 9954538,
  .shM 7036 7037 7921936,
  .shM 6111 6112 49772690,
  .shM 5954 6514 9954538,
  .shM 7060 7138 47145969,
  .shM 7568 7854 19909076,
  .shM 5931 5932 9954538,
  .shM 5827 5839 182608118,
  .shM 3648 4617 9954538,
  .shM 5839 5850 155398282,
  .shM 6123 6124 9954538,
  .shM 6189 6190 29863614,
  .shM 5955 5965 105625592,
  .shM 5444 5454 9954538,
  .shM 6200 6760 39818152,
  .shM 2650 3790 9954538,
  .shM 5800 5801 260113349,
  .shM 6023 6024 19909076,
  .shM 6584 6596 9954538,
  .shM 7129 7493 20117548,
  .shM 6607 7062 9954538,
  .shM 6685 7140 399432352,
  .shM 6751 7206 49772690,
  .shM 5966 6526 9954538,
  .shM 6135 6695 39818152,
  .shM 6201 6761 9954538,
  .shM 1321 2651 57694626,
  .shM 6256 6816 59727228,
  .shM 5870 5975 9073146,
  .shM 4648 5464 9954538,
  .shM 3736 3745 59727228,
  .shM 7159 7225 9954538,
  .shM 2660 3800 29863614,
  .shM 6825 7280 49772690,
  .shM 1375 2705 39818152,
  .shM 7280 7325 9954538,
  .shM 5802 5816 204103729,
  .shM 5934 6025 107467316,
  .shM 5934 5946 89590842,
  .shM 6037 6115 29863614,
  .shM 5946 5957 39818152,
  .shM 6125 6126 147285468,
  .shM 6192 6752 9954538,
  .shM 6517 6527 9954538,
  .shM 7514 7515 67257403,
  .shM 7580 7581 11987140,
  .shM 4761 5577 19909076,
  .shM 8141 8142 29863614,
  .shM 5191 5296 4539414,
  .shM 6144 6145 19909076,
  .shM 4714 4715 19909076,
  .shM 7226 7590 49772690
]

private def certR4S5S0C2 : List DualEntry := [
  .shM 4770 5586 9954538,
  .shM 1331 1376 19909076,
  .shM 6266 6311 29863614,
  .shM 7976 8196 29863614,
  .shM 5199 5304 9954538,
  .shM 6075 6635 49772690,
  .shM 6075 6153 9954538,
  .shM 1284 2614 26112839,
  .shM 6771 6779 29863614,
  .shM 3809 4778 19909076,
  .shM 7289 7653 9954538,
  .shM 2714 3854 29863614,
  .shM 7289 7334 31896216,
  .shM 2714 2750 19909076,
  .shM 6915 7370 9954538,
  .shM 8405 8525 9954538,
  .shM 5829 5830 7921936,
  .shM 7040 7041 59727228,
  .shM 7041 7053 49772690,
  .shM 5842 5853 9954538,
  .shM 7053 7064 9954538,
  .shM 6193 6753 9954538,
  .shM 6518 6528 9954538,
  .shM 6136 6137 11987140,
  .shM 6137 6203 2032602,
  .shM 7867 7868 13629733,
  .shM 6257 6258 6306278,
  .shM 2998 3151 58360507,
  .shM 4256 4376 9954538,
  .shM 6627 6628 9954538,
  .shM 6706 7161 9954538,
  .shM 1331 1332 169227146,
  .shM 4771 5587 17876474,
  .shM 2706 2707 57694626,
  .shM 6871 6872 9954538,
  .shM 8361 8362 9954538,
  .shM 5872 5880 21733206,
  .shM 4489 4580 9954538,
  .shM 5466 5474 9720766,
  .shM 4716 4724 9954538,
  .shM 1332 1340 69681766,
  .shM 6267 6275 79636304,
  .shM 2670 2715 29863614,
  .shM 7335 7699 11987140,
  .shM 2750 2751 9954538,
  .shM 6356 6916 39818152,
  .shM 8370 8406 39818152,
  .shM 3302 3422 19909076,
  .shM 5305 5312 9954538,
  .shM 4587 5403 6480841,
  .shM 4665 5481 9571503,
  .shM 3755 3762 9287415,
  .shM 1347 2677 9954538,
  .shM 8160 8167 19909076,
  .shM 5602 5647 18650890,
  .shM 7985 7992 9954538,
  .shM 4860 4867 5844653,
  .shM 7706 7742 9954538,
  .shM 1456 2786 9954538,
  .shM 8441 8561 18293418,
  .shM 6482 6483 40854992,
  .shM 6587 7042 43674884,
  .shM 6598 6599 16052344,
  .shM 7131 7132 19909076,
  .shM 6610 7065 89590842,
  .shM 7143 7507 13811270,
  .shM 7572 7573 39818152,
  .shM 3672 3673 9954538,
  .shM 7075 7153 39818152,
  .shM 7209 7219 32328593,
  .shM 3794 4763 19909076,
  .shM 7583 7638 7489559,
  .shM 4257 5073 14628357,
  .shM 6537 6538 92496712,
  .shM 5458 5467 9954538,
  .shM 5532 5533 9954538,
  .shM 7877 7878 9954538,
  .shM 6213 6268 39818152,
  .shM 1333 1378 9954538,
  .shM 6268 6313 9954538,
  .shM 7933 7978 9954538,
  .shM 4385 5201 9954538,
  .shM 6545 6546 9954538,
  .shM 4651 4659 13288369,
  .shM 3748 3756 9954538,
  .shM 6781 7236 29863614,
  .shM 3811 4780 19909076,
  .shM 1341 1386 19909076,
  .shM 6276 6321 179181684,
  .shM 8161 8206 119454456,
  .shM 3892 4861 9954538,
  .shM 7700 7736 49772690,
  .shM 3013 3014 19909076,
  .shM 4392 5208 39818152,
  .shM 3528 3619 39818152,
  .shM 6084 6644 19909076,
  .shM 6162 6722 30044010,
  .shM 6722 6788 20089472,
  .shM 2671 2678 49772690,
  .shM 7291 7298 33928818,
  .shM 2678 2723 9954538,
  .shM 6881 6888 9954538,
  .shM 8213 8378 121487058,
  .shM 6357 6364 89590842,
  .shM 8029 8249 39818152,
  .shM 5684 5712 9954538,
  .shM 8029 8057 9954538,
  .shM 3014 3020 9954538,
  .shM 5208 5214 9954538,
  .shM 3619 3625 9954538,
  .shM 3697 3703 9954538,
  .shM 6728 7183 9954538,
  .shM 6168 6234 19909076,
  .shM 1348 1354 19909076,
  .shM 6283 6289 59727228,
  .shM 7954 8174 9954538,
  .shM 5609 5654 9954538,
  .shM 7954 7999 19909076,
  .shM 3869 3905 68066108,
  .shM 6930 7385 9954538,
  .shM 8420 8540 29863614,
  .shM 6398 6958 19909076,
  .shM 8420 8448 39818152,
  .shM 4923 5739 8338880,
  .shM 8448 8469 29863614,
  .shM 5819 5832 37994022,
  .shM 7042 7043 29863614,
  .shM 7043 7055 19909076
]

private def certR4S5S0C3 : List DualEntry := [
  .shM 7055 7133 9954538,
  .shM 5960 6051 9954538,
  .shM 6688 6689 9954538,
  .shM 6129 6195 19909076,
  .shM 6620 6621 9954538,
  .shM 7153 7154 9954538,
  .shM 6765 7220 9954538,
  .shM 6260 6820 29863614,
  .shM 5970 5979 3183812,
  .shM 3683 4652 9954538,
  .shM 6148 6214 17876474,
  .shM 3749 3804 11987140,
  .shM 7275 7284 9954538,
  .shM 2709 3849 17876474,
  .shM 6829 6874 9954538,
  .shM 8199 8364 4618148,
  .shM 5397 5398 9954538,
  .shM 6155 6156 9954538,
  .shM 6214 6222 9954538,
  .shM 3811 3812 19909076,
  .shM 7656 7942 9954538,
  .shM 3857 4826 29863614,
  .shM 7656 7701 29863614,
  .shM 2752 2753 47049128,
  .shM 6358 6918 19909076,
  .shM 8407 8408 69681766,
  .shM 3304 4273 9954538,
  .shM 6547 6554 19909076,
  .shM 6716 6723 1781461,
  .shM 7608 7894 9954538,
  .shM 6843 6844 14650678,
  .shM 4788 4833 9954538,
  .shM 1423 1430 29863614,
  .shM 6364 6365 9954538,
  .shM 8030 8250 19909076,
  .shM 3928 4897 9954538,
  .shM 7744 7772 19909076,
  .shM 1710 1881 38484186,
  .shM 3310 3430 12206914,
  .shM 5314 5320 9954538,
  .shM 6651 7106 9954538,
  .shM 6163 6169 9954538,
  .shM 5549 5555 19909076,
  .shM 1349 1355 39818152,
  .shM 7669 7955 9954538,
  .shM 3870 4839 9954538,
  .shM 6850 6895 9954538,
  .shM 8220 8385 19909076,
  .shM 6335 6371 29863614,
  .shM 8420 8421 21941678,
  .shM 6399 6959 4511087,
  .shM 2794 2815 9954538,
  .shM 7414 7435 89590842,
  .shM 8569 8590 9954538,
  .shM 385 556 199090760,
  .shM 709 845 49772690,
  .shM 2295 3435 9954538,
  .shM 3540 4509 19909076,
  .shM 3540 3631 7603844,
  .shM 1161 1239 19909076,
  .shM 6174 6734 9954538,
  .shM 3770 3775 1956093,
  .shM 7250 7255 9954538,
  .shM 1360 1405 39818152,
  .shM 6855 6900 9954538,
  .shM 8180 8225 9954538,
  .shM 6931 6936 9954538,
  .shM 1441 1469 9954538,
  .shM 6959 6964 9954538,
  .shM 1469 1490 9954538,
  .shM 8069 8090 19909076,
  .shM 1505 2835 9954538,
  .shM 5805 5806 99545380,
  .shM 5938 6498 9954538,
  .shM 5833 5845 19909076,
  .shM 6118 6119 9954538,
  .shM 6510 6521 29863614,
  .shM 7145 7509 9954538,
  .shM 6756 7211 11987140,
  .shM 5961 5971 11987140,
  .shM 7067 7077 9954538,
  .shM 6700 7155 39818152,
  .shM 7155 7221 19909076,
  .shM 3796 4765 19909076,
  .shM 7585 7640 9954538,
  .shM 5980 6540 17003206,
  .shM 6709 7164 69681766,
  .shM 6709 6775 9954538,
  .shM 4719 4774 25798410,
  .shM 7935 8155 9954538,
  .shM 5634 5635 17759500,
  .shM 7935 7980 128107765,
  .shM 5980 5988 39818152,
  .shM 6079 6639 38781312,
  .shM 6157 6717 19700604,
  .shM 6783 7238 11987140,
  .shM 3805 3813 9954538,
  .shM 1343 1388 9954538,
  .shM 6322 6323 9954538,
  .shM 8207 8208 9954538,
  .shM 4827 4863 9954538,
  .shM 7702 7738 29863614,
  .shM 3168 3169 9954538,
  .shM 3425 4394 5889334,
  .shM 4394 4499 9954538,
  .shM 4590 5406 9954538,
  .shM 3698 3699 9817828,
  .shM 1295 2625 9954538,
  .shM 7245 7609 49772690,
  .shM 4789 5605 13787362,
  .shM 1350 1395 19909076,
  .shM 6285 6330 53837894,
  .shM 7950 7995 9954538,
  .shM 5650 5686 9954538,
  .shM 8215 8251 99545380,
  .shM 4870 4898 9954538,
  .shM 7772 7773 9954538,
  .shM 8564 8648 19909076,
  .shM 4274 4280 37577078,
  .shM 4400 5216 9954538,
  .shM 6000 6001 9954538,
  .shM 2564 2565 9954538,
  .shM 7543 7549 9954538,
  .shM 7615 7901 9954538,
  .shM 6845 6851 9636446,
  .shM 2686 2731 39818152,
  .shM 6851 6896 9954538,
  .shM 1436 1437 9954538
]

private def certR4S5S0C4 : List DualEntry := [
  .shM 8036 8037 3205304,
  .shM 5692 5720 19909076,
  .shM 8065 8285 19909076,
  .shM 3935 3956 19909076,
  .shM 7435 7436 79636304,
  .shM 8570 8591 29863614,
  .shM 386 1716 9954538,
  .shM 3180 4149 7921936,
  .shM 4285 5101 9954538,
  .shM 5900 5901 44172596,
  .shM 2401 2492 177247934,
  .shM 1162 1240 17928303,
  .shM 7190 7554 9954538,
  .shM 4745 5561 9954538,
  .shM 7620 7906 9954538,
  .shM 1405 1406 29863614,
  .shM 6901 7356 16052344,
  .shM 2736 2772 39818152,
  .shM 7751 7756 89228735,
  .shM 5697 5725 9954538,
  .shM 8070 8290 124879342,
  .shM 7420 7441 81034481,
  .shM 8575 8596 9954538,
  .shM 4930 4945 21660424,
  .shM 7441 7456 79636304,
  .shM 8610 8611 9954538,
  .shM 200 390 29863614,
  .shM 710 714 109499918,
  .shM 2044 2180 89590842,
  .shM 3440 4409 39818152,
  .shM 4409 4514 19909076,
  .shM 2405 2496 19909076,
  .shM 6101 6661 19909076,
  .shM 4679 4683 29863614,
  .shM 7190 7194 9692300,
  .shM 4745 4749 9954538,
  .shM 7620 7624 19909076,
  .shM 4800 4804 9954538,
  .shM 7675 7679 9954538,
  .shM 3835 3880 9954538,
  .shM 7356 7360 19909076,
  .shM 1410 1446 19909076,
  .shM 6377 6381 9954538,
  .shM 8262 8266 14286090,
  .shM 2804 3944 11987140,
  .shM 6405 6409 9954538,
  .shM 8074 8294 19909076,
  .shM 3961 3965 9954538,
  .shM 7805 7809 49772690,
  .shM 8680 8684 9954538,
  .shM 3980 4949 29863614,
  .shM 7809 7824 9954538,
  .shM 8615 8699 9954538,
  .shM 4949 4959 19909076,
  .shM 7470 7834 9954538,
  .shM 8625 8709 9954538,
  .shM 5807 5821 9954538,
  .shM 5938 5939 119454456,
  .shM 4094 4230 28039484,
  .shM 5951 6042 19909076,
  .shM 7057 7135 19909076,
  .shM 5951 5962 9954538,
  .shM 6053 6131 178764740,
  .shM 5451 5517 9954538,
  .shM 7576 7862 57694626,
  .shM 6053 6063 19909076,
  .shM 6131 6141 9954538,
  .shM 6757 6767 21524734,
  .shM 1327 2657 32588209,
  .shM 6262 6822 8338880,
  .shM 8146 8147 9954538,
  .shM 6540 6541 39818152,
  .shM 5461 5470 9954538,
  .shM 4720 5536 29863614,
  .shM 1327 1336 49772690,
  .shM 6270 6271 26116502,
  .shM 2710 2711 87117680,
  .shM 6831 6876 39818152,
  .shM 8201 8366 9954538,
  .shM 6541 6549 29863614,
  .shM 6718 7173 2032602,
  .shM 6784 7239 29863614,
  .shM 4728 4783 5889334,
  .shM 7944 8164 9954538,
  .shM 4828 5644 29863614,
  .shM 7703 7989 129408994,
  .shM 3859 3895 39818152,
  .shM 6920 7375 9954538,
  .shM 8410 8530 39818152,
  .shM 836 2166 4065204,
  .shM 3426 3531 11987140,
  .shM 4590 4591 9954538,
  .shM 6158 6165 2817267,
  .shM 4728 4735 9954538,
  .shM 3814 3821 97929722,
  .shM 7665 7951 9954538,
  .shM 4834 4835 6097806,
  .shM 8374 8381 39818152,
  .shM 6360 6367 119454456,
  .shM 8251 8252 89590842,
  .shM 4871 4899 9954538,
  .shM 7746 7774 19909076,
  .shM 8565 8649 19909076,
  .shM 3176 4145 9954538,
  .shM 4401 5217 9954538,
  .shM 5316 5322 9954538,
  .shM 6093 6653 9954538,
  .shM 6171 6731 54996143,
  .shM 7550 7616 17952983,
  .shM 6286 6292 9954538,
  .shM 3827 3872 19909076,
  .shM 4841 4877 7921936,
  .shM 8537 8543 19909076,
  .shM 7388 7416 99545380,
  .shM 8451 8571 49514455,
  .shM 2796 2817 9954538,
  .shM 6421 6422 9210716,
  .shM 8286 8307 9954538,
  .shM 196 197 166081986,
  .shM 1888 2041 129408994,
  .shM 4286 5102 9954538,
  .shM 5901 5902 34218058,
  .shM 6006 6007 71065336,
  .shM 5327 5418 9954538,
  .shM 6098 6176 201093451,
  .shM 6242 6802 39818152,
  .shM 6852 6857 39818152,
  .shM 2692 2737 19909076
]

private def certR4S5S0C5 : List DualEntry := [
  .shM 6897 6902 9954538,
  .shM 8227 8392 19909076,
  .shM 6378 6938 19909076,
  .shM 8427 8428 9954538,
  .shM 6966 7421 9954538,
  .shM 8575 8576 19909076,
  .shM 5726 5747 8665758,
  .shM 7806 8092 19909076,
  .shM 8681 8737 69681766,
  .shM 5761 5762 9954538,
  .shM 7821 8107 29863614,
  .shM 8737 8752 59727228,
  .shM 391 562 9954538,
  .shM 3184 3185 49772690,
  .shM 3321 4290 19909076,
  .shM 4406 4410 19909076,
  .shM 3542 3546 9954538,
  .shM 1163 1167 19909076,
  .shM 6098 6102 19909076,
  .shM 3711 3715 9954538,
  .shM 6740 7195 9954538,
  .shM 4750 5566 19909076,
  .shM 2695 2696 97929722,
  .shM 5617 5621 4419407,
  .shM 7680 7966 103819056,
  .shM 4805 4850 9954538,
  .shM 7966 8011 19909076,
  .shM 3913 3917 9954538,
  .shM 7361 7397 49772690,
  .shM 8266 8267 4331552,
  .shM 3941 3945 9954538,
  .shM 7397 7425 39818152,
  .shM 8460 8580 248863450,
  .shM 5730 5751 28039484,
  .shM 8095 8096 253052489,
  .shM 8480 8481 189388733,
  .shM 2826 2841 881392,
  .shM 6446 7006 9954538,
  .shM 8492 8496 19909076,
  .shM 1511 1521 9954538,
  .shM 6446 6456 19909076,
  .shM 8121 8341 29863614,
  .shM 8766 8801 99545380,
  .shM 394 565 19909076,
  .shM 3035 3188 29863614,
  .shM 3324 4293 69681766,
  .shM 4410 4413 9954538,
  .shM 4518 5334 9954538,
  .shM 3637 3640 109499918,
  .shM 7117 7120 79636304,
  .shM 6180 6183 29574374,
  .shM 3781 3784 9954538,
  .shM 7198 7264 59727228,
  .shM 3839 4808 29863614,
  .shM 7680 7683 89590842,
  .shM 3884 4853 9954538,
  .shM 7683 7728 79636304,
  .shM 3884 3920 81884417,
  .shM 6945 7400 9954538,
  .shM 8435 8555 9954538,
  .shM 5730 5733 9954538,
  .shM 7792 8078 9954538,
  .shM 1496 1499 9954538,
  .shM 5751 5754 9954538,
  .shM 8096 8099 19909076,
  .shM 8741 8744 348408830,
  .shM 5766 5769 19909076,
  .shM 8099 8114 9954538,
  .shM 8703 8759 119454456,
  .shM 3994 4963 9954538,
  .shM 7474 7838 39818152,
  .shM 8710 8713 19909076,
  .shM 3994 4000 59727228,
  .shM 7474 7480 9954538,
  .shM 8629 8635 29863614,
  .shM 8830 8840 59727228,
  .shM 2903 3056 19909076,
  .shM 3072 3087 29863614,
  .shM 4056 4070 9954538,
  .shM 5808 5822 51838754,
  .shM 4219 5035 19909076,
  .shM 4444 5260 19909076,
  .shM 5260 5351 9954538,
  .shM 4219 4231 9954538,
  .shM 2335 2347 59727228,
  .shM 2426 2438 64646697,
  .shM 6591 6603 29863614,
  .shM 6603 6681 19909076,
  .shM 3262 3273 36592356,
  .shM 2358 3498 9954538,
  .shM 4467 4558 9954538,
  .shM 5441 5452 19503941,
  .shM 4636 4702 9954538,
  .shM 7511 7577 9954538,
  .shM 3273 3283 26637818,
  .shM 3403 3508 9954538,
  .shM 6064 6624 16052344,
  .shM 7147 7157 9954538,
  .shM 6208 6768 19909076,
  .shM 6822 6823 9954538,
  .shM 3403 3412 19909076,
  .shM 5293 5302 19909076,
  .shM 6151 6711 69681766,
  .shM 6711 6777 9954538,
  .shM 2666 2667 11555864,
  .shM 6832 7287 19909076,
  .shM 3851 3852 27390452,
  .shM 6876 6877 29863614,
  .shM 8202 8367 9954538,
  .shM 5077 5085 19909076,
  .shM 4486 4494 19909076,
  .shM 2385 2476 9954538,
  .shM 2476 2554 19909076,
  .shM 7096 7174 29863614,
  .shM 7240 7604 49772690,
  .shM 7659 7945 19909076,
  .shM 4784 4829 19909076,
  .shM 7659 7704 99545380,
  .shM 3860 3896 29863614,
  .shM 7376 7740 8130408,
  .shM 8411 8531 9954538,
  .shM 4139 4140 9954538,
  .shM 1061 1062 77883076,
  .shM 6648 7103 49772690,
  .shM 7544 7545 9954538,
  .shM 6792 7247 9954538,
  .shM 7302 7666 27265068,
  .shM 2682 2727 9954538
]

private def certR4S5S0C6 : List DualEntry := [
  .shM 6332 6892 176264797,
  .shM 7997 8217 9954538,
  .shM 6332 6368 9954538,
  .shM 8252 8253 59727228,
  .shM 5688 5716 9954538,
  .shM 7775 8061 106583031,
  .shM 3018 3024 17876474,
  .shM 3307 3313 9954538,
  .shM 5892 5898 19909076,
  .shM 3623 3629 4925738,
  .shM 1159 1237 19909076,
  .shM 6166 6172 9954538,
  .shM 6232 6238 49772690,
  .shM 1352 1358 9954538,
  .shM 7307 7308 9954538,
  .shM 2732 2733 9954538,
  .shM 6897 6898 9954538,
  .shM 8178 8223 25798410,
  .shM 6373 6374 9954538,
  .shM 8258 8259 29863614,
  .shM 4878 4906 29863614,
  .shM 7780 7781 39818152,
  .shM 8571 8572 49772690,
  .shM 4927 5743 9954538,
  .shM 8087 8088 19909076,
  .shM 8732 8733 19909076,
  .shM 1888 1889 9954538,
  .shM 4287 5103 19909076,
  .shM 4407 5223 48403814,
  .shM 6007 6008 3416172,
  .shM 6099 6659 59727228,
  .shM 6659 6737 9954538,
  .shM 6238 6243 39818152,
  .shM 2692 2693 7921936,
  .shM 7963 8183 19909076,
  .shM 7313 7358 141760960,
  .shM 1408 1444 4768278,
  .shM 6903 6939 4065204,
  .shM 8429 8549 19909076,
  .shM 5699 5727 29863614,
  .shM 8044 8072 119454456,
  .shM 1472 1493 9954538,
  .shM 6983 6988 9954538,
  .shM 8477 8478 9954538,
  .shM 2837 2838 9954538,
  .shM 6443 7003 55642821,
  .shM 8492 8493 9954538,
  .shM 198 202 9954538,
  .shM 3029 3033 9954538,
  .shM 848 852 19909076,
  .shM 968 972 29863614,
  .shM 1076 1077 9954538,
  .shM 6568 6572 9954538,
  .shM 5419 5423 59106052,
  .shM 3712 3716 17876474,
  .shM 6181 6741 59727228,
  .shM 3716 3782 2223611,
  .shM 7625 7626 29863614,
  .shM 6298 6302 358667621,
  .shM 7967 8187 29863614,
  .shM 6862 6907 19909076,
  .shM 8232 8397 9954538,
  .shM 5699 5703 16471267,
  .shM 7398 7762 9954538,
  .shM 2802 2806 9954538,
  .shM 7426 7790 9954538,
  .shM 8581 8665 29863614,
  .shM 6991 6992 39818152,
  .shM 8481 8482 196432742,
  .shM 2841 2842 39818152,
  .shM 7003 7007 45688283,
  .shM 8482 8497 176523666,
  .shM 1512 1522 47558551,
  .shM 6447 6457 9954538,
  .shM 8122 8342 19909076,
  .shM 8801 8802 9954538,
  .shM 563 566 9954538,
  .shM 3188 3189 19909076,
  .shM 4293 4294 29863614,
  .shM 4411 4414 9954538,
  .shM 4516 4519 19909076,
  .shM 3640 3641 49772690,
  .shM 6666 7121 61308818,
  .shM 6181 6184 109499918,
  .shM 2579 2645 16351169,
  .shM 6249 6250 9954538,
  .shM 1369 1370 60037111,
  .shM 6302 6305 123851700,
  .shM 7970 8190 9954538,
  .shM 5625 5670 19909076,
  .shM 8012 8015 29863614,
  .shM 3918 3921 91608011,
  .shM 7398 7401 19909076,
  .shM 8436 8556 29863614,
  .shM 5731 5734 11987140,
  .shM 8076 8079 243449100,
  .shM 1479 1500 26739712,
  .shM 6432 6435 9954538,
  .shM 8100 8320 159272608,
  .shM 1500 1515 9954538,
  .shM 6449 6450 19909076,
  .shM 8320 8335 149318070,
  .shM 8760 8795 39818152,
  .shM 6459 6460 53857097,
  .shM 8115 8125 49772690,
  .shM 8767 8770 99545380,
  .shM 2861 4001 9954538,
  .shM 7475 7481 139363532,
  .shM 8630 8636 19909076,
  .shM 8840 8841 49772690,
  .shM 1898 2051 29863614,
  .shM 3325 3327 19909076,
  .shM 5230 5232 9954538,
  .shM 6015 6017 27127715,
  .shM 5426 5428 19909076,
  .shM 1173 1251 9954538,
  .shM 6184 6186 39818152,
  .shM 3785 3787 19909076,
  .shM 6812 7267 9954538,
  .shM 4809 4811 9954538,
  .shM 7322 7686 74079010,
  .shM 1415 1417 7266609,
  .shM 6350 6352 175088693,
  .shM 8015 8017 9954538,
  .shM 4890 4892 19909076,
  .shM 7367 7403 29863614,
  .shM 8438 8558 59727228,
  .shM 5734 5736 2032602
]

private def certR4S5S0C7 : List DualEntry := [
  .shM 7795 8081 25323426,
  .shM 8586 8670 29863614,
  .shM 5736 5757 5930082,
  .shM 7452 7816 358363368,
  .shM 8670 8691 19909076,
  .shM 5770 5772 19909076,
  .shM 7831 8117 19909076,
  .shM 8706 8762 19909076,
  .shM 3997 4966 9954538,
  .shM 7831 7841 298636140,
  .shM 8632 8716 9954538,
  .shM 2861 2863 69681766,
  .shM 7026 7028 29863614,
  .shM 8353 8518 9954538,
  .shM 8831 8833 19909076,
  .shM 6468 6471 39818152,
  .shM 8136 8356 29863614,
  .shM 8781 8816 9954538,
  .shM 1747 2887 13811270,
  .shM 2904 2920 9954538,
  .shM 3088 4057 19420300,
  .shM 3344 4313 9954538,
  .shM 3224 3238 29863614,
  .shM 3358 4327 29863614,
  .shM 2961 2962 19909076,
  .shM 3370 3371 19909076,
  .shM 4340 4445 9954538,
  .shM 2427 3567 9954538,
  .shM 6592 7047 1872707,
  .shM 4352 5168 9954538,
  .shM 2427 2439 9954538,
  .shM 3579 3657 9954538,
  .shM 7059 7137 13859847,
  .shM 5059 5179 9954538,
  .shM 5964 6524 9954538,
  .shM 6055 6615 6121714,
  .shM 4636 4637 19909076,
  .shM 3668 3734 8180171,
  .shM 7148 7214 12601211,
  .shM 3148 4117 9954538,
  .shM 4373 5189 9954538,
  .shM 3590 3600 9954538,
  .shM 6142 6143 9954538,
  .shM 5463 5529 19909076,
  .shM 7588 7874 9954538,
  .shM 6209 6264 18690519,
  .shM 3157 4126 19909076,
  .shM 2369 2378 9954538,
  .shM 2468 2469 9954538,
  .shM 4655 4656 9954538,
  .shM 2547 2613 9954538,
  .shM 7233 7597 29863614,
  .shM 6264 6273 8735981,
  .shM 7938 8158 29863614,
  .shM 5593 5638 9434532,
  .shM 7982 7983 9954538,
  .shM 371 1701 8362788,
  .shM 3293 3301 29108490,
  .shM 4390 5206 9954538,
  .shM 5983 5991 4313056,
  .shM 6642 7097 9954538,
  .shM 4729 4730 9954538,
  .shM 1338 1346 49772690,
  .shM 1346 1391 39818152,
  .shM 6281 6326 39818152,
  .shM 8211 8376 9954538,
  .shM 5646 5682 24718102,
  .shM 7741 8027 9954538,
  .shM 3018 3019 9954538,
  .shM 4276 4277 9954538,
  .shM 2288 2393 2032602,
  .shM 5408 5409 3675195,
  .shM 2561 2562 6584924,
  .shM 6727 7182 19909076,
  .shM 6793 7248 64491068,
  .shM 3822 3823 2032602,
  .shM 7667 7953 15145236,
  .shM 6332 6333 39818152,
  .shM 8173 8218 9954538,
  .shM 4837 4873 19909076,
  .shM 6929 7384 9954538,
  .shM 8419 8539 29863614,
  .shM 5689 5717 9954538,
  .shM 8061 8062 9954538,
  .shM 1714 1885 9913790,
  .shM 4403 5219 9954538,
  .shM 3539 3630 9954538,
  .shM 2490 2568 9954538,
  .shM 7110 7188 19909076,
  .shM 4677 4743 6243537,
  .shM 5613 5614 9954538,
  .shM 7959 8179 69681766,
  .shM 6854 6899 9954538,
  .shM 8224 8389 49772690,
  .shM 6375 6935 9954538,
  .shM 8389 8425 39818152,
  .shM 5695 5723 19909076,
  .shM 8067 8068 19909076,
  .shM 1488 1489 9954538,
  .shM 6403 6424 59727228,
  .shM 8089 8309 9954538,
  .shM 198 199 29863614,
  .shM 1719 1890 6809378,
  .shM 2043 2179 9954538,
  .shM 5903 5904 9954538,
  .shM 6009 6569 9954538,
  .shM 6100 6660 19909076,
  .shM 6178 6738 29863614,
  .shM 4682 4748 6971074,
  .shM 1363 1364 9954538,
  .shM 2738 2739 7921936,
  .shM 1444 1445 19909076,
  .shM 7723 7759 39818152,
  .shM 1472 1473 20990816,
  .shM 6408 6968 103242060,
  .shM 8292 8293 9954538,
  .shM 3943 3964 39818152,
  .shM 6989 7444 9954538,
  .shM 8479 8599 102203398,
  .shM 3964 3979 19909076,
  .shM 7458 7459 169227146,
  .shM 8494 8614 9954538,
  .shM 392 393 9954538,
  .shM 713 717 59727228,
  .shM 2047 2183 19909076,
  .shM 2183 2303 9954538,
  .shM 1074 1078 9954538,
  .shM 6009 6013 19909076
]

private def certR4S5S0C8 : List DualEntry := [
  .shM 5420 5424 19909076,
  .shM 3639 3717 9954538,
  .shM 1247 1313 19909076,
  .shM 6808 7263 9954538,
  .shM 3837 3838 2032602,
  .shM 7318 7682 179181684,
  .shM 3879 3883 19909076,
  .shM 6904 6908 537943297,
  .shM 8233 8398 129408994,
  .shM 6384 6944 9954538,
  .shM 8398 8434 119454456,
  .shM 3943 3947 9954538,
  .shM 7791 8077 29863614,
  .shM 1477 1498 12553084,
  .shM 6412 6433 69681766,
  .shM 8098 8318 19909076,
  .shM 1509 1513 19909076,
  .shM 6433 6448 59727228,
  .shM 8113 8333 19909076,
  .shM 8702 8758 29863614,
  .shM 4961 4962 9360419,
  .shM 7473 7837 69681766,
  .shM 8628 8712 19909076,
  .shM 395 396 9954538,
  .shM 717 720 49772690,
  .shM 3323 3326 9954538,
  .shM 3443 3446 6889144,
  .shM 4520 5336 9954538,
  .shM 5424 5427 9954538,
  .shM 3719 3720 3874195,
  .shM 1250 1316 19909076,
  .shM 6811 7266 9954538,
  .shM 6306 6866 9954538,
  .shM 1413 1416 9954538,
  .shM 6908 6911 527988759,
  .shM 8236 8401 29863614,
  .shM 6384 6387 9954538,
  .shM 8052 8272 9954538,
  .shM 5732 5735 7921936,
  .shM 8079 8080 29863614,
  .shM 1498 1501 9954538,
  .shM 7430 7451 49772690,
  .shM 8585 8606 49772690,
  .shM 4940 4955 40026624,
  .shM 7830 8116 9954538,
  .shM 8746 8761 268772526,
  .shM 4955 4965 19909076,
  .shM 7839 7840 119454456,
  .shM 8631 8715 49772690,
  .shM 2861 2862 31921516,
  .shM 7021 7027 40216397,
  .shM 8516 8517 69681766,
  .shM 8812 8832 9954538,
  .shM 568 569 9954538,
  .shM 3192 4161 19909076,
  .shM 977 978 9954538,
  .shM 4417 5233 19909076,
  .shM 6018 6578 9954538,
  .shM 6107 6109 49772690,
  .shM 4689 4691 19909076,
  .shM 7202 7566 9954538,
  .shM 6251 6253 80902261,
  .shM 1318 1373 14019742,
  .shM 5626 5628 19909076,
  .shM 7687 7973 8688581,
  .shM 3886 3888 21941678,
  .shM 6913 7368 19909076,
  .shM 1453 1454 14019742,
  .shM 6388 6389 59727228,
  .shM 8054 8274 39818152,
  .shM 4893 4921 4065204,
  .shM 7432 7796 9954538,
  .shM 8669 8671 9954538,
  .shM 6998 7453 49772690,
  .shM 8606 8608 39818152,
  .shM 3986 3988 9954538,
  .shM 7013 7468 89590842,
  .shM 8503 8623 19909076,
  .shM 4957 4967 9954538,
  .shM 7841 7842 19909076,
  .shM 8707 8717 49772690,
  .shM 2864 4004 13577498,
  .shM 7027 7029 30261859,
  .shM 8513 8519 9954538,
  .shM 8828 8834 139363532,
  .shM 4973 4976 19909076,
  .shM 7848 7851 119454456,
  .shM 8642 8726 9954538,
  .shM 8847 8851 9954538,
  .shM 4161 4162 9954538,
  .shM 4417 4418 9954538,
  .shM 4522 4523 9954538,
  .shM 2504 2505 8173077,
  .shM 6109 6110 39818152,
  .shM 3645 3723 9954538,
  .shM 7202 7203 19909076,
  .shM 5573 5574 9954538,
  .shM 7633 7919 9954538,
  .shM 6868 6869 308590678,
  .shM 2748 2749 9954538,
  .shM 6309 6354 9954538,
  .shM 8194 8239 19909076,
  .shM 4858 4894 9954538,
  .shM 7733 7769 9954538,
  .shM 1455 1483 19909076,
  .shM 5710 5738 4065204,
  .shM 8055 8083 119454456,
  .shM 1483 1504 9954538,
  .shM 4943 5759 19909076,
  .shM 7818 8104 19909076,
  .shM 8693 8749 9954538,
  .shM 6453 6454 19909076,
  .shM 8119 8339 29863614,
  .shM 8764 8799 9954538,
  .shM 5783 5784 9954538,
  .shM 8119 8129 19909076,
  .shM 8764 8774 9954538,
  .shM 4004 4005 9954538,
  .shM 7484 7485 29863614,
  .shM 8639 8640 29863614,
  .shM 8844 8845 9954538,
  .shM 6472 6473 19909076,
  .shM 8357 8358 19909076,
  .shM 8817 8818 19909076,
  .shM 4009 4978 19909076,
  .shM 7852 7853 9954538,
  .shM 8727 8728 9954538,
  .shM 8852 8853 19909076
]

private def certR4S5S0C9 : List DualEntry := [
  .force 15 1 [(6854, 5)] 189136222,
  .force 165 1 [(6244, 5)] 220265793,
  .force 210 1 [(6233, 5)] 9954538,
  .force 376 2 [(6177, 4)] 62955940,
  .force 264 2 [(7302, 4)] 37219606,
  .force 260 2 [(7313, 4)] 356159227,
  .force 997 3 [(3811, 3)] 287065944,
  .force 597 3 [(6053, 3)] 338037348,
  .force 994 3 [(3814, 3)] 287065944,
  .force 600 3 [(6050, 3)] 287065944,
  .force 720 4 [(6266, 2)] 390259584,
  .force 777 4 [(5930, 2)] 414661075,
  .force 718 4 [(6270, 2)] 159481080,
  .force 1009 4 [(2661, 2)] 510339456,
  .force 883 5 [(6260, 1)] 31896216,
  .force 868 5 [(8785, 1)] 49772690,
  .force 1018 5 [(1360, 1)] 232209443,
  .force 1029 5 [(965, 1)] 433668205,
  .force 200 1 [(6148, 4), (2868, 1)] 3856732,
  .force 809 1 [(4803, 4), (6530, 1)] 9954538,
  .force 115 1 [(5623, 4), (5870, 1)] 9954538,
  .force 81 1 [(5699, 4), (6488, 1)] 14647137,
  .force 375 1 [(6171, 4), (1319, 1)] 3277914,
  .force 229 1 [(6230, 4), (2253, 1)] 11987140,
  .force 93 1 [(5557, 4), (6824, 1)] 9954538,
  .force 209 1 [(5471, 4), (6398, 1)] 11467134,
  .force 125 1 [(6846, 4), (1713, 1)] 9954538,
  .force 109 1 [(6337, 4), (2323, 1)] 19700604,
  .force 112 1 [(5699, 4), (5823, 1)] 7713464,
  .force 198 1 [(5472, 4), (6419, 1)] 15767363,
  .force 819 1 [(4916, 4), (6020, 1)] 9954538,
  .force 45 1 [(7352, 4), (1729, 1)] 9954538,
  .force 186 1 [(5568, 4), (5849, 1)] 29863614,
  .force 229 1 [(5550, 4), (5858, 1)] 19909076,
  .force 197 1 [(5394, 4), (8085, 1)] 1747621,
  .force 165 1 [(5563, 4), (5878, 1)] 5978409,
  .force 112 1 [(5732, 4), (5811, 1)] 24182752,
  .force 184 1 [(5557, 4), (5859, 1)] 2119665,
  .force 80 1 [(5700, 4), (6497, 1)] 9954538,
  .force 220 1 [(5486, 4), (6193, 1)] 2032602,
  .force 250 1 [(6845, 4), (1082, 1)] 9954538,
  .force 19 1 [(7301, 4), (3025, 1)] 2032602,
  .force 125 1 [(6852, 4), (1683, 1)] 9954538,
  .force 208 1 [(5544, 4), (5899, 1)] 2073350,
  .force 145 1 [(5402, 4), (8325, 1)] 7921936,
  .force 204 1 [(6786, 4), (1710, 1)] 48438724,
  .force 111 1 [(5704, 4), (5828, 1)] 9954538,
  .force 199 1 [(6074, 3), (3770, 2)] 9954538,
  .force 59 1 [(7670, 3), (3292, 2)] 15472748,
  .force 4 1 [(7996, 3), (4288, 2)] 31896216,
  .force 136 1 [(6281, 3), (3535, 2)] 19909076,
  .force 60 1 [(4955, 3), (7139, 2)] 6479497,
  .force 452 1 [(6839, 3), (2495, 2)] 10500352,
  .force 192 1 [(7251, 3), (3148, 2)] 10906832,
  .force 65 1 [(4520, 3), (7985, 2)] 9954538,
  .force 202 1 [(6073, 3), (3770, 2)] 1956093,
  .force 13 1 [(6720, 3), (4800, 2)] 5651923,
  .force 11 1 [(6703, 3), (4930, 2)] 29538783,
  .force 449 1 [(6844, 3), (2504, 2)] 11987140,
  .force 441 1 [(7996, 3), (2299, 2)] 7921936,
  .force 143 1 [(6065, 3), (3961, 2)] 29863614,
  .force 197 1 [(6216, 3), (3539, 2)] 9954538,
  .force 221 1 [(4397, 3), (7583, 2)] 17444097,
  .force 175 1 [(4742, 3), (5979, 2)] 9954538,
  .force 57 1 [(6730, 3), (3808, 2)] 9954538,
  .force 194 1 [(4740, 3), (5973, 2)] 19909076,
  .force 203 1 [(4611, 3), (6201, 2)] 29863614,
  .force 148 1 [(6058, 3), (3998, 2)] 9954538,
  .force 189 1 [(6095, 3), (3741, 2)] 15151879,
  .force 81 1 [(7710, 3), (3183, 2)] 15525780,
  .force 202 1 [(6069, 3), (3785, 2)] 19909076,
  .force 62 1 [(4919, 3), (6687, 2)] 9954538,
  .force 120 1 [(4390, 3), (7956, 2)] 6540762,
  .force 13 1 [(7656, 3), (4297, 2)] 29863614,
  .force 50 1 [(6697, 3), (4004, 2)] 14228214,
  .force 77 1 [(4797, 3), (6630, 2)] 21941678,
  .force 213 1 [(6086, 3), (3744, 2)] 9954538,
  .force 13 1 [(6841, 3), (4601, 2)] 9954538,
  .force 195 1 [(4363, 3), (7756, 2)] 9954538,
  .force 182 1 [(4559, 3), (6399, 2)] 14465625,
  .force 218 1 [(6212, 3), (3551, 2)] 9954538,
  .force 13 1 [(5597, 3), (6669, 2)] 29863614,
  .force 159 1 [(4877, 3), (5941, 2)] 21941678,
  .force 136 1 [(4879, 3), (5949, 2)] 9954538,
  .force 67 1 [(4792, 3), (6657, 2)] 9954538,
  .force 441 1 [(7257, 3), (2721, 2)] 5855872,
  .force 170 1 [(6093, 3), (3753, 2)] 19909076,
  .force 456 1 [(6720, 3), (2685, 2)] 2321842,
  .force 89 1 [(7752, 3), (3127, 2)] 7433160,
  .force 454 1 [(6841, 3), (2487, 2)] 15100050,
  .force 69 1 [(4689, 3), (6827, 2)] 19909076,
  .force 63 1 [(4502, 3), (8226, 2)] 9954538,
  .force 456 1 [(6703, 3), (2794, 2)] 19619836,
  .force 66 1 [(4910, 3), (6604, 2)] 13787362,
  .force 74 1 [(4478, 3), (8064, 2)] 10055949,
  .force 60 1 [(4910, 3), (7148, 2)] 52419363,
  .force 47 1 [(6706, 3), (4004, 2)] 29863614,
  .force 565 1 [(6229, 3), (2413, 2)] 3832824,
  .force 457 1 [(6838, 3), (2490, 2)] 19909076,
  .force 140 1 [(6070, 3), (3973, 2)] 21941678,
  .force 170 1 [(4390, 3), (7615, 2)] 8221370,
  .force 132 1 [(6281, 3), (3541, 2)] 7603844,
  .force 312 2 [(5622, 3), (7073, 1)] 9954538,
  .force 408 2 [(5293, 3), (7540, 1)] 9954538,
  .force 351 2 [(5752, 3), (5799, 1)] 39818152,
  .force 473 2 [(7232, 3), (1456, 1)] 11987140,
  .force 821 2 [(3967, 3), (7204, 1)] 9954538,
  .force 381 2 [(6094, 3), (3669, 1)] 9954538,
  .force 473 2 [(7659, 3), (832, 1)] 19909076,
  .force 370 2 [(5401, 3), (6282, 1)] 9954538,
  .force 890 2 [(3712, 3), (5882, 1)] 27831012,
  .force 283 2 [(7295, 3), (3618, 1)] 55870496,
  .force 372 2 [(6070, 3), (3931, 1)] 19909076,
  .force 393 2 [(6789, 3), (2934, 1)] 3814063,
  .force 393 2 [(6163, 3), (3382, 1)] 9954538,
  .force 823 2 [(3967, 3), (7037, 1)] 11987140,
  .force 393 2 [(6723, 3), (2973, 1)] 18127615,
  .force 391 2 [(5408, 3), (6116, 1)] 5707797,
  .force 318 2 [(7994, 3), (2886, 1)] 65825034,
  .force 410 2 [(6699, 3), (3018, 1)] 11987140,
  .force 475 2 [(7299, 3), (1129, 1)] 29863614,
  .force 407 2 [(6701, 3), (3018, 1)] 53629422,
  .force 465 2 [(7388, 3), (1164, 1)] 98801558,
  .force 281 2 [(7240, 3), (3830, 1)] 9954538,
  .force 339 2 [(5752, 3), (5824, 1)] 19909076,
  .force 410 2 [(6139, 3), (3427, 1)] 19909076,
  .force 316 2 [(5537, 3), (7406, 1)] 29863614,
  .force 471 2 [(7231, 3), (1472, 1)] 23023418
]

private def certR4S5S0C10 : List DualEntry := [
  .force 825 2 [(3826, 3), (7123, 1)] 5983436,
  .force 390 2 [(6087, 3), (3656, 1)] 5889334,
  .force 472 2 [(7710, 3), (780, 1)] 29863614,
  .force 360 2 [(6329, 3), (3343, 1)] 31333541,
  .force 397 2 [(5567, 3), (5798, 1)] 9954538,
  .force 358 2 [(5652, 3), (5803, 1)] 13978994,
  .force 338 2 [(5752, 3), (5826, 1)] 19909076,
  .force 471 2 [(7657, 3), (857, 1)] 8055775,
  .force 377 2 [(6099, 3), (3674, 1)] 29863614,
  .force 406 2 [(6064, 3), (3709, 1)] 26006882,
  .force 399 2 [(4636, 2), (5995, 2)] 19909076,
  .force 301 2 [(4501, 2), (7933, 2)] 19909076,
  .force 330 2 [(4668, 2), (6272, 2)] 9954538,
  .force 378 2 [(4192, 2), (8042, 2)] 8653309,
  .force 297 2 [(4890, 2), (7143, 2)] 7937369,
  .force 332 2 [(4272, 2), (7937, 2)] 49772690,
  .force 359 2 [(4868, 2), (5963, 2)] 19909076,
  .force 658 2 [(2377, 2), (7961, 2)] 59727228,
  .force 399 2 [(4274, 2), (7147, 2)] 49772690,
  .force 500 3 [(8070, 2), (4500, 1)] 9954538,
  .force 504 3 [(7650, 2), (4678, 1)] 9954538,
  .force 686 3 [(8070, 2), (700, 1)] 63792432,
  .force 532 3 [(5666, 2), (6116, 1)] 9954538,
  .force 532 3 [(6246, 2), (4762, 1)] 29863614,
  .force 555 3 [(6002, 2), (4908, 1)] 9954538,
  .force 503 3 [(7720, 2), (4624, 1)] 9954538,
  .force 519 3 [(5451, 2), (8546, 1)] 19909076,
  .force 840 3 [(2566, 2), (8289, 1)] 9954538,
  .force 839 3 [(2571, 2), (8647, 1)] 9954538,
  .force 852 3 [(2777, 2), (6391, 1)] 9954538,
  .force 515 3 [(8065, 2), (4150, 1)] 9954538,
  .force 558 3 [(5301, 2), (6295, 1)] 9954538,
  .force 879 3 [(2292, 2), (7419, 1)] 22593740,
  .force 558 3 [(5292, 2), (6376, 1)] 19909076,
  .force 727 4 [(5750, 1), (5894, 1)] 9954538,
  .force 868 4 [(1520, 1), (6227, 1)] 9954538,
  .force 855 4 [(1235, 1), (8310, 1)] 19909076,
  .force 867 4 [(1495, 1), (6398, 1)] 18396480,
  .force 727 4 [(5760, 1), (5890, 1)] 9954538,
  .force 1025 1 [(4686, 4), (5530, 1)] 9954538,
  .force 965 1 [(5546, 4), (1485, 1)] 9954538,
  .force 1408 1 [(4599, 4), (5615, 1)] 4065204,
  .force 1407 1 [(4604, 4), (5634, 1)] 9954538,
  .force 959 1 [(5563, 4), (1383, 1)] 18094247,
  .force 1013 1 [(4682, 4), (5634, 1)] 16925612,
  .force 1013 1 [(5491, 4), (1419, 1)] 9954538,
  .force 1025 1 [(3766, 3), (5329, 2)] 9954538,
  .force 1025 1 [(5405, 3), (2648, 2)] 9954538,
  .force 957 1 [(3886, 3), (5396, 2)] 31896216,
  .force 1000 1 [(5392, 3), (2824, 2)] 9954538,
  .force 968 1 [(5458, 3), (2810, 2)] 9954538,
  .force 1211 1 [(5651, 3), (2299, 2)] 2032602,
  .force 1025 1 [(5549, 3), (2413, 2)] 6121714,
  .force 955 1 [(5662, 3), (2555, 2)] 13324152,
  .force 955 1 [(5534, 3), (2833, 2)] 9954538,
  .force 968 1 [(5475, 3), (2701, 2)] 19909076,
  .force 1316 1 [(5316, 3), (2739, 2)] 2032602,
  .force 958 1 [(3720, 3), (5640, 2)] 4047741,
  .force 1330 2 [(4402, 3), (1441, 1)] 19909076,
  .force 976 2 [(4746, 3), (1345, 1)] 27831012,
  .force 977 2 [(3837, 3), (4562, 1)] 8130408,
  .force 1330 2 [(3433, 3), (4880, 1)] 19909076,
  .force 1107 2 [(3913, 3), (4133, 1)] 9954538,
  .force 976 2 [(4751, 3), (1339, 1)] 9954538,
  .force 975 2 [(4733, 3), (1536, 1)] 19909076,
  .force 977 2 [(3882, 3), (4529, 1)] 9954538,
  .force 979 2 [(4719, 3), (1481, 1)] 5889334,
  .force 972 2 [(2682, 2), (4881, 2)] 11987140,
  .force 974 2 [(2855, 2), (4649, 2)] 24187783,
  .force 1226 2 [(2830, 2), (4257, 2)] 34537433,
  .force 1226 2 [(2774, 2), (4274, 2)] 7713464,
  .force 990 3 [(3771, 2), (1471, 1)] 9954538,
  .force 989 3 [(3934, 2), (1248, 1)] 59727228,
  .force 989 3 [(2841, 2), (3679, 1)] 59727228,
  .force 989 3 [(2801, 2), (3698, 1)] 19772366,
  .force 989 3 [(3940, 2), (1230, 1)] 19909076,
  .force 990 3 [(3763, 2), (1530, 1)] 49772690,
  .force 990 3 [(2841, 2), (3649, 1)] 9954538
]

def certR4S5Shard0 : List DualEntry :=
  (((certR4S5S0C0 ++ certR4S5S0C1) ++ (certR4S5S0C2 ++ (certR4S5S0C3 ++ certR4S5S0C4))) ++ ((certR4S5S0C5 ++ (certR4S5S0C6 ++ certR4S5S0C7)) ++ (certR4S5S0C8 ++ (certR4S5S0C9 ++ certR4S5S0C10))))

private def certR4S5S1C0 : List DualEntry := [
  .shL 21 1 277111406,
  .shL 41 22 63792432,
  .shL 42 23 31896216,
  .shL 24 23 31896216,
  .shL 271 270 458534164,
  .shL 649 632 75779572,
  .shL 254 253 218640932,
  .shL 803 802 21941678,
  .shL 6 5 452209187,
  .shL 445 255 91056068,
  .shL 290 289 31896216,
  .shL 496 480 159481080,
  .shL 511 496 95688648,
  .shL 237 236 31896216,
  .shL 464 274 43883356,
  .shL 805 652 53837894,
  .shL 683 668 65825034,
  .shL 526 512 11987140,
  .shL 47 46 114596137,
  .shL 636 465 11987140,
  .shL 98 97 212886597,
  .shL 323 322 31896216,
  .shL 337 336 129658214,
  .shL 350 337 83742256,
  .shL 1120 1000 31896216,
  .shL 258 257 313072826,
  .shL 637 466 31896216,
  .shL 99 83 28629647,
  .shL 114 113 31896216,
  .shL 128 127 87766712,
  .shL 1108 1107 42083134,
  .shL 865 852 9094004,
  .shL 363 351 31896216,
  .shL 1133 1013 63792432,
  .shL 49 30 191193694,
  .shL 638 467 121695530,
  .shL 808 655 31896216,
  .shL 325 324 31896216,
  .shL 1109 989 167057834,
  .shL 866 713 15869884,
  .shL 725 554 31896216,
  .shL 375 364 6035662,
  .shL 1341 1330 100375028,
  .shL 241 240 40351455,
  .shL 639 638 89799314,
  .shL 101 100 409160432,
  .shL 116 101 122094488,
  .shL 340 326 250783361,
  .shL 1215 1214 103265402,
  .shL 1319 1318 127584864,
  .shL 1135 1123 195650972,
  .shL 1026 1025 54566372,
  .shL 176 166 170499470,
  .shL 1036 1026 31896216,
  .shL 1496 1430 63792432,
  .shL 261 260 142840253,
  .shL 86 85 31896216,
  .shL 312 311 21941678,
  .shL 517 327 31896216,
  .shL 341 340 143107573,
  .shL 544 531 11987140,
  .shL 1229 1124 24319462,
  .shL 727 715 151559144,
  .shL 1332 1320 63792432,
  .shL 1147 1027 31896216,
  .shL 577 387 127584864,
  .shL 1157 1156 36169892,
  .shL 1552 1497 95688648,
  .shL 1046 1037 95688648,
  .shL 1506 1440 127584864,
  .shL 262 52 21941678,
  .shL 87 70 31896216,
  .shL 827 674 6057058,
  .shL 342 328 31896216,
  .shL 1217 1112 31896216,
  .shL 1230 1125 95688648,
  .shL 728 727 127584864,
  .shL 568 567 292508423,
  .shL 1422 1344 159481080,
  .shL 902 892 31896216,
  .shL 1432 1354 63792432,
  .shL 587 578 63792432,
  .shL 1272 1263 63792432,
  .shL 1607 1562 31896216,
  .shL 1055 1047 127584864,
  .shL 1515 1449 127584864,
  .shL 53 34 31896216,
  .shL 298 297 19661224,
  .shL 314 313 31896216,
  .shL 843 842 31896216,
  .shL 704 690 47561349,
  .shL 356 355 31896216,
  .shL 1126 1006 63792432,
  .shL 882 881 31896216,
  .shL 569 558 26453737,
  .shL 1423 1345 22960285,
  .shL 579 569 159481080,
  .shL 1159 1149 555114491,
  .shL 1554 1553 31896216,
  .shL 912 903 95688648,
  .shL 1442 1433 127584864,
  .shL 596 588 31896216,
  .shL 1281 1273 95688648,
  .shL 1616 1571 63792432,
  .shL 927 920 31896216,
  .shL 1457 1450 191377296,
  .shL 1687 1659 31896216,
  .shL 660 659 31896216,
  .shL 829 676 31896216,
  .shL 344 330 126283635,
  .shL 357 344 94387419,
  .shL 559 558 31896216,
  .shL 1413 1335 31896216,
  .shL 589 580 3856732,
  .shL 604 597 287065944,
  .shL 781 775 31896216,
  .shL 55 54 63792432,
  .shL 644 643 45965721,
  .shL 661 644 14069505,
  .shL 830 677 63792432,
  .shL 845 692 31896216,
  .shL 706 692 4379633,
  .shL 548 547 63792432,
  .shL 1324 1233 31896216,
  .shL 1245 1140 31896216,
  .shL 742 731 63792432,
  .shL 400 399 57486154,
  .shL 598 597 19075188
]

private def certR4S5S1C1 : List DualEntry := [
  .shL 605 604 223273512,
  .shL 782 776 95678381,
  .shL 940 935 63792432,
  .shL 474 473 49981162,
  .shL 815 814 31896216,
  .shL 831 830 31896216,
  .shL 982 981 6552698,
  .shL 860 707 129200522,
  .shL 549 536 63792432,
  .shL 1325 1234 31896216,
  .shL 1021 1020 127584864,
  .shL 572 382 31896216,
  .shL 582 392 31896216,
  .shL 915 914 29894789,
  .shL 923 915 159481080,
  .shL 422 416 21405374,
  .shL 217 212 36234265,
  .shL 941 940 31896216,
  .shL 945 792 95688648,
  .shL 663 492 159481080,
  .shL 832 679 63792432,
  .shL 847 832 31896216,
  .shL 861 860 97304306,
  .shL 721 720 325054446,
  .shL 1326 1235 31896216,
  .shL 886 885 159481080,
  .shL 1416 1415 63792432,
  .shL 907 906 287065944,
  .shL 771 763 255169728,
  .shL 778 777 159481080,
  .shL 937 931 63792432,
  .shL 942 937 31896216,
  .shL 946 945 63792432,
  .shL 58 39 31687744,
  .shL 647 476 31896216,
  .shL 817 816 95688648,
  .shL 524 523 95688648,
  .shL 538 537 343150432,
  .shL 1118 998 127584864,
  .shL 722 721 165573366,
  .shL 1236 1235 63792432,
  .shL 887 886 127584864,
  .shL 1417 1416 31896216,
  .shL 584 583 95688648,
  .shL 593 592 31896216,
  .shL 601 600 95688648,
  .shL 779 772 31896216,
  .shL 785 784 63792432,
  .shL 790 619 63792432,
  .shL 794 623 191377296,
  .shL 950 947 127584864,
  .shL 40 20 2032602,
  .shL 287 269 217977271,
  .shL 494 304 191377296,
  .shL 681 510 127584864,
  .shL 525 524 31896216,
  .shL 349 348 95688648,
  .shL 1119 1118 63792432,
  .shL 723 722 127584864,
  .shL 1328 1237 31896216,
  .shL 1024 1023 31896216,
  .shL 385 384 31896216,
  .shL 395 394 31896216,
  .shL 404 194 31896216,
  .shL 602 601 63792432,
  .shL 609 602 31896216,
  .shL 786 780 63792432,
  .shL 944 791 63792432,
  .shL 437 436 159481080,
  .shL 629 627 63792432,
  .shL 801 630 31896216,
  .shM 5915 6475 9954538,
  .shM 5811 5812 29863614,
  .shM 5930 6021 47740088,
  .shM 5942 6033 217602917,
  .shM 6671 7126 41687802,
  .shM 5930 5931 109499918,
  .shM 5826 5838 9954538,
  .shM 6594 6672 59935700,
  .shM 6034 6045 9954538,
  .shM 7138 7502 37191431,
  .shM 5800 5814 252289884,
  .shM 6479 6492 9954538,
  .shM 5944 6504 9954538,
  .shM 6035 6113 19909076,
  .shM 5850 5955 125534668,
  .shM 6673 6684 9954538,
  .shM 6190 6750 19909076,
  .shM 5965 6525 9954538,
  .shM 6056 6134 55852902,
  .shM 6760 7215 29863614,
  .shM 4759 5575 9954538,
  .shM 5801 5815 9954538,
  .shM 5839 5840 17876474,
  .shM 7050 7051 9954538,
  .shM 5850 5851 19909076,
  .shM 4628 4629 29863614,
  .shM 7140 7504 202374194,
  .shM 7206 7570 29863614,
  .shM 6047 6057 159272608,
  .shM 6695 7150 9954538,
  .shM 7206 7216 9954538,
  .shM 2651 3791 47740088,
  .shM 6816 7271 9954538,
  .shM 6057 6066 39818152,
  .shM 6066 6144 29863614,
  .shM 3745 4714 49772690,
  .shM 7523 7589 29863614,
  .shM 3800 4769 19909076,
  .shM 7280 7644 29863614,
  .shM 2705 3845 29863614,
  .shM 7644 7689 19909076,
  .shM 5816 5921 70718606,
  .shM 6025 6585 87558240,
  .shM 6494 6506 9954538,
  .shM 6115 6675 19909076,
  .shM 5957 6517 19909076,
  .shM 6126 6686 57694626,
  .shM 7141 7207 7921936,
  .shM 6608 6618 59727228,
  .shM 3737 4706 38477543,
  .shM 7866 7867 43493347,
  .shM 6256 6257 16260816,
  .shM 4255 5071 34403028,
  .shM 5976 6536 9954538,
  .shM 6627 6705 19909076,
  .shM 5530 5531 19909076,
  .shM 7590 7876 39818152
]

private def certR4S5S1C2 : List DualEntry := [
  .shM 6266 6826 129408994,
  .shM 2661 2706 97512778,
  .shM 6311 6871 19909076,
  .shM 8196 8361 19909076,
  .shM 5976 5984 19909076,
  .shM 7082 7090 9954538,
  .shM 6635 6713 19909076,
  .shM 2614 3754 6203763,
  .shM 7532 7598 9954538,
  .shM 4778 5594 9954538,
  .shM 7931 7939 139363532,
  .shM 3854 4823 19909076,
  .shM 7690 7698 79636304,
  .shM 3890 4859 18022802,
  .shM 7698 7734 69681766,
  .shM 5802 5803 33761094,
  .shM 5934 5935 285419111,
  .shM 5841 5842 19909076,
  .shM 6038 6116 24155817,
  .shM 5957 5958 9954538,
  .shM 6126 6127 9954538,
  .shM 7207 7208 9954538,
  .shM 6618 6619 49772690,
  .shM 6697 7152 19909076,
  .shM 6697 6763 19909076,
  .shM 1322 1323 75779572,
  .shM 6817 6818 19909076,
  .shM 3151 4120 48405969,
  .shM 5871 5872 41642282,
  .shM 7074 7083 9954538,
  .shM 7524 7525 9954538,
  .shM 2661 2662 9954538,
  .shM 6266 6267 99545380,
  .shM 2707 3847 9954538,
  .shM 7282 7327 9954538,
  .shM 4120 4128 19909076,
  .shM 5879 5880 8130408,
  .shM 6068 6076 19909076,
  .shM 6076 6154 9954538,
  .shM 6779 6780 19909076,
  .shM 2669 2670 166503584,
  .shM 6827 6835 19909076,
  .shM 4779 4824 27731703,
  .shM 7654 7699 7921936,
  .shM 3890 3891 9954538,
  .shM 6916 7371 19909076,
  .shM 8406 8526 29863614,
  .shM 3422 4391 29863614,
  .shM 5887 5992 9954538,
  .shM 5396 5403 3473697,
  .shM 6083 6161 9954538,
  .shM 4665 4731 9954538,
  .shM 3817 4786 9954538,
  .shM 1385 1392 49772690,
  .shM 6327 6887 25757662,
  .shM 8167 8212 9954538,
  .shM 5647 5683 8696352,
  .shM 8021 8028 29863614,
  .shM 3926 4895 3557907,
  .shM 8561 8645 8338880,
  .shM 5818 5831 19909076,
  .shM 5831 5843 9954538,
  .shM 6599 7054 6097806,
  .shM 7132 7496 9954538,
  .shM 4632 5448 9954538,
  .shM 4632 4698 9954538,
  .shM 7573 7859 9954538,
  .shM 4641 4642 14711735,
  .shM 7153 7517 19909076,
  .shM 7868 7869 9954538,
  .shM 4763 5579 9954538,
  .shM 7638 7924 9954538,
  .shM 4257 4377 9954538,
  .shM 4482 4573 35144333,
  .shM 6147 6707 125859586,
  .shM 6147 6213 119355604,
  .shM 1332 1333 79636304,
  .shM 6773 6828 49673838,
  .shM 2707 2708 37785550,
  .shM 6828 6873 19810224,
  .shM 7977 7978 19909076,
  .shM 5880 5881 19909076,
  .shM 4573 4581 9954538,
  .shM 6077 6155 19909076,
  .shM 4717 4725 29863614,
  .shM 7236 7600 19909076,
  .shM 6276 6836 108306724,
  .shM 2671 2716 66958204,
  .shM 6836 6881 29863614,
  .shM 8206 8371 109499918,
  .shM 5641 5677 27855882,
  .shM 7736 8022 39818152,
  .shM 3167 4136 19909076,
  .shM 5881 5888 9954538,
  .shM 4497 4588 13428235,
  .shM 6644 7099 9954538,
  .shM 7177 7541 12378901,
  .shM 6788 7243 10134934,
  .shM 3811 3818 137747874,
  .shM 7655 7662 19909076,
  .shM 3818 3863 29863614,
  .shM 7298 7343 19909076,
  .shM 1428 1429 19909076,
  .shM 6364 6924 29863614,
  .shM 8533 8534 9954538,
  .shM 6364 6392 29863614,
  .shM 8249 8277 29863614,
  .shM 4136 4142 9954538,
  .shM 3528 3534 9954538,
  .shM 4503 4594 9954538,
  .shM 4666 4672 19909076,
  .shM 7541 7547 9954538,
  .shM 6234 6794 9954538,
  .shM 2678 2684 29863614,
  .shM 6289 6849 39818152,
  .shM 1354 1399 9954538,
  .shM 6289 6334 9954538,
  .shM 7999 8219 9954538,
  .shM 3905 4874 9954538,
  .shM 7743 7749 9954538,
  .shM 1457 1463 39818152,
  .shM 6958 7413 9954538,
  .shM 8540 8568 19909076,
  .shM 6419 6979 19909076,
  .shM 8568 8589 9954538,
  .shM 5832 5937 17463770,
  .shM 5832 5844 10575714,
  .shM 3653 4622 74879107
]

private def certR4S5S1C3 : List DualEntry := [
  .shM 5844 5855 9954538,
  .shM 6610 6611 19909076,
  .shM 7143 7144 9954538,
  .shM 6754 6755 9954538,
  .shM 7075 7076 9954538,
  .shM 7517 7518 9954538,
  .shM 7584 7870 29863614,
  .shM 6820 7275 19909076,
  .shM 6538 6539 82542174,
  .shM 6070 6148 23974280,
  .shM 6708 6774 9954538,
  .shM 4772 4773 9954538,
  .shM 7934 8154 22494622,
  .shM 3804 3849 2032602,
  .shM 7284 7329 9954538,
  .shM 4490 4491 4009023,
  .shM 6077 6078 83909980,
  .shM 6708 6716 11987140,
  .shM 7593 7601 40128035,
  .shM 4780 4781 9954538,
  .shM 8161 8162 39818152,
  .shM 5597 5642 19909076,
  .shM 7701 7987 9954538,
  .shM 3857 3893 19909076,
  .shM 6918 7373 9954538,
  .shM 8408 8528 19909076,
  .shM 3304 3424 9954538,
  .shM 6084 6085 39818152,
  .shM 7171 7178 19909076,
  .shM 1342 1349 158628493,
  .shM 7663 7949 9954538,
  .shM 6329 6889 33677677,
  .shM 2753 2760 17185514,
  .shM 6889 6925 29863614,
  .shM 8408 8415 39818152,
  .shM 5685 5713 19909076,
  .shM 8030 8058 9954538,
  .shM 1881 3021 28529648,
  .shM 4279 4399 9954538,
  .shM 6554 6560 9954538,
  .shM 2486 2564 29863614,
  .shM 6723 6729 9954538,
  .shM 6789 6795 9954538,
  .shM 6284 6290 29863614,
  .shM 8169 8175 9954538,
  .shM 5610 5655 9954538,
  .shM 7344 7350 140148197,
  .shM 1400 1436 19909076,
  .shM 6371 6931 19909076,
  .shM 8421 8541 19909076,
  .shM 7386 7414 99545380,
  .shM 3934 3955 39818152,
  .shM 7778 7799 9954538,
  .shM 8653 8674 19909076,
  .shM 1715 1886 9954538,
  .shM 2039 2175 39818152,
  .shM 5100 5220 9954538,
  .shM 5900 6005 105353946,
  .shM 4509 4600 9954538,
  .shM 1239 2569 9954538,
  .shM 7111 7189 29863614,
  .shM 4739 4744 9954538,
  .shM 7553 7619 9954538,
  .shM 2690 2735 29863614,
  .shM 7310 7355 9954538,
  .shM 8385 8390 9954538,
  .shM 7750 7755 9954538,
  .shM 2771 2799 9954538,
  .shM 7419 7783 12639202,
  .shM 3955 3960 9954538,
  .shM 8470 8475 9954538,
  .shM 8090 8105 9954538,
  .shM 5806 5820 69681766,
  .shM 5348 5349 9954538,
  .shM 5938 5950 29863614,
  .shM 6601 6679 9954538,
  .shM 6052 6612 29863614,
  .shM 4634 4700 19909076,
  .shM 7145 7211 17876474,
  .shM 5970 5971 5889334,
  .shM 3674 3675 9954538,
  .shM 7155 7519 9954538,
  .shM 7585 7871 9954538,
  .shM 4765 5581 9954538,
  .shM 7925 7926 9954538,
  .shM 6539 6540 42724022,
  .shM 7164 7528 59727228,
  .shM 7528 7594 39818152,
  .shM 5589 5590 2776424,
  .shM 1335 1380 9954538,
  .shM 6270 6315 9954538,
  .shM 7980 8200 118153227,
  .shM 6540 6548 9954538,
  .shM 6639 7094 29863614,
  .shM 6717 7172 19909076,
  .shM 7238 7602 19909076,
  .shM 4782 5598 9954538,
  .shM 2710 2718 29863614,
  .shM 6838 6883 9954538,
  .shM 8365 8373 98244151,
  .shM 5643 5679 7804962,
  .shM 7738 8024 19909076,
  .shM 4137 4138 9954538,
  .shM 4394 5210 9954538,
  .shM 5308 5315 9954538,
  .shM 6085 6086 9954538,
  .shM 5483 5484 9954538,
  .shM 4727 4734 9954538,
  .shM 7609 7895 29863614,
  .shM 5604 5605 6121714,
  .shM 2718 2725 9954538,
  .shM 6330 6890 23974280,
  .shM 8170 8215 119454456,
  .shM 6330 6366 19909076,
  .shM 8409 8416 78335075,
  .shM 5713 5714 9954538,
  .shM 8031 8059 19909076,
  .shM 3021 3022 18575110,
  .shM 4280 5096 19909076,
  .shM 5895 5896 9954538,
  .shM 6001 6561 9954538,
  .shM 5412 5490 9860436,
  .shM 5550 5556 9954538,
  .shM 1350 1356 19909076,
  .shM 7305 7306 1081740,
  .shM 3826 3871 9954538,
  .shM 7345 7351 32935681,
  .shM 2731 2767 9954538
]

private def certR4S5S1C4 : List DualEntry := [
  .shM 8257 8422 9954538,
  .shM 6954 6960 19909076,
  .shM 8285 8450 9954538,
  .shM 4904 4925 9954538,
  .shM 7436 7800 69681766,
  .shM 8591 8675 19909076,
  .shM 386 557 9954538,
  .shM 4148 4149 11987140,
  .shM 965 966 228954374,
  .shM 966 1071 19909076,
  .shM 2492 3632 19909076,
  .shM 2492 2570 117520706,
  .shM 1240 1306 7973765,
  .shM 6236 6241 9954538,
  .shM 1360 1361 152573139,
  .shM 2691 2736 59727228,
  .shM 7351 7356 13811270,
  .shM 2772 3912 19909076,
  .shM 8257 8262 24240628,
  .shM 6377 6405 11961128,
  .shM 8427 8455 259070499,
  .shM 7440 7441 8556361,
  .shM 8735 8736 19909076,
  .shM 5746 5761 37741973,
  .shM 7805 7820 19909076,
  .shM 8680 8695 9954538,
  .shM 390 1720 9954538,
  .shM 1891 2044 159272608,
  .shM 2180 3320 19909076,
  .shM 4409 5225 9954538,
  .shM 5326 5330 18293418,
  .shM 2496 3636 9954538,
  .shM 6661 7116 9954538,
  .shM 4683 5499 19909076,
  .shM 7194 7558 29863614,
  .shM 5499 5565 9954538,
  .shM 7624 7910 9954538,
  .shM 5616 5620 9954538,
  .shM 7961 7965 19909076,
  .shM 4845 4849 9954538,
  .shM 7720 7724 9954538,
  .shM 2772 2776 9954538,
  .shM 6905 6941 9954538,
  .shM 8427 8431 9954538,
  .shM 3940 3944 17876474,
  .shM 6965 6969 19909076,
  .shM 8455 8459 239161423,
  .shM 4913 4934 19909076,
  .shM 8091 8095 302825179,
  .shM 8736 8740 9954538,
  .shM 5761 5765 17832897,
  .shM 8095 8110 39818152,
  .shM 8751 8755 19909076,
  .shM 5765 5775 7878359,
  .shM 8110 8120 9954538,
  .shM 8755 8765 9954538,
  .shM 4430 5246 9954538,
  .shM 5939 6499 9954538,
  .shM 4230 5046 18084946,
  .shM 6601 6602 9954538,
  .shM 7135 7499 9954538,
  .shM 6511 6522 9954538,
  .shM 6131 6691 9954538,
  .shM 6131 6197 148901126,
  .shM 4115 4251 9954538,
  .shM 6613 6623 39818152,
  .shM 6701 7156 39818152,
  .shM 7156 7222 19909076,
  .shM 2657 3797 22633671,
  .shM 6767 6822 11570196,
  .shM 4115 4124 9954538,
  .shM 6063 6072 9954538,
  .shM 6149 6150 39818152,
  .shM 6710 6776 9954538,
  .shM 2665 2666 41419478,
  .shM 6830 6831 79636304,
  .shM 2711 3851 37344990,
  .shM 7286 7331 9954538,
  .shM 5203 5204 9954538,
  .shM 5399 5400 9954538,
  .shM 7095 7173 17876474,
  .shM 7239 7603 19909076,
  .shM 6278 6279 2138559,
  .shM 1344 1389 29863614,
  .shM 6279 6324 179181684,
  .shM 7989 8209 119454456,
  .shM 3895 4864 9954538,
  .shM 7703 7739 81460434,
  .shM 186 376 9954538,
  .shM 4274 4275 9954538,
  .shM 5995 5996 9954538,
  .shM 6087 6647 9954538,
  .shM 6165 6725 2817267,
  .shM 7609 7610 9954538,
  .shM 3821 4790 9954538,
  .shM 8170 8171 29863614,
  .shM 5606 5651 27831012,
  .shM 1425 1432 9954538,
  .shM 6891 6927 49772690,
  .shM 8416 8417 9954538,
  .shM 5687 5715 9954538,
  .shM 7774 8060 9954538,
  .shM 3022 3023 8620572,
  .shM 3311 3312 19909076,
  .shM 5896 5897 9954538,
  .shM 6556 6562 9954538,
  .shM 7102 7108 9954538,
  .shM 6731 7186 37862059,
  .shM 7896 7902 9954538,
  .shM 7671 7957 9954538,
  .shM 7716 8002 9954538,
  .shM 5657 5693 29863614,
  .shM 1460 1466 19909076,
  .shM 7416 7780 69681766,
  .shM 8570 8571 59985463,
  .shM 3956 3957 9954538,
  .shM 6961 6982 29863614,
  .shM 8451 8472 19909076,
  .shM 197 387 96400220,
  .shM 2041 3181 9954538,
  .shM 966 967 169227146,
  .shM 967 1072 59727228,
  .shM 6007 6567 29863614,
  .shM 6098 6658 109499918,
  .shM 6736 7191 9954538,
  .shM 7257 7621 29863614,
  .shM 7257 7312 9954538,
  .shM 3832 3877 19909076
]

private def certR4S5S1C5 : List DualEntry := [
  .shM 7352 7357 89590842,
  .shM 1407 1443 3255069,
  .shM 7357 7393 9954538,
  .shM 8543 8548 9954538,
  .shM 7785 8071 40103133,
  .shM 8659 8660 29863614,
  .shM 6426 6427 9954538,
  .shM 8092 8312 9954538,
  .shM 1506 1507 119662928,
  .shM 6441 6442 125324587,
  .shM 8107 8327 19909076,
  .shM 8752 8787 49772690,
  .shM 1888 1892 279560952,
  .shM 3185 4154 39818152,
  .shM 4290 5106 9954538,
  .shM 5222 5226 5642552,
  .shM 4511 4515 9954538,
  .shM 2493 2497 19909076,
  .shM 6571 6662 19909076,
  .shM 4680 4684 9954538,
  .shM 7558 7559 19909076,
  .shM 6802 6806 29863614,
  .shM 3832 3836 173911390,
  .shM 6246 6301 19909076,
  .shM 7966 8186 73955442,
  .shM 6342 6346 69681766,
  .shM 8186 8231 24182752,
  .shM 4882 4886 19909076,
  .shM 7757 7761 18339992,
  .shM 8396 8432 9954538,
  .shM 4910 4914 19909076,
  .shM 7761 7789 19909076,
  .shM 8660 8664 9954538,
  .shM 6430 6431 99545380,
  .shM 8096 8316 53961729,
  .shM 8481 8601 398181520,
  .shM 3966 3981 9954538,
  .shM 7460 7461 29863614,
  .shM 8496 8616 9954538,
  .shM 2841 2851 29863614,
  .shM 6456 7016 9954538,
  .shM 8341 8506 19909076,
  .shM 8801 8821 79636304,
  .shM 565 1895 9954538,
  .shM 4154 4157 9954538,
  .shM 4293 5109 29863614,
  .shM 5109 5229 9954538,
  .shM 6011 6014 9954538,
  .shM 3640 4609 19909076,
  .shM 2575 2578 9954538,
  .shM 6740 6743 9954538,
  .shM 4750 4753 9954538,
  .shM 7264 7628 29863614,
  .shM 4808 5624 19909076,
  .shM 7914 7969 9954538,
  .shM 5624 5669 9954538,
  .shM 7728 8014 69681766,
  .shM 4886 4889 9954538,
  .shM 7761 7764 9954538,
  .shM 1450 1478 6121714,
  .shM 6410 6413 262902395,
  .shM 8270 8298 19909076,
  .shM 2826 2829 67433653,
  .shM 6413 6434 213129705,
  .shM 8298 8319 9954538,
  .shM 1511 1514 9954538,
  .shM 6434 6449 103629787,
  .shM 8331 8334 99545380,
  .shM 8759 8794 109499918,
  .shM 5769 5779 9954538,
  .shM 7838 8124 19909076,
  .shM 8713 8769 9954538,
  .shM 4000 4969 49772690,
  .shM 7838 7844 9954538,
  .shM 8635 8719 19909076,
  .shM 1557 1575 20859938,
  .shM 3056 4025 9954538,
  .shM 3087 4056 19909076,
  .shM 5008 5022 9954538,
  .shM 5822 5927 9954538,
  .shM 2110 2230 9954538,
  .shM 5940 6500 49772690,
  .shM 6030 6031 9954538,
  .shM 5035 5047 9954538,
  .shM 2347 3487 9954538,
  .shM 2438 3578 34783083,
  .shM 7046 7058 30270291,
  .shM 7058 7136 20315753,
  .shM 4242 5058 29863614,
  .shM 5272 5283 9954538,
  .shM 6054 6614 9954538,
  .shM 6132 6692 9954538,
  .shM 5452 5518 19909076,
  .shM 7862 7863 9954538,
  .shM 4242 4252 67437799,
  .shM 4467 4477 19909076,
  .shM 7069 7079 9954538,
  .shM 7511 7521 9954538,
  .shM 6768 7223 9954538,
  .shM 7642 7928 19909076,
  .shM 4261 4381 29863614,
  .shM 5982 6542 19909076,
  .shM 6711 7166 39818152,
  .shM 7232 7596 11987140,
  .shM 3806 3807 9954538,
  .shM 7287 7651 9954538,
  .shM 3852 4821 7481376,
  .shM 6877 7332 19909076,
  .shM 180 370 19909076,
  .shM 5197 5205 9954538,
  .shM 5302 5310 9954538,
  .shM 3608 3616 10272630,
  .shM 3686 3694 9954538,
  .shM 7174 7538 19909076,
  .shM 7604 7890 9954538,
  .shM 7945 8165 9954538,
  .shM 4829 5645 9954538,
  .shM 7704 7990 89590842,
  .shM 5680 5681 9954538,
  .shM 7739 7740 11778668,
  .shM 180 187 19909076,
  .shM 3171 3307 19909076,
  .shM 5997 6557 19909076,
  .shM 1153 1231 9954538,
  .shM 2561 2627 41363636,
  .shM 7604 7611 29863614,
  .shM 7659 7666 48306032,
  .shM 3822 3867 19909076
]

private def certR4S5S1C6 : List DualEntry := [
  .shM 7340 7347 19909076,
  .shM 8381 8382 19909076,
  .shM 6892 6928 166310259,
  .shM 8411 8418 29863614,
  .shM 6395 6396 79636304,
  .shM 8061 8281 86673955,
  .shM 3171 3177 13351657,
  .shM 4276 4282 19909076,
  .shM 4501 4507 9954538,
  .shM 3628 3629 14983338,
  .shM 2566 2567 9954538,
  .shM 6731 6732 9954538,
  .shM 6797 6798 49772690,
  .shM 1357 1358 15199757,
  .shM 7671 7672 9954538,
  .shM 3872 3873 9954538,
  .shM 7352 7353 9954538,
  .shM 8223 8388 29863614,
  .shM 6933 6934 39818152,
  .shM 8388 8424 19909076,
  .shM 5694 5722 9954538,
  .shM 7781 8067 29863614,
  .shM 8572 8656 9954538,
  .shM 6402 6423 39818152,
  .shM 8088 8308 9954538,
  .shM 197 198 59727228,
  .shM 2041 2042 19909076,
  .shM 967 968 69681766,
  .shM 5902 5903 11987140,
  .shM 6567 6568 19909076,
  .shM 6659 7114 39818152,
  .shM 7114 7192 19909076,
  .shM 6798 6803 39818152,
  .shM 5613 5618 30072086,
  .shM 1363 1408 14722816,
  .shM 7677 7722 19909076,
  .shM 1443 1444 5186260,
  .shM 7358 7394 72079194,
  .shM 2774 2802 27622540,
  .shM 6402 6407 19909076,
  .shM 8072 8292 29863614,
  .shM 3942 3963 9954538,
  .shM 7422 7443 647044970,
  .shM 8593 8598 29863614,
  .shM 3977 3978 9954538,
  .shM 7443 7458 637090432,
  .shM 8598 8613 19909076,
  .shM 391 392 99545380,
  .shM 563 716 9954538,
  .shM 2181 2182 29863614,
  .shM 2182 2302 19909076,
  .shM 2406 2407 59727228,
  .shM 1164 1168 19909076,
  .shM 6103 6663 9954538,
  .shM 4607 4685 9954538,
  .shM 6741 7196 39818152,
  .shM 5563 5567 14118118,
  .shM 7626 7912 19909076,
  .shM 6302 6862 29863614,
  .shM 1411 1412 39818152,
  .shM 7358 7362 59727228,
  .shM 1412 1448 9954538,
  .shM 5702 5703 8955978,
  .shM 8044 8048 701357848,
  .shM 4887 4915 19909076,
  .shM 8048 8076 273312714,
  .shM 1496 1497 13078440,
  .shM 7426 7447 408136058,
  .shM 8482 8602 9954538,
  .shM 3967 3982 69087647,
  .shM 7458 7462 457908748,
  .shM 8497 8617 166569128,
  .shM 2842 2852 19909076,
  .shM 7007 7017 25779207,
  .shM 8342 8507 9954538,
  .shM 8821 8822 69681766,
  .shM 1893 1896 140197420,
  .shM 3189 4158 9954538,
  .shM 5109 5110 9954538,
  .shM 5227 5230 19909076,
  .shM 5332 5335 17463770,
  .shM 4607 4610 59727228,
  .shM 1248 1249 49772690,
  .shM 6184 6744 59727228,
  .shM 2644 2645 3557907,
  .shM 6744 6810 9954538,
  .shM 2699 2700 38202494,
  .shM 6305 6865 103942624,
  .shM 1370 1415 50082573,
  .shM 6347 6350 185043231,
  .shM 8015 8235 9954538,
  .shM 3921 4890 21926245,
  .shM 7401 7765 9954538,
  .shM 1451 1479 46648788,
  .shM 6386 6414 9954538,
  .shM 8271 8299 248863450,
  .shM 1497 1500 3123902,
  .shM 6992 6995 29863614,
  .shM 8464 8485 218999836,
  .shM 2830 2845 39818152,
  .shM 7007 7010 9954538,
  .shM 8335 8500 139363532,
  .shM 1522 1525 39818152,
  .shM 6460 7020 33948021,
  .shM 8344 8345 59727228,
  .shM 8795 8805 29863614,
  .shM 4969 4970 29863614,
  .shM 7481 7845 119454456,
  .shM 8714 8720 69681766,
  .shM 395 397 49772690,
  .shM 3038 3191 19909076,
  .shM 4294 4296 19909076,
  .shM 2410 2412 29863614,
  .shM 6017 6577 9954538,
  .shM 6017 6108 7218639,
  .shM 2503 2581 9954538,
  .shM 6668 6746 9954538,
  .shM 3787 4756 9954538,
  .shM 7565 7631 75239060,
  .shM 5625 5627 9954538,
  .shM 7686 7972 64124472,
  .shM 2745 2747 19909076,
  .shM 6352 6912 34465183,
  .shM 8192 8237 99545380,
  .shM 5706 5708 23806556,
  .shM 7403 7767 9954538,
  .shM 2809 2811 9954538,
  .shM 6388 6416 99545380
]

private def certR4S5S1C7 : List DualEntry := [
  .shM 8079 8081 34403802,
  .shM 1500 1502 9954538,
  .shM 5755 5757 4024456,
  .shM 7816 8102 19909076,
  .shM 8691 8747 9954538,
  .shM 6437 6452 79636304,
  .shM 8117 8337 9954538,
  .shM 8762 8797 9954538,
  .shM 5772 5782 9954538,
  .shM 8125 8127 39818152,
  .shM 8770 8772 19909076,
  .shM 2863 4003 29863614,
  .shM 7481 7483 9954538,
  .shM 8636 8638 9954538,
  .shM 8841 8843 29863614,
  .shM 7028 7031 19909076,
  .shM 8356 8521 19909076,
  .shM 8833 8836 9954538,
  .shM 2886 2887 26006882,
  .shM 3073 4042 29863614,
  .shM 4192 4193 19909076,
  .shM 5128 5129 9954538,
  .shM 3238 4207 19909076,
  .shM 4327 5143 9954538,
  .shM 3115 4084 9954538,
  .shM 4340 5156 29863614,
  .shM 5156 5261 19909076,
  .shM 4535 4536 9954538,
  .shM 2962 2974 9954538,
  .shM 5847 5848 9954538,
  .shM 3488 3579 9954538,
  .shM 4548 4626 19909076,
  .shM 7137 7501 3905309,
  .shM 2348 2359 9954538,
  .shM 2449 2450 9954538,
  .shM 6604 6615 3832824,
  .shM 5375 5453 9954538,
  .shM 4637 4703 9954538,
  .shM 7512 7578 19909076,
  .shM 3283 3284 19909076,
  .shM 4373 4478 9853127,
  .shM 6065 6625 19909076,
  .shM 6703 7158 19909076,
  .shM 6199 6209 1557867,
  .shM 1328 1329 9954538,
  .shM 7224 7279 9954538,
  .shM 3293 3413 9954538,
  .shM 4382 4487 29863614,
  .shM 6625 6634 9954538,
  .shM 5471 5472 5654309,
  .shM 3753 4722 9954538,
  .shM 7597 7883 19909076,
  .shM 6778 6833 29863614,
  .shM 1383 2713 8139709,
  .shM 6273 6318 9954538,
  .shM 8158 8203 19909076,
  .shM 371 542 9954538,
  .shM 4269 4270 9954538,
  .shM 5885 5886 9954538,
  .shM 5991 6551 9954538,
  .shM 6160 6720 1980773,
  .shM 6218 6226 9954538,
  .shM 2668 2676 2032602,
  .shM 2676 2721 11987140,
  .shM 6841 6886 9954538,
  .shM 1391 1427 29863614,
  .shM 6326 6362 29863614,
  .shM 8246 8247 29863614,
  .shM 3172 4141 9954538,
  .shM 5092 5093 9954538,
  .shM 3532 3533 9954538,
  .shM 6089 6649 19909076,
  .shM 4670 4671 9954538,
  .shM 7182 7546 9954538,
  .shM 7248 7612 54536530,
  .shM 6281 6288 9954538,
  .shM 7898 7953 14718378,
  .shM 6848 6893 29863614,
  .shM 8382 8383 9954538,
  .shM 5682 5689 14763564,
  .shM 7741 7748 29863614,
  .shM 1434 1462 9954538,
  .shM 6369 6397 19909076,
  .shM 8281 8282 19909076,
  .shM 3024 3025 7921936,
  .shM 4403 4508 8023347,
  .shM 4599 5415 11874037,
  .shM 3708 4677 833888,
  .shM 7188 7552 9954538,
  .shM 6239 6799 19909076,
  .shM 6239 6294 65357658,
  .shM 1403 1404 5245219,
  .shM 7309 7354 19909076,
  .shM 1439 1440 9954538,
  .shM 7354 7390 9954538,
  .shM 8425 8545 9954538,
  .shM 6375 6403 202787440,
  .shM 8068 8288 9954538,
  .shM 2798 2819 9954538,
  .shM 6424 6984 49772690,
  .shM 8453 8474 9954538,
  .shM 199 389 9954538,
  .shM 1890 3030 9954538,
  .shM 3318 3319 29863614,
  .shM 1073 1074 19909076,
  .shM 1164 1165 49772690,
  .shM 6660 7115 9954538,
  .shM 6738 7193 19909076,
  .shM 6244 6804 69681766,
  .shM 6859 7314 317279259,
  .shM 7359 7723 129408994,
  .shM 2774 2775 19909076,
  .shM 8044 8045 19909076,
  .shM 2802 2803 19909076,
  .shM 6967 6968 6257858,
  .shM 8430 8458 9954538,
  .shM 4912 4933 19909076,
  .shM 7787 7808 142021550,
  .shM 8599 8683 49772690,
  .shM 4933 4948 9954538,
  .shM 7459 7823 9954538,
  .shM 8683 8698 9954538,
  .shM 1719 1723 19909076,
  .shM 2046 2047 29863614,
  .shM 3319 3323 19909076,
  .shM 3439 3443 16843682,
  .shM 2407 2408 19909076,
  .shM 6013 6573 9954538
]

private def certR4S5S1C8 : List DualEntry := [
  .shM 6104 6664 29863614,
  .shM 6104 6182 9954538,
  .shM 2639 2643 29863614,
  .shM 7623 7627 29863614,
  .shM 4803 4807 9073146,
  .shM 7682 7968 169227146,
  .shM 3883 4852 9954538,
  .shM 7359 7363 189136222,
  .shM 1445 1449 9954538,
  .shM 7363 7399 69681766,
  .shM 8434 8554 109499918,
  .shM 6384 6412 258419743,
  .shM 8077 8297 19909076,
  .shM 1494 1498 7355992,
  .shM 6972 6993 59727228,
  .shM 8318 8483 9954538,
  .shM 2842 2843 9954538,
  .shM 6448 7008 19909076,
  .shM 8333 8498 9954538,
  .shM 8758 8793 19909076,
  .shM 5768 5778 39818152,
  .shM 7837 8123 59727228,
  .shM 8712 8768 9954538,
  .shM 1723 1726 9954538,
  .shM 2049 2050 19909076,
  .shM 4159 4295 19909076,
  .shM 4415 5231 9954538,
  .shM 6016 6576 9954538,
  .shM 6107 6667 89615712,
  .shM 6107 6185 19909076,
  .shM 2645 2646 9954538,
  .shM 7627 7630 19909076,
  .shM 7318 7321 88324885,
  .shM 2701 2746 9954538,
  .shM 6911 7366 9954538,
  .shM 1451 1452 9954538,
  .shM 6911 6947 508079683,
  .shM 8401 8437 19909076,
  .shM 6412 6415 178783439,
  .shM 8080 8300 19909076,
  .shM 2830 2831 19909076,
  .shM 7451 7815 39818152,
  .shM 8689 8690 79636304,
  .shM 6450 6451 9954538,
  .shM 8321 8336 9954538,
  .shM 8761 8796 258817988,
  .shM 5778 5781 29863614,
  .shM 7840 8126 109499918,
  .shM 8715 8771 39818152,
  .shM 2862 4002 21966978,
  .shM 7476 7482 9954538,
  .shM 8517 8637 59727228,
  .shM 8841 8842 9954538,
  .shM 1897 1899 59727228,
  .shM 857 858 8055775,
  .shM 2188 2308 9954538,
  .shM 5911 5913 9954538,
  .shM 1173 1174 19909076,
  .shM 6667 6669 39843022,
  .shM 4691 5507 9954538,
  .shM 1317 1318 23974280,
  .shM 6253 6813 70947723,
  .shM 1372 1373 5889334,
  .shM 6306 6308 348408830,
  .shM 7918 7973 1265957,
  .shM 4855 4857 37785550,
  .shM 7687 7732 9954538,
  .shM 2782 2784 19909076,
  .shM 6947 6949 248863450,
  .shM 8274 8439 29863614,
  .shM 5709 5737 9954538,
  .shM 8081 8082 9954538,
  .shM 3952 3973 15843872,
  .shM 7453 7817 39818152,
  .shM 8608 8692 29863614,
  .shM 4955 4957 49772690,
  .shM 7468 7832 79636304,
  .shM 8705 8707 59727228,
  .shM 5781 5783 19909076,
  .shM 7842 8128 9954538,
  .shM 8717 8773 39818152,
  .shM 4002 4004 12012440,
  .shM 7478 7484 49772690,
  .shM 8637 8639 39818152,
  .shM 8834 8844 89590842,
  .shM 4976 5792 9954538,
  .shM 7851 8137 109499918,
  .shM 8781 8782 29863614,
  .shM 570 1900 4631148,
  .shM 2188 2189 9954538,
  .shM 5233 5234 9954538,
  .shM 5338 5339 9954538,
  .shM 3644 3645 19909076,
  .shM 6669 6670 19909076,
  .shM 4614 4692 19909076,
  .shM 7203 7567 9954538,
  .shM 6188 6254 19909076,
  .shM 3843 3844 9954538,
  .shM 6869 7324 288681602,
  .shM 3888 3889 11987140,
  .shM 6869 6914 9954538,
  .shM 8239 8404 9954538,
  .shM 5709 5710 14019742,
  .shM 8019 8055 199090760,
  .shM 2812 2813 9954538,
  .shM 6390 6418 9954538,
  .shM 8083 8303 109499918,
  .shM 2833 2834 9954538,
  .shM 6438 6439 9954538,
  .shM 8104 8324 9954538,
  .shM 2848 2849 9954538,
  .shM 6999 7014 69681766,
  .shM 8339 8504 19909076,
  .shM 1528 1529 9954538,
  .shM 6454 6464 9954538,
  .shM 8129 8349 9954538,
  .shM 8808 8809 9954538,
  .shM 4973 4974 39818152,
  .shM 7848 7849 59727228,
  .shM 8723 8724 29863614,
  .shM 2865 2868 6097806,
  .shM 7032 7033 19909076,
  .shM 8522 8523 19909076,
  .shM 8837 8838 19909076,
  .shM 4978 5794 9954538,
  .shM 8138 8139 9954538,
  .shM 8783 8784 9954538,
  .shM 8853 8854 9954538
]

private def certR4S5S1C9 : List DualEntry := [
  .force 105 1 [(6294, 5)] 197157010,
  .force 5 1 [(6904, 5)] 547897835,
  .force 326 2 [(6298, 4)] 368622159,
  .force 322 2 [(6379, 4)] 225346862,
  .force 334 2 [(6285, 4)] 63792432,
  .force 330 2 [(6287, 4)] 245946563,
  .force 618 3 [(6047, 3)] 924990264,
  .force 528 3 [(6406, 3)] 332584161,
  .force 492 3 [(7655, 3)] 574131888,
  .force 486 3 [(7676, 3)] 223273512,
  .force 739 4 [(6006, 2)] 235034077,
  .force 685 4 [(8680, 2)] 109499918,
  .force 743 4 [(5976, 2)] 311040224,
  .force 1005 4 [(2691, 2)] 255169728,
  .force 1020 5 [(1320, 1)] 491837566,
  .force 870 5 [(8180, 1)] 19909076,
  .force 893 5 [(5900, 1)] 159481080,
  .force 871 5 [(8145, 1)] 31896216,
  .force 249 1 [(6846, 4), (1069, 1)] 2032602,
  .force 248 1 [(6845, 4), (1084, 1)] 21941678,
  .force 138 1 [(7352, 4), (1558, 1)] 19700604,
  .force 174 1 [(6797, 4), (1684, 1)] 29863614,
  .force 211 1 [(5402, 4), (7893, 1)] 2032602,
  .force 216 1 [(5409, 4), (7858, 1)] 16233881,
  .force 248 1 [(6782, 4), (1538, 1)] 9954538,
  .force 243 1 [(6784, 4), (1519, 1)] 9954538,
  .force 171 1 [(5559, 4), (5864, 1)] 9954538,
  .force 198 1 [(5385, 4), (8673, 1)] 9954538,
  .force 34 1 [(6786, 4), (2820, 1)] 9954538,
  .force 26 1 [(7352, 4), (1900, 1)] 15277928,
  .force 244 1 [(6785, 4), (1494, 1)] 17310530,
  .force 39 1 [(7352, 4), (1809, 1)] 9954538,
  .force 228 1 [(6783, 4), (1708, 1)] 19909076,
  .force 124 1 [(6337, 4), (2218, 1)] 21941678,
  .force 83 1 [(5568, 4), (6870, 1)] 9954538,
  .force 111 1 [(5664, 4), (5874, 1)] 11987140,
  .force 19 1 [(7352, 4), (2949, 1)] 19909076,
  .force 809 1 [(4848, 4), (6484, 1)] 8917698,
  .force 134 1 [(5659, 4), (5805, 1)] 7921936,
  .force 249 1 [(7307, 4), (525, 1)] 9954538,
  .force 211 1 [(6152, 4), (2787, 1)] 9954538,
  .force 825 1 [(4847, 4), (5928, 1)] 6885096,
  .force 174 1 [(6237, 4), (2264, 1)] 2032602,
  .force 124 1 [(6897, 4), (1638, 1)] 9954538,
  .force 825 1 [(4803, 4), (5970, 1)] 9073146,
  .force 19 1 [(6846, 4), (3539, 1)] 9954538,
  .force 809 1 [(4847, 4), (6488, 1)] 13023980,
  .force 206 1 [(6104, 3), (3736, 2)] 45655657,
  .force 52 1 [(6699, 3), (3952, 2)] 21733206,
  .force 165 1 [(6100, 3), (3758, 2)] 1433849,
  .force 203 1 [(6107, 3), (3736, 2)] 43935185,
  .force 565 1 [(7257, 3), (2025, 2)] 5049528,
  .force 71 1 [(4891, 3), (6597, 2)] 9954538,
  .force 145 1 [(6061, 3), (3952, 2)] 9954538,
  .force 140 1 [(6107, 3), (3855, 2)] 9954538,
  .force 221 1 [(4382, 3), (7607, 2)] 27831012,
  .force 186 1 [(6107, 3), (3738, 2)] 9954538,
  .force 202 1 [(4362, 3), (7750, 2)] 19909076,
  .force 191 1 [(6104, 3), (3737, 2)] 4117033,
  .force 454 1 [(7671, 3), (2153, 2)] 8874230,
  .force 57 1 [(8257, 3), (3224, 2)] 4820328,
  .force 227 1 [(6214, 3), (3532, 2)] 2032602,
  .force 74 1 [(4508, 3), (7934, 2)] 1931191,
  .force 220 1 [(4716, 3), (6015, 2)] 9954538,
  .force 92 1 [(8257, 3), (3088, 2)] 29374838,
  .force 189 1 [(4403, 3), (7585, 2)] 8023347,
  .force 167 1 [(7257, 3), (3157, 2)] 18958214,
  .force 67 1 [(4788, 3), (6669, 2)] 9929668,
  .force 57 1 [(7657, 3), (3314, 2)] 9954538,
  .force 200 1 [(4717, 3), (6016, 2)] 49772690,
  .force 454 1 [(8258, 3), (2084, 2)] 29863614,
  .force 74 1 [(4664, 3), (6850, 2)] 9954538,
  .force 697 1 [(3943, 3), (5961, 2)] 11987140,
  .force 449 1 [(6736, 3), (2676, 2)] 19909076,
  .force 18 1 [(7657, 3), (4283, 2)] 19527385,
  .force 215 1 [(6217, 3), (3529, 2)] 9954538,
  .force 455 1 [(6696, 3), (2858, 2)] 9954538,
  .force 168 1 [(4726, 3), (6018, 2)] 9954538,
  .force 188 1 [(4755, 3), (5967, 2)] 19909076,
  .force 147 1 [(4569, 3), (6400, 2)] 29119792,
  .force 92 1 [(7751, 3), (3127, 2)] 2521378,
  .force 736 1 [(3428, 3), (7620, 2)] 9954538,
  .force 43 1 [(7994, 3), (3328, 2)] 31896216,
  .force 199 1 [(4578, 3), (6235, 2)] 5865426,
  .force 643 1 [(3488, 3), (8570, 2)] 67907399,
  .force 94 1 [(7751, 3), (3126, 2)] 29297670,
  .force 14 1 [(5626, 3), (6627, 2)] 45915958,
  .force 157 1 [(4340, 3), (8575, 2)] 17876474,
  .force 225 1 [(4733, 3), (5974, 2)] 9954538,
  .force 224 1 [(4577, 3), (6228, 2)] 9954538,
  .force 457 1 [(7657, 3), (2174, 2)] 9954538,
  .force 132 1 [(7296, 3), (3180, 2)] 9954538,
  .force 168 1 [(7241, 3), (3180, 2)] 7921936,
  .force 146 1 [(6107, 3), (3801, 2)] 31896216,
  .force 633 1 [(3943, 3), (6690, 2)] 31896216,
  .force 213 1 [(7230, 3), (3172, 2)] 19909076,
  .force 186 1 [(4611, 3), (6203, 2)] 7921936,
  .force 185 1 [(4339, 3), (8449, 2)] 19909076,
  .force 81 1 [(7708, 3), (3192, 2)] 29571905,
  .force 221 1 [(4837, 3), (5936, 2)] 19909076,
  .force 212 1 [(4593, 3), (6205, 2)] 9954538,
  .force 89 1 [(7660, 3), (3175, 2)] 70379014,
  .force 823 2 [(3701, 3), (8610, 1)] 9954538,
  .force 865 2 [(3532, 3), (8610, 1)] 22802212,
  .force 370 2 [(6088, 3), (3793, 1)] 3856732,
  .force 302 2 [(7663, 3), (2994, 1)] 16683280,
  .force 890 2 [(3711, 3), (5885, 1)] 9954538,
  .force 471 2 [(7238, 3), (1372, 1)] 17876474,
  .force 387 2 [(5497, 3), (5844, 1)] 9333362,
  .force 390 2 [(5407, 3), (6121, 1)] 9954538,
  .force 408 2 [(5272, 3), (8377, 1)] 3262613,
  .force 387 2 [(6098, 3), (3656, 1)] 4065204,
  .force 345 2 [(5652, 3), (5830, 1)] 2032602,
  .force 566 2 [(6170, 3), (977, 1)] 7815979,
  .force 352 2 [(5752, 3), (5797, 1)] 4024456,
  .force 527 2 [(6933, 3), (559, 1)] 49772690,
  .force 475 2 [(7244, 3), (1328, 1)] 29863614,
  .force 369 2 [(5316, 3), (7642, 1)] 9954538,
  .force 407 2 [(5462, 3), (5889, 1)] 9954538,
  .force 265 2 [(7659, 3), (5087, 1)] 9954538,
  .force 376 2 [(5490, 3), (5912, 1)] 94102,
  .force 475 2 [(7228, 3), (1476, 1)] 21425882,
  .force 513 2 [(6373, 3), (1164, 1)] 30607436,
  .force 391 2 [(6088, 3), (3651, 1)] 9954538,
  .force 331 2 [(5607, 3), (6059, 1)] 9954538,
  .force 358 2 [(5694, 3), (5797, 1)] 17917222,
  .force 360 2 [(5649, 3), (5808, 1)] 58214632,
  .force 387 2 [(6099, 3), (3653, 1)] 84833645
]

private def certR4S5S1C10 : List DualEntry := [
  .force 366 2 [(5332, 3), (7636, 1)] 16052344,
  .force 468 2 [(7252, 3), (1363, 1)] 10906832,
  .force 390 2 [(5317, 3), (7497, 1)] 16052344,
  .force 383 2 [(5476, 3), (5892, 1)] 2724595,
  .force 285 2 [(7663, 3), (3283, 1)] 3225796,
  .force 407 2 [(6054, 3), (3864, 1)] 19909076,
  .force 347 2 [(5604, 3), (5868, 1)] 16076252,
  .force 328 2 [(5667, 3), (6023, 1)] 9954538,
  .force 370 2 [(6081, 3), (3817, 1)] 39818152,
  .force 382 2 [(4261, 2), (7177, 2)] 42062119,
  .force 658 2 [(2546, 2), (7311, 2)] 9954538,
  .force 658 2 [(2572, 2), (7285, 2)] 3966352,
  .force 399 2 [(4276, 2), (7145, 2)] 37785550,
  .force 297 2 [(4444, 2), (8427, 2)] 77757361,
  .force 654 2 [(2410, 2), (8029, 2)] 9774142,
  .force 397 2 [(4510, 2), (6132, 2)] 9954538,
  .force 737 2 [(2557, 2), (6015, 2)] 3884808,
  .force 357 2 [(4192, 2), (8416, 2)] 21210305,
  .force 357 2 [(4276, 2), (7285, 2)] 2032602,
  .force 555 3 [(5211, 2), (7455, 1)] 9954538,
  .force 545 3 [(6901, 2), (4094, 1)] 16052344,
  .force 557 3 [(5331, 2), (6258, 1)] 3648260,
  .force 674 3 [(7720, 2), (1185, 1)] 9954538,
  .force 500 3 [(7784, 2), (4669, 1)] 9954538,
  .force 544 3 [(6856, 2), (4139, 1)] 19909076,
  .force 713 3 [(6961, 2), (709, 1)] 39818152,
  .force 669 3 [(8575, 2), (1061, 1)] 42594576,
  .force 545 3 [(6856, 2), (4115, 1)] 29863614,
  .force 513 3 [(5747, 2), (8364, 1)] 1288780,
  .force 515 3 [(8066, 2), (4148, 1)] 21941678,
  .force 543 3 [(5766, 2), (5840, 1)] 21941678,
  .force 675 3 [(7593, 2), (1369, 1)] 69991649,
  .force 519 3 [(5500, 2), (8140, 1)] 7302040,
  .force 668 3 [(8570, 2), (1307, 1)] 9954538,
  .force 855 4 [(1486, 1), (7905, 1)] 9954538,
  .force 880 4 [(970, 1), (6419, 1)] 9954538,
  .force 880 4 [(1495, 1), (5894, 1)] 19909076,
  .force 867 4 [(1459, 1), (6440, 1)] 2893136,
  .force 880 4 [(955, 1), (6440, 1)] 57912192,
  .force 1145 1 [(5558, 4), (849, 1)] 2119665,
  .force 966 1 [(4798, 4), (5289, 1)] 6789799,
  .force 969 1 [(5606, 4), (1069, 1)] 37785550,
  .force 969 1 [(4841, 4), (5248, 1)] 9954538,
  .force 1407 1 [(4603, 4), (5638, 1)] 520006,
  .force 1407 1 [(4599, 4), (5660, 1)] 1512596,
  .force 969 1 [(5543, 4), (1503, 1)] 9954538,
  .force 1025 1 [(3786, 3), (5305, 2)] 31779444,
  .force 1316 1 [(5301, 3), (2824, 2)] 9954538,
  .force 966 1 [(5456, 3), (2858, 2)] 19909076,
  .force 1025 1 [(3642, 3), (5540, 2)] 9954538,
  .force 986 1 [(3864, 3), (5338, 2)] 19909076,
  .force 968 1 [(5460, 3), (2798, 2)] 14019742,
  .force 963 1 [(5459, 3), (2812, 2)] 14711735,
  .force 963 1 [(5476, 3), (2703, 2)] 7229943,
  .force 1316 1 [(5299, 3), (2833, 2)] 19909076,
  .force 958 1 [(5466, 3), (2864, 2)] 19675304,
  .force 1341 1 [(5327, 3), (2621, 2)] 9954538,
  .force 990 2 [(3826, 3), (4416, 1)] 9954538,
  .force 977 2 [(3878, 3), (4532, 1)] 29863614,
  .force 1014 2 [(4590, 3), (1517, 1)] 29863614,
  .force 973 2 [(3914, 3), (4582, 1)] 23974280,
  .force 1110 2 [(4796, 3), (712, 1)] 9954538,
  .force 1014 2 [(4596, 3), (1453, 1)] 23974280,
  .force 976 2 [(3837, 3), (4579, 1)] 19777113,
  .force 979 2 [(3760, 3), (4799, 1)] 19909076,
  .force 976 2 [(3832, 3), (4585, 1)] 1889516,
  .force 978 2 [(2579, 2), (4772, 2)] 16252317,
  .force 1226 2 [(2855, 2), (4255, 2)] 95496977,
  .force 976 2 [(2700, 2), (4666, 2)] 4340253,
  .force 974 2 [(2763, 2), (4679, 2)] 39604649,
  .force 1001 2 [(2830, 2), (4482, 2)] 65007947,
  .force 990 3 [(3772, 2), (1469, 1)] 9954538,
  .force 990 3 [(3765, 2), (1507, 1)] 7531927,
  .force 1002 3 [(2841, 2), (3405, 1)] 9954538,
  .force 989 3 [(2822, 2), (3683, 1)] 19909076,
  .force 1122 3 [(2822, 2), (3000, 1)] 9954538,
  .force 1122 3 [(2800, 2), (3017, 1)] 9954538,
  .force 989 3 [(3961, 2), (1215, 1)] 9954538
]

def certR4S5Shard1 : List DualEntry :=
  (((certR4S5S1C0 ++ certR4S5S1C1) ++ (certR4S5S1C2 ++ (certR4S5S1C3 ++ certR4S5S1C4))) ++ ((certR4S5S1C5 ++ (certR4S5S1C6 ++ certR4S5S1C7)) ++ (certR4S5S1C8 ++ (certR4S5S1C9 ++ certR4S5S1C10))))

private def certR4S5S2C0 : List DualEntry := [
  .shL 231 21 149526542,
  .shL 251 41 31896216,
  .shL 442 252 31896216,
  .shL 234 233 63792432,
  .shL 461 271 171468220,
  .shL 802 649 43883356,
  .shL 444 254 31896216,
  .shL 305 289 95688648,
  .shL 26 6 102352398,
  .shL 63 62 32891978,
  .shL 651 480 601607946,
  .shL 667 496 31896216,
  .shL 682 511 63792432,
  .shL 46 27 146492353,
  .shL 635 464 11987140,
  .shL 97 96 234828275,
  .shL 836 683 33928818,
  .shL 850 836 31896216,
  .shL 257 256 901224456,
  .shL 82 81 27848606,
  .shL 308 292 269189470,
  .shL 684 669 139572004,
  .shL 527 337 14019742,
  .shL 540 527 31896216,
  .shL 1225 1212 31896216,
  .shL 448 258 31896216,
  .shL 83 66 50571325,
  .shL 309 308 205397038,
  .shL 324 309 87766712,
  .shL 338 324 23974280,
  .shL 1213 1108 31896216,
  .shL 1001 1000 27774831,
  .shL 553 541 139572004,
  .shL 1238 1133 31896216,
  .shL 259 258 31896216,
  .shL 84 67 85734110,
  .shL 310 309 85734110,
  .shL 1095 975 31896216,
  .shL 1214 1109 135161618,
  .shL 1227 1122 31896216,
  .shL 878 877 43883356,
  .shL 565 554 11589399,
  .shL 1419 1341 54459070,
  .shL 50 49 49564218,
  .shL 85 84 53837894,
  .shL 311 310 53837894,
  .shL 516 326 22150150,
  .shL 530 340 11987140,
  .shL 143 130 84011391,
  .shL 155 143 81978789,
  .shL 1240 1239 63792432,
  .shL 1146 1135 163754756,
  .shL 386 376 31896216,
  .shL 1156 1146 131858540,
  .shL 1551 1496 31896216,
  .shL 451 261 110944037,
  .shL 296 295 31896216,
  .shL 502 486 31896216,
  .shL 688 687 209075031,
  .shL 702 531 63792432,
  .shL 715 714 177875909,
  .shL 1229 1228 7576754,
  .shL 880 868 85317166,
  .shL 1410 1332 31896216,
  .shL 1252 1241 31896216,
  .shL 748 577 63792432,
  .shL 1262 1157 31896216,
  .shL 396 186 49030834,
  .shL 1166 1046 63792432,
  .shL 1561 1552 63792432,
  .shL 452 451 79047821,
  .shL 487 486 31896216,
  .shL 118 117 31896216,
  .shL 703 702 31896216,
  .shL 355 354 47299528,
  .shL 1321 1230 63792432,
  .shL 1137 1017 127584864,
  .shL 892 739 43656781,
  .shL 1488 1422 127584864,
  .shL 1038 1028 255169728,
  .shL 1498 1488 95688648,
  .shL 758 749 127584864,
  .shL 1363 1354 223273512,
  .shL 405 397 31896216,
  .shL 1175 1055 95688648,
  .shL 1570 1515 95688648,
  .shL 453 452 31896216,
  .shL 488 471 17059451,
  .shL 828 827 31896216,
  .shL 1099 1098 95688648,
  .shL 857 704 31896216,
  .shL 546 545 33928818,
  .shL 1231 1126 31896216,
  .shL 1138 1018 200313227,
  .shL 569 568 164923559,
  .shL 1423 1412 72728363,
  .shL 750 579 63792432,
  .shL 1264 1159 223273512,
  .shL 398 188 20340768,
  .shL 1048 1039 95688648,
  .shL 1508 1442 95688648,
  .shL 767 766 63792432,
  .shL 1372 1364 382754592,
  .shL 1652 1616 31896216,
  .shL 1063 1056 31896216,
  .shL 1523 1457 159481080,
  .shL 35 15 127584864,
  .shL 813 812 95688648,
  .shL 520 330 95688648,
  .shL 705 691 95688648,
  .shL 547 357 95688648,
  .shL 730 729 31896216,
  .shL 180 170 24061343,
  .shL 913 904 127584864,
  .shL 775 768 63792432,
  .shL 934 928 31896216,
  .shL 265 264 15277928,
  .shL 90 89 45915958,
  .shL 814 813 63792432,
  .shL 121 106 31896216,
  .shL 981 980 70345130,
  .shL 859 858 31896216,
  .shL 719 718 127584864,
  .shL 560 548 31896216,
  .shL 1336 1335 255169728,
  .shL 181 171 49326807,
  .shL 590 400 63792432,
  .shL 769 761 159470813
]

private def certR4S5S2C1 : List DualEntry := [
  .shL 776 769 127574597,
  .shL 935 929 95688648,
  .shL 37 17 43883356,
  .shL 645 474 18084946,
  .shL 107 106 101468362,
  .shL 122 107 63792432,
  .shL 1102 982 63792432,
  .shL 996 995 95688648,
  .shL 873 720 1412706,
  .shL 371 370 35544476,
  .shL 1141 1140 318962160,
  .shL 896 743 23974280,
  .shL 753 743 191377296,
  .shL 409 401 136856195,
  .shL 206 205 18136775,
  .shL 422 421 42387058,
  .shL 427 426 72290844,
  .shL 431 221 86917391,
  .shL 38 18 31896216,
  .shL 816 663 127584864,
  .shL 123 122 31896216,
  .shL 983 968 31896216,
  .shL 1117 997 63792432,
  .shL 874 721 31896216,
  .shL 372 162 20326020,
  .shL 1022 1021 95688648,
  .shL 744 743 63792432,
  .shL 402 401 31896216,
  .shL 924 923 127584864,
  .shL 931 924 95688648,
  .shL 218 217 4338049,
  .shL 222 221 85734110,
  .shL 435 432 31896216,
  .shL 458 457 31896216,
  .shL 93 76 21941678,
  .shL 319 318 63792432,
  .shL 695 524 31896216,
  .shL 709 538 87980704,
  .shL 1223 1118 31896216,
  .shL 875 722 6092286,
  .shL 1327 1236 31896216,
  .shL 1023 1022 63792432,
  .shL 574 563 63792432,
  .shL 755 754 127584864,
  .shL 764 755 31896216,
  .shL 772 771 223273512,
  .shL 932 925 31896216,
  .shL 938 785 31896216,
  .shL 943 790 31896216,
  .shL 947 794 159481080,
  .shL 438 436 63792432,
  .shL 269 59 40077964,
  .shL 477 476 127584864,
  .shL 665 648 63792432,
  .shL 834 681 63792432,
  .shL 696 681 31896216,
  .shL 539 538 95688648,
  .shL 1224 1119 31896216,
  .shL 876 723 31896216,
  .shL 374 362 31896216,
  .shL 1144 1143 127584864,
  .shL 575 574 31896216,
  .shL 585 584 63792432,
  .shL 594 585 31896216,
  .shL 773 772 159481080,
  .shL 780 773 127584864,
  .shL 939 786 31896216,
  .shL 434 433 31896216,
  .shL 627 624 95688648,
  .shL 800 629 31896216,
  .shL 954 953 31896216,
  .shM 5797 5811 40026624,
  .shM 5812 5917 19909076,
  .shM 6021 6581 37785550,
  .shM 6033 6593 49772690,
  .shM 7126 7490 31733264,
  .shM 5931 6491 9954538,
  .shM 5943 6503 9954538,
  .shM 6672 7127 49981162,
  .shM 6594 6605 9954538,
  .shM 7491 7502 2626721,
  .shM 5814 5919 49772690,
  .shM 6022 6023 69681766,
  .shM 6034 6035 26597045,
  .shM 6595 6673 29863614,
  .shM 5955 6515 9954538,
  .shM 7492 7503 19909076,
  .shM 6750 7205 9954538,
  .shM 5965 6056 85716516,
  .shM 6616 6694 9954538,
  .shM 7215 7579 19909076,
  .shM 6255 6815 49772690,
  .shM 5919 5920 19909076,
  .shM 5840 5945 29863614,
  .shM 6113 6114 9954538,
  .shM 5851 5956 9954538,
  .shM 4629 5445 9954538,
  .shM 4629 4695 9954538,
  .shM 7570 7856 19909076,
  .shM 6057 6617 59727228,
  .shM 7504 7514 192419656,
  .shM 7514 7580 75389563,
  .shM 3791 4760 37785550,
  .shM 7634 7635 19909076,
  .shM 6617 6626 9954538,
  .shM 6695 6704 19909076,
  .shM 4714 5530 19909076,
  .shM 7589 7875 19909076,
  .shM 4769 5585 9954538,
  .shM 7875 7930 9954538,
  .shM 3845 4814 19909076,
  .shM 7689 7975 9954538,
  .shM 5921 6481 60764068,
  .shM 6584 6585 2032602,
  .shM 5946 6037 39818152,
  .shM 6675 7130 9954538,
  .shM 6047 6048 19909076,
  .shM 7140 7141 187103620,
  .shM 7207 7571 9954538,
  .shM 6126 6136 21941678,
  .shM 4706 5522 9954538,
  .shM 1321 1322 294779408,
  .shM 6816 6817 39818152,
  .shM 4255 4375 9954538,
  .shM 5976 6067 79636304,
  .shM 6705 7160 9954538,
  .shM 6211 6771 2032602,
  .shM 1322 1331 199090760
]

private def certR4S5S2C2 : List DualEntry := [
  .shM 6826 7281 119454456,
  .shM 2706 3846 29863614,
  .shM 7281 7326 99545380,
  .shM 4255 4263 39818152,
  .shM 5984 6544 9954538,
  .shM 1218 2548 9954538,
  .shM 6713 7168 9954538,
  .shM 4715 4723 9954538,
  .shM 7876 7884 9954538,
  .shM 6266 6274 121487058,
  .shM 7939 8159 9954538,
  .shM 4823 5639 9954538,
  .shM 7939 7984 119454456,
  .shM 4859 5675 9954538,
  .shM 7734 8020 59727228,
  .shM 5803 5817 19909076,
  .shM 5935 6495 125756494,
  .shM 5935 5947 149708079,
  .shM 6116 6676 19909076,
  .shM 6507 6518 19909076,
  .shM 7141 7142 69681766,
  .shM 7506 7572 49772690,
  .shM 6619 7074 19909076,
  .shM 7152 7516 9954538,
  .shM 7217 7218 9954538,
  .shM 1323 2653 45915958,
  .shM 7636 7637 6097806,
  .shM 4120 4256 18542355,
  .shM 5976 5977 191585768,
  .shM 3672 3681 9954538,
  .shM 6706 6772 9954538,
  .shM 3801 3802 128901240,
  .shM 7227 7282 29863614,
  .shM 4771 4816 19909076,
  .shM 7646 7691 9954538,
  .shM 4263 4264 19909076,
  .shM 4384 4489 33872637,
  .shM 6635 6636 19909076,
  .shM 6714 7169 34924580,
  .shM 7227 7235 17876474,
  .shM 3802 3810 57595317,
  .shM 7282 7290 9954538,
  .shM 4824 5640 7822627,
  .shM 8204 8205 59727228,
  .shM 4859 4860 15799191,
  .shM 7699 7735 9954538,
  .shM 4128 4135 9954538,
  .shM 4391 5207 9954538,
  .shM 5985 5992 39818152,
  .shM 5992 6083 29863614,
  .shM 6714 6721 9954538,
  .shM 6780 6787 9954538,
  .shM 6835 6842 9954538,
  .shM 2715 2722 19909076,
  .shM 6887 7342 15803124,
  .shM 1392 1428 29863614,
  .shM 6356 6363 9954538,
  .shM 8028 8248 19909076,
  .shM 6391 6951 9954538,
  .shM 5803 5804 17876474,
  .shM 6495 6496 75983804,
  .shM 5947 5948 59727228,
  .shM 7042 7054 3856732,
  .shM 5948 5959 49772690,
  .shM 6050 6128 39818152,
  .shM 6193 6194 9954538,
  .shM 6519 6529 9954538,
  .shM 4642 5458 4757197,
  .shM 4707 4708 19909076,
  .shM 1323 1324 19909076,
  .shM 6818 6819 9954538,
  .shM 8143 8144 9954538,
  .shM 5073 5193 4673819,
  .shM 4573 5389 9954538,
  .shM 6707 7162 46223282,
  .shM 6213 6773 59628376,
  .shM 3802 3803 19909076,
  .shM 7592 7647 7921936,
  .shM 3803 3848 9954538,
  .shM 6873 7328 9855686,
  .shM 7978 8198 19909076,
  .shM 4489 4490 13963561,
  .shM 5396 5397 26389917,
  .shM 6707 6715 69681766,
  .shM 4725 5541 19909076,
  .shM 7600 7886 9954538,
  .shM 6836 7291 43883356,
  .shM 3811 3856 99545380,
  .shM 6881 7336 9954538,
  .shM 1386 1422 9954538,
  .shM 6321 6357 159272608,
  .shM 8022 8242 9954538,
  .shM 3167 3303 9954538,
  .shM 4497 5313 17993246,
  .shM 4588 5404 3473697,
  .shM 3619 3697 19909076,
  .shM 7540 7541 7530175,
  .shM 7177 7243 19728680,
  .shM 4787 5603 31871346,
  .shM 7941 7948 49772690,
  .shM 3863 4832 9954538,
  .shM 7700 7707 84326924,
  .shM 3863 3899 9954538,
  .shM 6924 7379 19909076,
  .shM 1456 1457 49772690,
  .shM 6392 6952 9954538,
  .shM 8277 8442 19909076,
  .shM 4272 4278 19909076,
  .shM 4497 4503 19909076,
  .shM 6084 6090 29863614,
  .shM 4672 5488 9954538,
  .shM 3763 3769 9954538,
  .shM 7243 7249 19909076,
  .shM 3818 3824 97929722,
  .shM 7298 7304 9954538,
  .shM 2684 2729 19909076,
  .shM 6849 6894 29863614,
  .shM 8378 8384 111532520,
  .shM 5684 5690 9954538,
  .shM 8029 8035 43598375,
  .shM 1463 2793 9954538,
  .shM 7771 7777 19909076,
  .shM 8646 8652 5318040,
  .shM 6979 7434 9954538,
  .shM 5805 5819 57903098,
  .shM 5937 6497 17463770,
  .shM 6497 6509 19909076,
  .shM 4622 5438 64924569
]

private def certR4S5S2C3 : List DualEntry := [
  .shM 5959 5960 19909076,
  .shM 6611 7066 9954538,
  .shM 7497 7508 6097806,
  .shM 7209 7210 9954538,
  .shM 3674 4643 9954538,
  .shM 3740 4709 9902709,
  .shM 1325 2655 49772690,
  .shM 7584 7639 9954538,
  .shM 4573 4574 5280719,
  .shM 7162 7163 9954538,
  .shM 7593 7879 19909076,
  .shM 6268 6269 19909076,
  .shM 8145 8154 2032602,
  .shM 3849 4818 9954538,
  .shM 7648 7693 9954538,
  .shM 5979 5987 6348551,
  .shM 6078 6638 39818152,
  .shM 6716 7171 39818152,
  .shM 7879 7887 9954538,
  .shM 6276 6277 39818152,
  .shM 1342 1387 44877838,
  .shM 6277 6322 29863614,
  .shM 8162 8207 19909076,
  .shM 4826 4862 19909076,
  .shM 7701 7737 9954538,
  .shM 1704 1875 6097806,
  .shM 4392 4393 9954538,
  .shM 6638 6645 19909076,
  .shM 5483 5549 3832824,
  .shM 1349 2679 19909076,
  .shM 8168 8169 19909076,
  .shM 7708 7994 18424173,
  .shM 3864 3900 19909076,
  .shM 7344 7380 9954538,
  .shM 8415 8535 19909076,
  .shM 6392 6393 9954538,
  .shM 8250 8278 9954538,
  .shM 4137 4143 9954538,
  .shM 5209 5215 9954538,
  .shM 4589 4595 19909076,
  .shM 2564 3704 9954538,
  .shM 7178 7184 9954538,
  .shM 7244 7250 19909076,
  .shM 6844 6850 29863614,
  .shM 1355 1400 29863614,
  .shM 5649 5655 8441942,
  .shM 7708 7714 9954538,
  .shM 2760 2766 7230976,
  .shM 7350 7386 110284583,
  .shM 1463 1464 19909076,
  .shM 8036 8064 57878196,
  .shM 3955 4924 19909076,
  .shM 8064 8085 8206917,
  .shM 8674 8730 9954538,
  .shM 556 709 199090760,
  .shM 2175 3315 29863614,
  .shM 965 1070 174850217,
  .shM 6005 6565 9954538,
  .shM 6005 6096 85444870,
  .shM 3709 4678 8053899,
  .shM 7189 7553 19909076,
  .shM 5555 5560 9954538,
  .shM 1360 2690 39818152,
  .shM 4799 4844 9954538,
  .shM 7350 7355 19909076,
  .shM 2735 2771 19909076,
  .shM 8036 8041 9954538,
  .shM 3939 4908 17952983,
  .shM 8064 8069 29863614,
  .shM 4908 4929 9954538,
  .shM 8574 8595 9954538,
  .shM 8325 8490 9954538,
  .shM 5820 5925 19909076,
  .shM 5938 6029 149724747,
  .shM 5950 6510 39818152,
  .shM 7056 7134 19909076,
  .shM 6612 7067 19909076,
  .shM 5515 5516 9954538,
  .shM 7211 7575 19909076,
  .shM 6521 6531 19909076,
  .shM 4634 4644 29863614,
  .shM 3741 4710 9954538,
  .shM 1325 1326 152042665,
  .shM 6206 6261 9954538,
  .shM 8145 8146 19909076,
  .shM 7085 7086 9954538,
  .shM 3741 3750 18475227,
  .shM 7594 7880 9954538,
  .shM 6270 6830 113455502,
  .shM 2665 2710 136890370,
  .shM 6830 6875 9954538,
  .shM 8200 8365 108198689,
  .shM 4582 4583 9954538,
  .shM 4653 4661 19909076,
  .shM 7172 7536 9954538,
  .shM 7602 7888 9954538,
  .shM 6838 7293 26749272,
  .shM 2718 3858 9954538,
  .shM 7293 7338 19909076,
  .shM 1423 1424 9954538,
  .shM 6358 6359 19909076,
  .shM 8024 8244 9954538,
  .shM 3304 3305 35752948,
  .shM 955 1060 9954538,
  .shM 5995 6555 9954538,
  .shM 6086 6646 9954538,
  .shM 6164 6724 176364417,
  .shM 6164 6230 17876474,
  .shM 1349 1350 78992189,
  .shM 7300 7664 189136222,
  .shM 3864 3865 9954538,
  .shM 6845 6890 25798410,
  .shM 8215 8380 9954538,
  .shM 6890 6926 39818152,
  .shM 8416 8536 9954538,
  .shM 6366 6394 9954538,
  .shM 8059 8279 9954538,
  .shM 3175 4144 9954538,
  .shM 2171 2291 8556361,
  .shM 2390 2396 9954538,
  .shM 4596 5412 19814974,
  .shM 6164 6170 2138559,
  .shM 6230 6236 19909076,
  .shM 2685 2686 22230918,
  .shM 7670 7956 64490314,
  .shM 4834 4840 23998188,
  .shM 7351 7715 9954538,
  .shM 4876 5692 9954538
]

private def certR4S5S2C4 : List DualEntry := [
  .shM 8541 8542 9954538,
  .shM 7387 7415 9954538,
  .shM 8569 8570 2032602,
  .shM 5720 5741 9954538,
  .shM 7800 8086 59727228,
  .shM 8675 8731 9954538,
  .shM 1887 3027 9954538,
  .shM 845 846 39818152,
  .shM 966 2296 29863614,
  .shM 2401 3541 2350694,
  .shM 5416 5417 2032602,
  .shM 3632 3710 9954538,
  .shM 1305 1306 1980773,
  .shM 6241 6801 9954538,
  .shM 2691 3831 9954538,
  .shM 2736 3876 9954538,
  .shM 8001 8006 5289233,
  .shM 5696 5697 29863614,
  .shM 8427 8547 9954538,
  .shM 6965 7420 19274651,
  .shM 8575 8659 39818152,
  .shM 7784 7805 79636304,
  .shM 1505 1506 139572004,
  .shM 6426 6441 50499517,
  .shM 7820 8106 9954538,
  .shM 8750 8751 29863614,
  .shM 390 561 9954538,
  .shM 2044 3184 59727228,
  .shM 3320 4289 9954538,
  .shM 1071 1075 9954538,
  .shM 6006 6010 19909076,
  .shM 4514 4605 9954538,
  .shM 1166 1244 39818152,
  .shM 6101 6179 84332437,
  .shM 1244 1310 19909076,
  .shM 6179 6245 29863614,
  .shM 1361 1365 119454456,
  .shM 6296 6300 9954538,
  .shM 7965 8185 9954538,
  .shM 5661 5665 9954538,
  .shM 8006 8010 19909076,
  .shM 3912 3916 9954538,
  .shM 7360 7396 9954538,
  .shM 8547 8551 19909076,
  .shM 3944 4913 19909076,
  .shM 6969 7424 9954538,
  .shM 8575 8579 19909076,
  .shM 6426 6430 109499918,
  .shM 8294 8315 9954538,
  .shM 1506 1510 9954538,
  .shM 6441 6445 39818152,
  .shM 8110 8330 19909076,
  .shM 8786 8790 29863614,
  .shM 6445 6455 19909076,
  .shM 8330 8340 9954538,
  .shM 8790 8800 19909076,
  .shM 5925 5926 9954538,
  .shM 5939 6030 29863614,
  .shM 5046 5166 8130408,
  .shM 7045 7057 29863614,
  .shM 4094 4105 9954538,
  .shM 5282 5373 9954538,
  .shM 7068 7146 19909076,
  .shM 6197 6757 138946588,
  .shM 5866 5867 29863614,
  .shM 6623 7078 9954538,
  .shM 7156 7520 9954538,
  .shM 7576 7586 19909076,
  .shM 3797 4766 12679133,
  .shM 7222 7277 9954538,
  .shM 5867 5876 19909076,
  .shM 6623 6632 19909076,
  .shM 6150 6710 29863614,
  .shM 7230 7231 20117548,
  .shM 2666 3806 19909076,
  .shM 7231 7286 19909076,
  .shM 4775 4820 12427700,
  .shM 7694 7695 9954538,
  .shM 5883 5884 9954538,
  .shM 6080 6640 57694626,
  .shM 7173 7537 9954538,
  .shM 7603 7889 9954538,
  .shM 6784 6839 9833022,
  .shM 2711 2719 39818152,
  .shM 6839 6884 9954538,
  .shM 8209 8374 99545380,
  .shM 5644 5680 19909076,
  .shM 7739 8025 59727228,
  .shM 700 2030 19909076,
  .shM 5090 5091 7612053,
  .shM 6549 6556 19909076,
  .shM 7095 7102 19909076,
  .shM 6724 6725 37000885,
  .shM 7895 7896 19909076,
  .shM 6231 6286 23145912,
  .shM 1395 1396 9954538,
  .shM 6846 6891 59727228,
  .shM 3895 3902 19909076,
  .shM 6927 7382 39818152,
  .shM 8530 8537 29863614,
  .shM 6367 6395 109499918,
  .shM 8252 8280 19909076,
  .shM 700 706 19909076,
  .shM 4280 4281 9954538,
  .shM 2292 2397 9637850,
  .shM 2487 2488 9954538,
  .shM 1235 1236 9954538,
  .shM 7186 7550 27907521,
  .shM 1351 1357 45063371,
  .shM 8171 8177 19909076,
  .shM 8177 8222 9954538,
  .shM 7352 7388 10698360,
  .shM 4877 4905 19909076,
  .shM 8038 8066 7921936,
  .shM 8571 8655 49772690,
  .shM 4905 4926 9954538,
  .shM 6982 7437 19909076,
  .shM 8472 8592 9954538,
  .shM 387 1717 86445682,
  .shM 846 847 9954538,
  .shM 967 2297 9954538,
  .shM 2401 2402 9954538,
  .shM 1072 1163 29863614,
  .shM 6658 7113 99545380,
  .shM 2571 2637 31896216,
  .shM 7621 7907 19909076,
  .shM 7961 7962 19909076,
  .shM 3877 4846 9954538
]

private def certR4S5S2C5 : List DualEntry := [
  .shM 7716 7721 9954538,
  .shM 2737 2773 9954538,
  .shM 7752 7757 28294530,
  .shM 1443 1471 9954538,
  .shM 8071 8291 30148595,
  .shM 1471 1492 9954538,
  .shM 6966 6987 19909076,
  .shM 8456 8477 548186996,
  .shM 2822 2837 19909076,
  .shM 6442 7002 9954538,
  .shM 8477 8492 218999836,
  .shM 200 201 189136222,
  .shM 1892 3032 49772690,
  .shM 715 851 9954538,
  .shM 967 971 19909076,
  .shM 5902 5906 29863614,
  .shM 5226 5331 16260816,
  .shM 3633 3637 129408994,
  .shM 7113 7117 89590842,
  .shM 6176 6180 191138913,
  .shM 1310 1311 9954538,
  .shM 6806 7261 9954538,
  .shM 3836 4805 12390669,
  .shM 6857 6861 29863614,
  .shM 1366 1411 69681766,
  .shM 6346 6906 39818152,
  .shM 8231 8396 8605228,
  .shM 5698 5702 76813614,
  .shM 7760 7761 21478160,
  .shM 8551 8552 9954538,
  .shM 5702 5730 47948560,
  .shM 7789 8075 9954538,
  .shM 1495 1496 32987516,
  .shM 6431 6991 49772690,
  .shM 8295 8316 151485634,
  .shM 8601 8685 388226982,
  .shM 4946 4950 9954538,
  .shM 7821 7825 9954538,
  .shM 8696 8700 159272608,
  .shM 3990 3991 9954538,
  .shM 7461 7471 19909076,
  .shM 8506 8626 9954538,
  .shM 201 204 29863614,
  .shM 3032 3035 39818152,
  .shM 718 854 9954538,
  .shM 971 974 9954538,
  .shM 2406 2409 9954538,
  .shM 6571 6574 9954538,
  .shM 4609 5425 9954538,
  .shM 3640 3718 29863614,
  .shM 7120 7198 69681766,
  .shM 5566 5569 9954538,
  .shM 7628 7914 19909076,
  .shM 6301 6304 9954538,
  .shM 8186 8189 39818152,
  .shM 6346 6349 19909076,
  .shM 8189 8234 29863614,
  .shM 5702 5705 9954538,
  .shM 8014 8050 59727228,
  .shM 2780 2808 9954538,
  .shM 6413 6973 39818152,
  .shM 8460 8463 9954538,
  .shM 2829 3969 57479115,
  .shM 6434 6994 99545380,
  .shM 8481 8484 89590842,
  .shM 2841 2844 9954538,
  .shM 6994 7009 89590842,
  .shM 8484 8499 19909076,
  .shM 1514 1524 9954538,
  .shM 6449 6459 73766173,
  .shM 8334 8344 89590842,
  .shM 8794 8804 99545380,
  .shM 4969 5785 9954538,
  .shM 8124 8130 9954538,
  .shM 8719 8775 9954538,
  .shM 1575 1746 950862,
  .shM 2919 3072 44483457,
  .shM 4993 5008 19909076,
  .shM 3343 3357 19909076,
  .shM 6486 6487 9954538,
  .shM 4339 5155 9954538,
  .shM 1096 2426 112075251,
  .shM 6500 6591 39818152,
  .shM 4339 4351 19909076,
  .shM 4444 4456 30607436,
  .shM 4456 4547 19909076,
  .shM 2438 2516 19909076,
  .shM 7136 7500 10361215,
  .shM 2253 3393 2032602,
  .shM 5963 6523 9954538,
  .shM 7068 7069 49772690,
  .shM 7147 7511 29863614,
  .shM 6132 6198 29863614,
  .shM 2994 3147 19909076,
  .shM 5058 5068 19909076,
  .shM 5973 6533 9954538,
  .shM 4636 4646 9954538,
  .shM 2593 2603 9954538,
  .shM 7872 7873 17876474,
  .shM 171 172 9954538,
  .shM 4381 5197 19909076,
  .shM 2377 2468 19909076,
  .shM 7166 7530 9954538,
  .shM 7596 7882 2032602,
  .shM 5537 5592 19909076,
  .shM 8156 8157 9954538,
  .shM 4820 4821 2473162,
  .shM 7332 7696 9954538,
  .shM 370 1700 9954538,
  .shM 5877 5885 9954538,
  .shM 5989 5990 19909076,
  .shM 3616 4585 318092,
  .shM 4585 4663 6296720,
  .shM 2554 2620 9954538,
  .shM 1345 2675 19909076,
  .shM 1345 1390 9954538,
  .shM 6324 6325 9954538,
  .shM 7990 8210 69681766,
  .shM 6360 6361 9954538,
  .shM 7740 8026 9954538,
  .shM 187 377 9954538,
  .shM 2286 2287 9954538,
  .shM 1062 1153 19909076,
  .shM 6159 6166 19909076,
  .shM 3760 3767 9954538,
  .shM 7611 7897 19909076,
  .shM 7666 7952 65616562,
  .shM 4791 4836 38906606
]

private def certR4S5S2C6 : List DualEntry := [
  .shM 7710 7711 39818152,
  .shM 1426 1433 46106967,
  .shM 6928 7383 9954538,
  .shM 8418 8538 19909076,
  .shM 6928 6956 146401183,
  .shM 8281 8446 56810341,
  .shM 3176 3177 6557419,
  .shM 4282 5098 9954538,
  .shM 5898 6003 9954538,
  .shM 4597 4598 16303089,
  .shM 3629 3707 9954538,
  .shM 7181 7187 19909076,
  .shM 7252 7253 9954538,
  .shM 2682 2688 9954538,
  .shM 7952 7958 45707486,
  .shM 4797 4842 18293418,
  .shM 7716 7717 33928818,
  .shM 1433 1439 36152429,
  .shM 6934 7389 9954538,
  .shM 8424 8544 9954538,
  .shM 6396 6402 69681766,
  .shM 8259 8287 9954538,
  .shM 1487 1488 14100510,
  .shM 6423 6983 19909076,
  .shM 8452 8473 99545380,
  .shM 198 388 9954538,
  .shM 2042 3182 9954538,
  .shM 2178 2298 9954538,
  .shM 968 1073 29863614,
  .shM 2403 2494 9954538,
  .shM 1164 1242 49772690,
  .shM 7192 7556 9954538,
  .shM 6803 7258 29863614,
  .shM 6853 6858 23974280,
  .shM 2693 2738 17876474,
  .shM 8007 8008 9954538,
  .shM 3878 3914 19909076,
  .shM 7722 7758 9954538,
  .shM 2801 2802 12195612,
  .shM 6939 6967 111217588,
  .shM 8456 8457 29863614,
  .shM 4911 4932 16434035,
  .shM 7806 7807 39818152,
  .shM 8677 8682 29863614,
  .shM 4932 4947 9954538,
  .shM 7807 7822 19909076,
  .shM 8613 8697 9954538,
  .shM 1721 1722 9954538,
  .shM 1893 2046 49772690,
  .shM 3318 3322 39818152,
  .shM 5223 5227 18540200,
  .shM 3543 3547 9954538,
  .shM 2407 2498 29863614,
  .shM 7114 7118 9954538,
  .shM 5423 5501 19287900,
  .shM 7196 7560 29863614,
  .shM 6243 6247 29863614,
  .shM 1363 1367 9954538,
  .shM 7313 7317 144716501,
  .shM 2697 2742 39818152,
  .shM 7362 7726 49772690,
  .shM 2774 2778 9954538,
  .shM 6379 6383 98285402,
  .shM 8048 8268 59727228,
  .shM 6407 6411 9954538,
  .shM 8292 8296 9954538,
  .shM 2826 2827 9954538,
  .shM 7807 7811 9954538,
  .shM 8665 8686 19909076,
  .shM 3982 4951 39224033,
  .shM 7822 7826 9954538,
  .shM 8617 8701 27205596,
  .shM 3982 3992 19909076,
  .shM 7462 7472 49772690,
  .shM 8617 8627 129408994,
  .shM 204 205 19909076,
  .shM 1896 3036 10788426,
  .shM 852 855 9954538,
  .shM 972 975 9954538,
  .shM 5909 5910 29863614,
  .shM 6015 6575 9954538,
  .shM 5423 5426 29863614,
  .shM 3716 3719 23783271,
  .shM 6744 7199 39818152,
  .shM 3719 3785 9954538,
  .shM 7264 7265 9954538,
  .shM 3837 3840 35829457,
  .shM 7317 7320 65080197,
  .shM 2742 2745 29863614,
  .shM 6907 6910 9954538,
  .shM 8399 8400 9954538,
  .shM 5703 5706 33761094,
  .shM 8048 8051 328499754,
  .shM 2781 2809 19909076,
  .shM 6971 6974 85050654,
  .shM 8299 8464 238908912,
  .shM 2830 3970 9954538,
  .shM 7447 7450 398181520,
  .shM 8485 8605 99545380,
  .shM 2845 3985 29863614,
  .shM 7462 7465 398181520,
  .shM 8500 8620 9954538,
  .shM 2855 3995 29863614,
  .shM 7017 7020 15824669,
  .shM 8500 8510 119454456,
  .shM 8822 8825 49772690,
  .shM 4970 5786 19909076,
  .shM 7845 8131 99545380,
  .shM 8770 8776 69681766,
  .shM 397 568 19909076,
  .shM 3191 4160 9954538,
  .shM 4296 5112 9954538,
  .shM 3550 3552 9954538,
  .shM 2412 2503 19909076,
  .shM 6106 6108 22644975,
  .shM 3643 3721 9954538,
  .shM 7123 7201 95148136,
  .shM 5570 5572 9954538,
  .shM 7631 7917 65284522,
  .shM 6305 6307 9954538,
  .shM 7917 7972 55329984,
  .shM 3842 3887 9954538,
  .shM 6912 7367 24510645,
  .shM 8237 8402 79636304,
  .shM 6352 6388 130668972,
  .shM 8051 8053 59727228,
  .shM 3923 3951 19909076,
  .shM 6974 6976 55187040
]

private def certR4S5S2C7 : List DualEntry := [
  .shM 8081 8301 39818152,
  .shM 2830 2832 19909076,
  .shM 6416 6437 89590842,
  .shM 8102 8322 9954538,
  .shM 2832 2847 9954538,
  .shM 6997 7012 9954538,
  .shM 8487 8502 69681766,
  .shM 1517 1527 19909076,
  .shM 6452 6462 69681766,
  .shM 8345 8347 49772690,
  .shM 8772 8807 9954538,
  .shM 4003 4972 19909076,
  .shM 7841 7847 268772526,
  .shM 8720 8722 59727228,
  .shM 2863 2866 29863614,
  .shM 7031 7486 9954538,
  .shM 8521 8641 9954538,
  .shM 8843 8846 19909076,
  .shM 1747 1764 9954538,
  .shM 3073 3209 9954538,
  .shM 4193 5009 9954538,
  .shM 2949 3102 9954538,
  .shM 4207 5023 9954538,
  .shM 5809 5823 2241074,
  .shM 3250 3251 8761344,
  .shM 5835 5836 9954538,
  .shM 5941 6501 2032602,
  .shM 5261 5352 9954538,
  .shM 4220 4232 19000821,
  .shM 2336 2348 19909076,
  .shM 4457 4548 29863614,
  .shM 4626 5442 9954538,
  .shM 7500 7501 6049229,
  .shM 3488 3499 47998323,
  .shM 3499 3590 38043785,
  .shM 7069 7070 29863614,
  .shM 6132 6133 31421481,
  .shM 5518 5519 9954538,
  .shM 7578 7864 9954538,
  .shM 4252 4253 9954538,
  .shM 4478 5294 9954538,
  .shM 7070 7080 19909076,
  .shM 7158 7522 9954538,
  .shM 6703 6769 27216941,
  .shM 2659 3799 9954538,
  .shM 7588 7643 9954538,
  .shM 4373 4382 21941678,
  .shM 4487 5303 19909076,
  .shM 7080 7089 9954538,
  .shM 6711 6712 9954538,
  .shM 4713 4722 14019742,
  .shM 2659 2668 11987140,
  .shM 7233 7288 45707486,
  .shM 2712 2713 1814829,
  .shM 6833 6878 19909076,
  .shM 8203 8368 9954538,
  .shM 1872 3012 9954538,
  .shM 5085 5086 9954538,
  .shM 3421 3526 9199414,
  .shM 2386 2477 5535131,
  .shM 6720 7175 9954538,
  .shM 7233 7241 11987140,
  .shM 6280 6281 12305232,
  .shM 3816 3861 19909076,
  .shM 7340 7341 9954538,
  .shM 2721 2757 9954538,
  .shM 6362 6922 19909076,
  .shM 8247 8412 19909076,
  .shM 837 838 5048092,
  .shM 4397 5213 9954538,
  .shM 5317 5318 9954538,
  .shM 6649 7104 9954538,
  .shM 5409 5487 9954538,
  .shM 1232 1298 18155848,
  .shM 7612 7898 34627454,
  .shM 6841 6848 49772690,
  .shM 7953 8173 19909076,
  .shM 7347 7348 9954538,
  .shM 1427 1434 19909076,
  .shM 5688 5689 5145512,
  .shM 7748 8034 9954538,
  .shM 2791 2792 9954538,
  .shM 6397 6957 9954538,
  .shM 8282 8447 9954538,
  .shM 3178 4147 9954538,
  .shM 5323 5324 9300183,
  .shM 6095 6655 39818152,
  .shM 4599 4677 15364187,
  .shM 1238 1304 9954538,
  .shM 6799 7254 9954538,
  .shM 6854 7309 169227146,
  .shM 2689 2734 19289180,
  .shM 7673 7718 49772690,
  .shM 2734 2770 9334642,
  .shM 7718 7754 29863614,
  .shM 1467 1468 6288815,
  .shM 6962 6963 9954538,
  .shM 8425 8453 19909076,
  .shM 3938 3959 9954538,
  .shM 6984 7439 39818152,
  .shM 8593 8594 9954538,
  .shM 1718 1719 36672992,
  .shM 560 713 87471177,
  .shM 3438 3439 26798220,
  .shM 3543 3544 19909076,
  .shM 3634 3635 29863614,
  .shM 1165 1243 39818152,
  .shM 7193 7557 9954538,
  .shM 6804 7259 59727228,
  .shM 7314 7678 29863614,
  .shM 7723 8009 79636304,
  .shM 6375 6380 19909076,
  .shM 8264 8265 9954538,
  .shM 3938 3943 15843872,
  .shM 7395 7423 161930626,
  .shM 8550 8578 19909076,
  .shM 5728 5749 19909076,
  .shM 7808 8094 132067012,
  .shM 8683 8739 29863614,
  .shM 5749 5764 9954538,
  .shM 8108 8109 39818152,
  .shM 8739 8754 9954538,
  .shM 560 564 19909076,
  .shM 3183 3187 9954538,
  .shM 4288 4292 11987140,
  .shM 4292 4412 2032602,
  .shM 3544 3548 9954538,
  .shM 1168 1169 9954538
]

private def certR4S5S2C8 : List DualEntry := [
  .shM 6664 7119 19909076,
  .shM 6741 6742 9954538,
  .shM 3779 3783 9954538,
  .shM 7912 7913 9954538,
  .shM 6299 6303 453043788,
  .shM 7968 8188 159272608,
  .shM 5664 5668 2032602,
  .shM 7363 7727 109499918,
  .shM 2775 2779 9954538,
  .shM 7759 7763 29863614,
  .shM 1473 1477 11036278,
  .shM 6968 6972 69681766,
  .shM 8297 8462 9954538,
  .shM 2824 2828 9954538,
  .shM 6993 7448 49772690,
  .shM 8599 8603 42476170,
  .shM 3979 3983 9954538,
  .shM 7459 7463 149318070,
  .shM 8603 8618 32521632,
  .shM 1522 1523 9954538,
  .shM 6448 6458 29863614,
  .shM 8123 8343 49772690,
  .shM 8793 8803 9954538,
  .shM 564 567 9954538,
  .shM 3190 4159 29863614,
  .shM 4295 5111 9954538,
  .shM 5910 5911 19909076,
  .shM 1171 1172 9954538,
  .shM 6667 7122 19909076,
  .shM 6667 6745 19909076,
  .shM 5568 5571 29863614,
  .shM 7630 7916 9954538,
  .shM 7321 7685 39818152,
  .shM 5626 5671 16052344,
  .shM 7727 7730 89590842,
  .shM 2781 2782 29863614,
  .shM 6947 7402 9954538,
  .shM 8437 8557 9954538,
  .shM 6947 6975 239307157,
  .shM 8300 8465 9954538,
  .shM 3950 3971 9954538,
  .shM 7815 8101 29863614,
  .shM 8745 8746 278727064,
  .shM 6996 7011 159670853,
  .shM 8486 8501 19909076,
  .shM 1525 1526 29863614,
  .shM 6458 6461 19909076,
  .shM 8126 8346 89590842,
  .shM 8796 8806 238908912,
  .shM 4965 4971 9954538,
  .shM 7845 7846 9954538,
  .shM 8637 8721 9954538,
  .shM 207 208 9954538,
  .shM 3038 3039 9954538,
  .shM 2052 2188 29863614,
  .shM 3328 3448 17403228,
  .shM 3551 3553 9954538,
  .shM 3642 3644 29863614,
  .shM 7122 7124 9954538,
  .shM 6185 6187 9954538,
  .shM 3786 3788 29863614,
  .shM 6813 7268 60993185,
  .shM 2702 2703 22633671,
  .shM 6308 6868 318545216,
  .shM 8191 8193 9954538,
  .shM 5671 5673 9954538,
  .shM 8016 8018 29863614,
  .shM 3922 3924 19909076,
  .shM 7403 7404 9954538,
  .shM 8439 8559 19909076,
  .shM 6389 6417 9954538,
  .shM 8301 8302 29863614,
  .shM 5756 5758 9954538,
  .shM 7817 8103 29863614,
  .shM 8692 8748 19909076,
  .shM 4957 5773 9954538,
  .shM 7832 8118 69681766,
  .shM 8748 8763 9954538,
  .shM 6453 6463 109101673,
  .shM 8347 8348 9954538,
  .shM 8806 8808 218999836,
  .shM 4973 5789 9954538,
  .shM 7847 7848 209045298,
  .shM 8722 8723 39818152,
  .shM 1536 1537 9954538,
  .shM 6471 6472 29863614,
  .shM 8137 8357 79636304,
  .shM 8814 8817 29863614,
  .shM 1900 3040 9954538,
  .shM 3328 3329 9954538,
  .shM 5913 5914 9954538,
  .shM 6018 6019 29863614,
  .shM 4613 4614 29863614,
  .shM 6670 7125 9954538,
  .shM 4692 5508 9954538,
  .shM 1253 1319 6676624,
  .shM 6254 6814 9954538,
  .shM 4812 4813 8586732,
  .shM 7324 7688 278727064,
  .shM 3889 4858 2032602,
  .shM 7368 7369 9954538,
  .shM 1419 1455 29863614,
  .shM 6389 6390 39818152,
  .shM 8055 8275 69681766,
  .shM 3952 3953 25798410,
  .shM 6977 6978 149318070,
  .shM 8303 8468 99545380,
  .shM 3973 3974 27831012,
  .shM 6978 6999 119454456,
  .shM 8468 8489 89590842,
  .shM 3974 3989 9954538,
  .shM 7014 7469 19909076,
  .shM 8609 8624 69681766,
  .shM 2858 2859 19909076,
  .shM 7014 7024 39818152,
  .shM 8504 8514 9954538,
  .shM 8828 8829 9954538,
  .shM 4974 5790 9954538,
  .shM 7849 8135 29863614,
  .shM 8779 8780 19909076,
  .shM 4007 4008 39818152,
  .shM 7485 7488 19909076,
  .shM 8640 8643 19909076,
  .shM 8847 8848 49772690,
  .shM 6473 6474 9954538,
  .shM 8358 8359 9954538,
  .shM 8818 8819 9954538,
  .force 110 1 [(6293, 5)] 9954538
]

private def certR4S5S2C9 : List DualEntry := [
  .force 20 1 [(6853, 5)] 33928818,
  .force 970 1 [(5613, 5)] 49981162,
  .force 252 2 [(8044, 4)] 900448608,
  .force 268 2 [(7300, 4)] 261890055,
  .force 980 2 [(4791, 4)] 48861144,
  .force 418 2 [(6149, 4)] 178973212,
  .force 489 3 [(7658, 3)] 225231481,
  .force 480 3 [(8456, 3)] 856777674,
  .force 567 3 [(6098, 3)] 324404639,
  .force 534 3 [(6279, 3)] 186997663,
  .force 760 4 [(5938, 2)] 318951893,
  .force 714 4 [(6426, 2)] 209772125,
  .force 716 4 [(6296, 2)] 19909076,
  .force 1003 4 [(2821, 2)] 109499918,
  .force 904 5 [(5805, 1)] 159481080,
  .force 872 5 [(8140, 1)] 62379726,
  .force 884 5 [(6255, 1)] 223273512,
  .force 881 5 [(6440, 1)] 63792432,
  .force 90 1 [(5472, 4), (8729, 1)] 7921936,
  .force 226 1 [(5542, 4), (5913, 1)] 9954538,
  .force 209 1 [(6158, 4), (2633, 1)] 9954538,
  .force 130 1 [(5668, 4), (5801, 1)] 1824130,
  .force 125 1 [(6845, 4), (1727, 1)] 9954538,
  .force 244 1 [(7301, 4), (570, 1)] 14585686,
  .force 116 1 [(5619, 4), (5865, 1)] 9954538,
  .force 40 1 [(6852, 4), (2368, 1)] 19909076,
  .force 148 1 [(5394, 4), (8729, 1)] 2032602,
  .force 215 1 [(5384, 4), (8646, 1)] 9954538,
  .force 249 1 [(6791, 4), (1359, 1)] 9954538,
  .force 80 1 [(5699, 4), (6501, 1)] 2032602,
  .force 79 1 [(5704, 4), (6584, 1)] 21941678,
  .force 840 1 [(4802, 4), (5869, 1)] 9954538,
  .force 138 1 [(5657, 4), (5809, 1)] 2241074,
  .force 171 1 [(5498, 4), (6200, 1)] 3874326,
  .force 82 1 [(5498, 4), (8364, 1)] 4047610,
  .force 160 1 [(5498, 4), (6255, 1)] 2032602,
  .force 250 1 [(7307, 4), (524, 1)] 9954538,
  .force 79 1 [(5732, 4), (6580, 1)] 9954538,
  .force 160 1 [(5493, 4), (6259, 1)] 9954538,
  .force 163 1 [(6171, 4), (2659, 1)] 31896216,
  .force 109 1 [(5657, 4), (5928, 1)] 3069442,
  .force 78 1 [(5699, 4), (7047, 1)] 31896216,
  .force 803 1 [(4884, 4), (6588, 1)] 9954538,
  .force 379 1 [(6791, 4), (399, 1)] 9954538,
  .force 184 1 [(6797, 4), (1674, 1)] 9954538,
  .force 231 1 [(7716, 4), (723, 1)] 9954538,
  .force 116 1 [(5618, 4), (5869, 1)] 3976129,
  .force 191 1 [(6095, 3), (3740, 2)] 19857247,
  .force 59 1 [(7751, 3), (3262, 2)] 46546894,
  .force 215 1 [(4394, 3), (7587, 2)] 9954538,
  .force 75 1 [(4505, 3), (7938, 2)] 14019742,
  .force 212 1 [(4837, 3), (5937, 2)] 9954538,
  .force 57 1 [(7751, 3), (3263, 2)] 9954538,
  .force 643 1 [(3829, 3), (6631, 2)] 9954538,
  .force 167 1 [(6242, 3), (3518, 2)] 9954538,
  .force 200 1 [(7230, 3), (3178, 2)] 10163010,
  .force 210 1 [(4722, 3), (5995, 2)] 5889334,
  .force 183 1 [(6052, 3), (3938, 2)] 31896216,
  .force 224 1 [(4339, 3), (8414, 2)] 2032602,
  .force 225 1 [(6229, 3), (3509, 2)] 2032602,
  .force 169 1 [(4611, 3), (6211, 2)] 21941678,
  .force 565 1 [(6242, 3), (2386, 2)] 1469927,
  .force 17 1 [(6720, 3), (4794, 2)] 9954538,
  .force 202 1 [(4339, 3), (8421, 2)] 17876474,
  .force 173 1 [(4727, 3), (6004, 2)] 19909076,
  .force 641 1 [(3678, 3), (6965, 2)] 19909076,
  .force 152 1 [(4389, 3), (7669, 2)] 11036278,
  .force 213 1 [(4394, 3), (7588, 2)] 4065204,
  .force 145 1 [(4373, 3), (7784, 2)] 41749343,
  .force 99 1 [(4955, 3), (6035, 2)] 3266569,
  .force 221 1 [(6089, 3), (3739, 2)] 29863614,
  .force 129 1 [(4810, 3), (5985, 2)] 20365400,
  .force 147 1 [(6095, 3), (3805, 2)] 2776424,
  .force 15 1 [(7660, 3), (4280, 2)] 2241074,
  .force 212 1 [(7233, 3), (3168, 2)] 44132293,
  .force 9 1 [(5735, 3), (6598, 2)] 2032602,
  .force 457 1 [(6717, 3), (2689, 2)] 10163010,
  .force 526 1 [(6331, 3), (2404, 2)] 9954538,
  .force 108 1 [(4876, 3), (6044, 2)] 19909076,
  .force 456 1 [(7660, 3), (2170, 2)] 9954538,
  .force 77 1 [(4806, 3), (6627, 2)] 9954538,
  .force 526 1 [(7346, 3), (2043, 2)] 9954538,
  .force 120 1 [(8258, 3), (3073, 2)] 5446378,
  .force 74 1 [(4785, 3), (6651, 2)] 9954538,
  .force 167 1 [(4748, 3), (5980, 2)] 2983464,
  .force 194 1 [(8001, 3), (3072, 2)] 15243771,
  .force 188 1 [(6107, 3), (3737, 2)] 54269586,
  .force 129 1 [(4801, 3), (5991, 2)] 15596020,
  .force 172 1 [(6095, 3), (3749, 2)] 31896216,
  .force 186 1 [(6100, 3), (3741, 2)] 23232424,
  .force 221 1 [(7233, 3), (3167, 2)] 39818152,
  .force 110 1 [(4674, 3), (6272, 2)] 3747112,
  .force 641 1 [(3816, 3), (6657, 2)] 9954538,
  .force 457 1 [(6700, 3), (2798, 2)] 5889334,
  .force 18 1 [(5321, 3), (7938, 2)] 9954538,
  .force 199 1 [(6055, 3), (3906, 2)] 16076252,
  .force 164 1 [(7387, 3), (3114, 2)] 19124411,
  .force 736 1 [(3642, 3), (6220, 2)] 9954538,
  .force 224 1 [(4592, 3), (6204, 2)] 9954538,
  .force 57 1 [(6932, 3), (3579, 2)] 9954538,
  .force 110 1 [(6291, 3), (3608, 2)] 20227168,
  .force 379 2 [(6718, 3), (3029, 1)] 11987140,
  .force 827 2 [(3677, 3), (8694, 1)] 9954538,
  .force 408 2 [(5462, 3), (5887, 1)] 19909076,
  .force 370 2 [(5393, 3), (6391, 1)] 9954538,
  .force 407 2 [(5461, 3), (5892, 1)] 37093557,
  .force 262 2 [(7229, 3), (5791, 1)] 9954538,
  .force 387 2 [(5327, 3), (7500, 1)] 5642552,
  .force 827 2 [(3918, 3), (7035, 1)] 7962684,
  .force 316 2 [(5600, 3), (7098, 1)] 9954538,
  .force 488 2 [(7658, 3), (559, 1)] 14836765,
  .force 282 2 [(7659, 3), (3304, 1)] 65616562,
  .force 566 2 [(6103, 3), (1218, 1)] 55976453,
  .force 389 2 [(5272, 3), (8658, 1)] 20877826,
  .force 854 2 [(3826, 3), (5912, 1)] 3971102,
  .force 369 2 [(5408, 3), (6260, 1)] 7921936,
  .force 302 2 [(7994, 3), (2919, 1)] 54437995,
  .force 387 2 [(6242, 3), (3343, 1)] 38348225,
  .force 333 2 [(6329, 3), (3566, 1)] 2344136,
  .force 364 2 [(6103, 3), (3890, 1)] 37931878,
  .force 825 2 [(3773, 3), (7310, 1)] 9954538,
  .force 285 2 [(7708, 3), (3250, 1)] 18715882,
  .force 283 2 [(7659, 3), (3302, 1)] 39818152,
  .force 380 2 [(5486, 3), (5865, 1)] 7921936,
  .force 408 2 [(6142, 3), (3422, 1)] 19909076,
  .force 369 2 [(6087, 3), (3798, 1)] 14019742,
  .force 265 2 [(7240, 3), (5602, 1)] 28605428,
  .force 890 2 [(3716, 3), (5879, 1)] 18084946
]

private def certR4S5S2C10 : List DualEntry := [
  .force 381 2 [(6081, 3), (3696, 1)] 9954538,
  .force 479 2 [(8258, 3), (559, 1)] 63792432,
  .force 383 2 [(6163, 3), (3403, 1)] 9954538,
  .force 388 2 [(5501, 3), (5839, 1)] 621176,
  .force 465 2 [(7752, 3), (848, 1)] 8874230,
  .force 360 2 [(6889, 3), (2934, 1)] 6140475,
  .force 468 2 [(7671, 3), (848, 1)] 20989384,
  .force 387 2 [(5567, 3), (5802, 1)] 5790958,
  .force 558 2 [(6081, 3), (1360, 1)] 9954538,
  .force 301 2 [(4655, 2), (7298, 2)] 5889334,
  .force 712 2 [(2167, 2), (7392, 2)] 31896216,
  .force 401 2 [(4636, 2), (5993, 2)] 29863614,
  .force 355 2 [(4774, 2), (6008, 2)] 16492904,
  .force 658 2 [(2527, 2), (7392, 2)] 49772690,
  .force 382 2 [(4666, 2), (5982, 2)] 32144068,
  .force 301 2 [(4444, 2), (8414, 2)] 2622765,
  .force 382 2 [(4670, 2), (5978, 2)] 23515063,
  .force 382 2 [(4486, 2), (6162, 2)] 29863614,
  .force 359 2 [(4787, 2), (5982, 2)] 11987140,
  .force 675 3 [(7649, 2), (1241, 1)] 9954538,
  .force 501 3 [(7616, 2), (4908, 1)] 1956093,
  .force 545 3 [(5661, 2), (5846, 1)] 19909076,
  .force 558 3 [(5972, 2), (4880, 1)] 19909076,
  .force 546 3 [(5177, 2), (8546, 1)] 29863614,
  .force 532 3 [(8226, 2), (4024, 1)] 9954538,
  .force 558 3 [(5196, 2), (7310, 1)] 9954538,
  .force 504 3 [(7625, 2), (4759, 1)] 21941678,
  .force 557 3 [(6341, 2), (4311, 1)] 9954538,
  .force 726 3 [(6011, 2), (1456, 1)] 31896216,
  .force 867 3 [(2286, 2), (8325, 1)] 19909076,
  .force 868 3 [(2685, 2), (5909, 1)] 39818152,
  .force 673 3 [(7625, 2), (1347, 1)] 6097806,
  .force 713 3 [(6405, 2), (956, 1)] 7947948,
  .force 503 3 [(8006, 2), (4455, 1)] 2032602,
  .force 853 4 [(1495, 1), (8652, 1)] 4636498,
  .force 880 4 [(1484, 1), (5905, 1)] 9954538,
  .force 880 4 [(841, 1), (6985, 1)] 28465437,
  .force 727 4 [(5745, 1), (5896, 1)] 9954538,
  .force 715 4 [(5105, 1), (8304, 1)] 9954538,
  .force 1091 1 [(4841, 4), (5114, 1)] 9954538,
  .force 971 1 [(5658, 4), (969, 1)] 9954538,
  .force 1091 1 [(4842, 4), (5104, 1)] 29446670,
  .force 961 1 [(4752, 4), (5576, 1)] 9954538,
  .force 1407 1 [(5413, 4), (1419, 1)] 9954538,
  .force 1025 1 [(5497, 4), (1283, 1)] 621176,
  .force 967 1 [(3838, 3), (5387, 2)] 7921936,
  .force 958 1 [(5496, 3), (2721, 2)] 2066064,
  .force 958 1 [(5468, 3), (2833, 2)] 9954538,
  .force 967 1 [(5601, 3), (2486, 2)] 39818152,
  .force 965 1 [(3708, 3), (5590, 2)] 7178114,
  .force 960 1 [(5485, 3), (2694, 2)] 9954538,
  .force 960 1 [(3823, 3), (5417, 2)] 7921936,
  .force 1211 1 [(3868, 3), (5221, 2)] 29863614,
  .force 1341 1 [(5316, 3), (2639, 2)] 7921936,
  .force 967 1 [(3695, 3), (5610, 2)] 19909076,
  .force 955 1 [(3786, 3), (5640, 2)] 8038708,
  .force 960 1 [(5617, 3), (2477, 2)] 14373945,
  .force 1330 2 [(3442, 3), (4859, 1)] 9954538,
  .force 990 2 [(4801, 3), (950, 1)] 7412056,
  .force 979 2 [(4728, 3), (1363, 1)] 33679598,
  .force 975 2 [(3777, 3), (4865, 1)] 9954538,
  .force 1107 2 [(3918, 3), (4127, 1)] 9954538,
  .force 987 2 [(3909, 3), (4404, 1)] 9954538,
  .force 1330 2 [(4406, 3), (1426, 1)] 29863614,
  .force 1110 2 [(4795, 3), (721, 1)] 29863614,
  .force 975 2 [(4746, 3), (1426, 1)] 26197891,
  .force 978 2 [(2667, 2), (4679, 2)] 10168041,
  .force 1226 2 [(2781, 2), (4272, 2)] 59727228,
  .force 978 2 [(2546, 2), (4800, 2)] 39818152,
  .force 978 2 [(2693, 2), (4653, 2)] 69681766,
  .force 1226 2 [(2178, 2), (4870, 2)] 19909076,
  .force 988 3 [(2796, 2), (3875, 1)] 19909076,
  .force 990 3 [(2637, 2), (3928, 1)] 29863614,
  .force 990 3 [(2626, 2), (3975, 1)] 9954538,
  .force 1122 3 [(3936, 2), (556, 1)] 9954538,
  .force 990 3 [(2641, 2), (3926, 1)] 23466983,
  .force 990 3 [(3961, 2), (1185, 1)] 9954538,
  .force 988 3 [(3906, 2), (1478, 1)] 3832824
]

def certR4S5Shard2 : List DualEntry :=
  (((certR4S5S2C0 ++ certR4S5S2C1) ++ (certR4S5S2C2 ++ (certR4S5S2C3 ++ certR4S5S2C4))) ++ ((certR4S5S2C5 ++ (certR4S5S2C6 ++ certR4S5S2C7)) ++ (certR4S5S2C8 ++ (certR4S5S2C9 ++ certR4S5S2C10))))

private def certR4S5S3C0 : List DualEntry := [
  .shL 2 1 159481080,
  .shL 3 2 127584864,
  .shL 270 252 554222812,
  .shL 253 252 282433364,
  .shL 632 461 107675788,
  .shL 25 5 63792432,
  .shL 272 271 31896216,
  .shL 495 479 31896216,
  .shL 236 26 63792432,
  .shL 273 255 31896216,
  .shL 804 651 63792432,
  .shL 820 804 31896216,
  .shL 835 682 31896216,
  .shL 446 256 31896216,
  .shL 291 274 31896216,
  .shL 497 481 31896216,
  .shL 1092 972 14436686,
  .shL 1106 986 31896216,
  .shL 447 257 31896216,
  .shL 292 275 492462982,
  .shL 498 308 31896216,
  .shL 837 822 25204291,
  .shL 698 684 107675788,
  .shL 711 698 21941678,
  .shL 29 28 43883356,
  .shL 66 48 68680179,
  .shL 293 292 191377296,
  .shL 499 483 137615911,
  .shL 514 499 31896216,
  .shL 699 685 62931898,
  .shL 141 128 95688648,
  .shL 1121 1001 31896216,
  .shL 724 553 107675788,
  .shL 1329 1317 31896216,
  .shL 67 49 109733260,
  .shL 294 293 159481080,
  .shL 500 499 41927263,
  .shL 339 338 11987140,
  .shL 142 129 4065204,
  .shL 1318 1317 159481080,
  .shL 1134 1122 139572004,
  .shL 889 878 11987140,
  .shL 1485 1419 31896216,
  .shL 450 260 31896216,
  .shL 295 294 95688648,
  .shL 501 500 29940123,
  .shL 840 687 11987140,
  .shL 701 687 59821330,
  .shL 353 340 63792432,
  .shL 365 353 31896216,
  .shL 1331 1330 31896216,
  .shL 1251 1240 31896216,
  .shL 576 566 31896216,
  .shL 1261 1156 63792432,
  .shL 32 31 31896216,
  .shL 279 278 117630326,
  .shL 657 486 127584864,
  .shL 826 810 31896216,
  .shL 841 688 2032602,
  .shL 1111 991 31896216,
  .shL 1004 991 138093056,
  .shL 1320 1319 95688648,
  .shL 1016 1004 127584864,
  .shL 377 376 2032602,
  .shL 1421 1343 223273512,
  .shL 901 891 127584864,
  .shL 1353 1343 223273512,
  .shL 586 577 31896216,
  .shL 1271 1166 31896216,
  .shL 1606 1561 31896216,
  .shL 280 279 53837894,
  .shL 811 810 31896216,
  .shL 689 688 175146213,
  .shL 856 855 31896216,
  .shL 716 715 11987140,
  .shL 157 145 27729601,
  .shL 1242 1137 95688648,
  .shL 892 891 20135651,
  .shL 178 177 106707038,
  .shL 1158 1038 31896216,
  .shL 1553 1498 63792432,
  .shL 911 910 63792432,
  .shL 1441 1432 31896216,
  .shL 595 587 31896216,
  .shL 1280 1272 31896216,
  .shL 1615 1570 63792432,
  .shL 281 280 21941678,
  .shL 659 658 191377296,
  .shL 119 104 63792432,
  .shL 133 119 31896216,
  .shL 993 992 31896216,
  .shL 717 546 31896216,
  .shL 1322 1321 31896216,
  .shL 1243 1138 168417011,
  .shL 740 729 31896216,
  .shL 1489 1423 63792432,
  .shL 903 893 127584864,
  .shL 1355 1264 191377296,
  .shL 398 397 11555448,
  .shL 1168 1159 574131888,
  .shL 1563 1508 63792432,
  .shL 920 912 63792432,
  .shL 1450 1372 350858376,
  .shL 413 203 41902583,
  .shL 1183 1176 31896216,
  .shL 1578 1523 127584864,
  .shL 245 35 31896216,
  .shL 315 299 31896216,
  .shL 844 691 31896216,
  .shL 858 705 63792432,
  .shL 1127 1007 191377296,
  .shL 1139 1019 382754592,
  .shL 580 570 35752948,
  .shL 768 760 95688648,
  .shL 928 921 63792432,
  .shL 16 15 31896216,
  .shL 455 454 21941678,
  .shL 300 283 31896216,
  .shL 106 105 165260794,
  .shL 331 330 21941678,
  .shL 1101 981 31896216,
  .shL 995 994 191377296,
  .shL 1008 1007 31896216,
  .shL 731 719 95688648,
  .shL 1414 1336 31896216,
  .shL 581 571 31896216,
  .shL 761 760 191367029,
  .shL 922 914 159481080
]

private def certR4S5S3C1 : List DualEntry := [
  .shL 929 922 127584864,
  .shL 426 421 104187060,
  .shL 247 37 21941678,
  .shL 91 90 31896216,
  .shL 507 317 15868742,
  .shL 522 521 31896216,
  .shL 346 332 92438944,
  .shL 1116 996 63792432,
  .shL 873 872 30483510,
  .shL 561 549 31896216,
  .shL 1246 1141 31896216,
  .shL 896 895 7921936,
  .shL 906 905 318962160,
  .shL 409 408 12134043,
  .shL 416 409 85197806,
  .shL 612 611 31896216,
  .shL 617 616 63792432,
  .shL 431 427 8771257,
  .shL 457 267 17876474,
  .shL 108 107 5779714,
  .shL 333 332 9643004,
  .shL 1103 1102 31896216,
  .shL 1222 1117 31896216,
  .shL 1010 1009 382754592,
  .shL 372 371 3648260,
  .shL 1142 1141 255169728,
  .shL 897 744 31896216,
  .shL 592 583 63792432,
  .shL 207 206 31896216,
  .shL 423 422 31896216,
  .shL 428 218 272845,
  .shL 432 431 63792432,
  .shL 625 622 223273512,
  .shL 76 75 53837894,
  .shL 303 302 69088673,
  .shL 509 493 63792432,
  .shL 848 833 31896216,
  .shL 862 709 24188272,
  .shL 151 150 31896216,
  .shL 875 862 25803930,
  .shL 373 361 31896216,
  .shL 1143 1142 191377296,
  .shL 745 734 31896216,
  .shL 908 907 63792432,
  .shL 917 916 159481080,
  .shL 925 917 63792432,
  .shL 214 213 31896216,
  .shL 219 218 31896216,
  .shL 223 222 53837894,
  .shL 226 223 21941678,
  .shL 628 438 31896216,
  .shL 269 250 43594116,
  .shL 648 477 95688648,
  .shL 818 665 31896216,
  .shL 970 969 45707486,
  .shL 849 834 31896216,
  .shL 710 709 31896216,
  .shL 152 139 8872798,
  .shL 1012 1011 127584864,
  .shL 564 552 31896216,
  .shL 1249 1144 95688648,
  .shL 746 735 31896216,
  .shL 756 755 63792432,
  .shL 765 756 31896216,
  .shL 926 918 31896216,
  .shL 933 780 31896216,
  .shL 430 429 31896216,
  .shL 624 623 159481080,
  .shL 798 797 63792432,
  .shL 953 952 63792432,
  .shM 5795 5796 39818152,
  .shM 5811 5916 24391224,
  .shM 5917 6477 9954538,
  .shM 6581 7036 17876474,
  .shM 6593 7048 39818152,
  .shM 5799 5813 29863614,
  .shM 5931 6022 79636304,
  .shM 6033 6034 46506121,
  .shM 7490 7491 21778726,
  .shM 6112 6123 39818152,
  .shM 6683 6749 9954538,
  .shM 5919 6479 19909076,
  .shM 6023 6583 49772690,
  .shM 6583 6595 39818152,
  .shM 7127 7128 40026624,
  .shM 6606 7061 9954538,
  .shM 4628 4694 9954538,
  .shM 7503 7569 9954538,
  .shM 6056 6616 19909076,
  .shM 7071 7149 9954538,
  .shM 7579 7865 9954538,
  .shM 6815 7270 39818152,
  .shM 5920 6480 9954538,
  .shM 5945 6505 19909076,
  .shM 6673 6674 9954538,
  .shM 6505 6516 9954538,
  .shM 6047 6125 636308662,
  .shM 6125 6191 69681766,
  .shM 5860 5861 29863614,
  .shM 6617 7072 39818152,
  .shM 3736 4705 19909076,
  .shM 7580 7866 53447885,
  .shM 4759 4760 2032602,
  .shM 7635 7921 9954538,
  .shM 7072 7081 29863614,
  .shM 7081 7159 19909076,
  .shM 6201 6210 9954538,
  .shM 1321 1330 99545380,
  .shM 6256 6265 79636304,
  .shM 8141 8150 19909076,
  .shM 4814 5630 9954538,
  .shM 8150 8195 9954538,
  .shM 5816 5829 123430585,
  .shM 6585 7040 79636304,
  .shM 7040 7052 19909076,
  .shM 7493 7494 19909076,
  .shM 6607 6608 79636304,
  .shM 7141 7505 9954538,
  .shM 7856 7857 9954538,
  .shM 6686 6696 47740088,
  .shM 6696 6762 47740088,
  .shM 1322 2652 9954538,
  .shM 6817 7272 9954538,
  .shM 5071 5191 14493952,
  .shM 6627 7082 19909076,
  .shM 7515 7524 57302865,
  .shM 6762 6771 37785550,
  .shM 2661 3801 126868638
]

private def certR4S5S3C2 : List DualEntry := [
  .shM 7281 7645 9954538,
  .shM 3846 4815 19909076,
  .shM 7326 7690 89590842,
  .shM 4263 5079 9954538,
  .shM 4579 5395 9822575,
  .shM 3680 3688 19909076,
  .shM 7524 7532 37393789,
  .shM 5531 5539 9954538,
  .shM 2661 2669 266048964,
  .shM 6274 6834 61759830,
  .shM 1376 1384 9954538,
  .shM 6274 6319 49772690,
  .shM 7984 8204 109499918,
  .shM 6319 6355 29863614,
  .shM 8204 8240 29863614,
  .shM 5817 5922 9954538,
  .shM 6025 6026 9954538,
  .shM 6495 6507 29863614,
  .shM 7053 7131 29863614,
  .shM 6048 6049 9954538,
  .shM 7142 7506 59727228,
  .shM 5862 5863 9954538,
  .shM 3672 4641 35961420,
  .shM 4641 4707 11295147,
  .shM 7581 7582 9954538,
  .shM 2653 3793 35961420,
  .shM 7922 7923 9954538,
  .shM 4255 4256 1366721,
  .shM 5977 6537 102451250,
  .shM 4649 4650 4278707,
  .shM 7227 7591 9954538,
  .shM 3802 4771 41442309,
  .shM 8151 8152 59727228,
  .shM 4816 5632 9954538,
  .shM 7976 7977 29863614,
  .shM 4264 5080 9954538,
  .shM 5977 5985 49316366,
  .shM 6636 7091 9954538,
  .shM 7532 7533 17484713,
  .shM 7235 7599 7921936,
  .shM 3810 4779 47640779,
  .shM 8152 8160 29863614,
  .shM 6275 6320 69681766,
  .shM 8205 8370 49772690,
  .shM 5640 5676 9954538,
  .shM 8020 8021 49772690,
  .shM 832 2162 9954538,
  .shM 2282 2387 9954538,
  .shM 5992 6552 9954538,
  .shM 6083 6643 9954538,
  .shM 7169 7176 29863614,
  .shM 7176 7242 19909076,
  .shM 7654 7661 9954538,
  .shM 3817 3862 19909076,
  .shM 7297 7342 24015028,
  .shM 2722 2758 9954538,
  .shM 6916 6923 9954538,
  .shM 8248 8413 9954538,
  .shM 7406 7770 19909076,
  .shM 5804 5818 39818152,
  .shM 5936 6027 9954538,
  .shM 6496 6508 9954538,
  .shM 6116 6117 9954538,
  .shM 5959 6519 19909076,
  .shM 6610 6688 117838798,
  .shM 6688 6754 19909076,
  .shM 6619 6620 19909076,
  .shM 6060 6138 9954538,
  .shM 4708 5524 9954538,
  .shM 1324 2654 9954538,
  .shM 7219 7274 22374055,
  .shM 2998 2999 19909076,
  .shM 5872 5873 9954538,
  .shM 6069 6629 9954538,
  .shM 7162 7526 19909076,
  .shM 7162 7228 6405130,
  .shM 4771 4772 13611297,
  .shM 7646 7647 11987140,
  .shM 4772 4817 9954538,
  .shM 7283 7328 98852,
  .shM 8198 8363 9954538,
  .shM 5305 5306 11870368,
  .shM 6077 6637 9954538,
  .shM 6715 7170 19909076,
  .shM 6213 6221 9954538,
  .shM 1333 1341 59727228,
  .shM 7655 7941 390259584,
  .shM 3856 4825 9954538,
  .shM 7655 7700 154008690,
  .shM 2716 2752 57003666,
  .shM 6357 6917 9954538,
  .shM 8371 8407 89590842,
  .shM 4272 5088 9954538,
  .shM 5306 5313 1915830,
  .shM 5397 5404 6480841,
  .shM 4659 4666 3333831,
  .shM 3763 4732 29863614,
  .shM 7607 7893 17876474,
  .shM 6276 6283 69681766,
  .shM 8161 8168 161305210,
  .shM 5603 5648 21916808,
  .shM 7707 7993 9954538,
  .shM 5648 5684 11962270,
  .shM 7707 7743 54463310,
  .shM 3926 3927 9954538,
  .shM 7379 7407 9954538,
  .shM 8442 8562 9954538,
  .shM 4278 5094 9954538,
  .shM 5313 5319 9954538,
  .shM 6090 6650 19909076,
  .shM 6162 6168 49772690,
  .shM 4732 4738 19909076,
  .shM 7249 7613 9954538,
  .shM 4787 4793 29863614,
  .shM 7662 7668 9954538,
  .shM 3824 3869 87975184,
  .shM 7343 7349 9954538,
  .shM 1429 1435 9954538,
  .shM 6364 6370 9954538,
  .shM 8035 8255 19909076,
  .shM 3905 3933 48157032,
  .shM 8035 8063 13734761,
  .shM 3933 3954 28247956,
  .shM 7777 7798 9954538,
  .shM 5819 5924 9954538,
  .shM 6496 6497 2445306,
  .shM 6039 6040 35961420,
  .shM 6040 6118 19909076
]

private def certR4S5S3C3 : List DualEntry := [
  .shM 6509 6520 9954538,
  .shM 5438 5449 54970031,
  .shM 7507 7508 3856732,
  .shM 7573 7574 19909076,
  .shM 5449 5459 15151879,
  .shM 5459 5525 19909076,
  .shM 2655 3795 39818152,
  .shM 7870 7925 19909076,
  .shM 6070 6630 7921936,
  .shM 7526 7527 9954538,
  .shM 1325 1334 253279021,
  .shM 6828 6829 19909076,
  .shM 1334 1379 9954538,
  .shM 5589 5634 833888,
  .shM 7934 7979 9954538,
  .shM 5986 5987 3605987,
  .shM 6638 7093 9954538,
  .shM 7171 7535 9954538,
  .shM 1334 1342 223415407,
  .shM 6782 6837 3814063,
  .shM 1387 2717 9954538,
  .shM 6322 6882 9954538,
  .shM 8371 8372 9954538,
  .shM 5642 5678 9954538,
  .shM 8022 8023 19909076,
  .shM 3015 3168 5640397,
  .shM 5208 5209 19909076,
  .shM 6645 7100 9954538,
  .shM 6782 6789 16095013,
  .shM 3812 3819 9954538,
  .shM 1349 1394 9954538,
  .shM 7994 8214 19909076,
  .shM 4862 4869 9954538,
  .shM 7708 7744 39818152,
  .shM 1430 1458 19909076,
  .shM 6925 6953 19909076,
  .shM 8415 8443 9954538,
  .shM 4279 5095 9954538,
  .shM 5894 5895 19909076,
  .shM 6085 6091 19909076,
  .shM 4595 4673 9954538,
  .shM 7542 7548 9954538,
  .shM 7608 7614 10264421,
  .shM 7299 7305 19909076,
  .shM 2685 2730 9954538,
  .shM 6290 6335 19909076,
  .shM 7994 8000 140719804,
  .shM 3906 4875 9954538,
  .shM 8000 8036 100901652,
  .shM 3934 4903 19909076,
  .shM 8064 8284 19909076,
  .shM 4924 5740 9954538,
  .shM 8284 8305 9954538,
  .shM 195 385 228954374,
  .shM 709 2039 59727228,
  .shM 3315 4284 9954538,
  .shM 1070 2400 47421996,
  .shM 1070 1161 117473683,
  .shM 6096 6656 49772690,
  .shM 4678 5494 8053899,
  .shM 1305 2635 9954538,
  .shM 6174 6240 5808566,
  .shM 6850 6855 19909076,
  .shM 5655 5660 8441942,
  .shM 7355 7719 19909076,
  .shM 3875 3911 9954538,
  .shM 8256 8261 9954538,
  .shM 4908 5724 9954538,
  .shM 8449 8454 9954538,
  .shM 6985 7440 18510899,
  .shM 8658 8679 39818152,
  .shM 8610 8694 12847674,
  .shM 6484 6485 29863614,
  .shM 6029 6589 129815671,
  .shM 6029 6041 9954538,
  .shM 7134 7498 9954538,
  .shM 5449 5450 9954538,
  .shM 6195 6196 9954538,
  .shM 7575 7861 9954538,
  .shM 5971 6062 7921936,
  .shM 6139 6140 9954538,
  .shM 5460 5526 9954538,
  .shM 1326 2656 9954538,
  .shM 6766 6821 9954538,
  .shM 5874 5875 11987140,
  .shM 4653 5469 19909076,
  .shM 5469 5535 9954538,
  .shM 1326 1335 39818152,
  .shM 6830 7285 13910122,
  .shM 2710 3850 9954538,
  .shM 7285 7330 9954538,
  .shM 5875 5883 2032602,
  .shM 5308 5399 9954538,
  .shM 4661 5477 9954538,
  .shM 3750 3758 8520689,
  .shM 1335 1343 19909076,
  .shM 7935 7943 19909076,
  .shM 4782 4827 19909076,
  .shM 7657 7702 49772690,
  .shM 2753 2754 19909076,
  .shM 6359 6919 9954538,
  .shM 8373 8409 88289613,
  .shM 955 2285 38003116,
  .shM 2285 2390 28048578,
  .shM 2390 2481 8139502,
  .shM 7094 7101 19909076,
  .shM 6724 7179 89590842,
  .shM 6724 6790 9954538,
  .shM 2673 2680 29863614,
  .shM 7664 7950 179181684,
  .shM 4789 4834 40050532,
  .shM 7300 7345 62799295,
  .shM 2754 2761 9954538,
  .shM 7345 7381 19909076,
  .shM 1459 2789 9954538,
  .shM 6926 6954 29863614,
  .shM 8416 8444 69681766,
  .shM 841 2171 18510899,
  .shM 3311 3431 7702162,
  .shM 4400 4505 5889334,
  .shM 6092 6652 9954538,
  .shM 6724 6730 29863614,
  .shM 6730 6796 9954538,
  .shM 4795 5611 19909076,
  .shM 7956 8176 61076538,
  .shM 5611 5656 9954538,
  .shM 8176 8221 51122000,
  .shM 7386 7387 784665
]

private def certR4S5S3C4 : List DualEntry := [
  .shM 1464 1465 9954538,
  .shM 7751 7779 9954538,
  .shM 8648 8654 9954538,
  .shM 6400 6421 19165254,
  .shM 8086 8306 19909076,
  .shM 195 196 434854512,
  .shM 709 710 119454456,
  .shM 846 2176 9954538,
  .shM 2296 3436 19909076,
  .shM 6006 6566 9954538,
  .shM 6006 6097 124150589,
  .shM 4679 5495 9954538,
  .shM 2570 2636 9954538,
  .shM 7190 7256 8702810,
  .shM 4800 5616 19909076,
  .shM 4800 4845 5865426,
  .shM 8386 8391 31212924,
  .shM 6372 6377 41824742,
  .shM 8546 8547 19909076,
  .shM 7392 7420 71714368,
  .shM 4930 5746 27787435,
  .shM 8310 8311 9954538,
  .shM 2821 2836 89590842,
  .shM 6440 6441 134552298,
  .shM 8325 8326 59727228,
  .shM 8785 8786 39818152,
  .shM 1887 1891 179181684,
  .shM 4149 4153 9954538,
  .shM 2180 2300 59727228,
  .shM 2401 2405 119454456,
  .shM 6010 6570 9954538,
  .shM 5330 5421 8338880,
  .shM 2570 2574 59727228,
  .shM 6179 6739 40080390,
  .shM 2574 2640 9954538,
  .shM 6245 6805 19909076,
  .shM 2691 2695 137747874,
  .shM 6856 6860 39818152,
  .shM 1365 1410 29863614,
  .shM 6341 6345 9954538,
  .shM 8010 8230 9954538,
  .shM 4881 4885 9954538,
  .shM 7756 7760 51341774,
  .shM 1446 1474 9954538,
  .shM 4909 4913 9954538,
  .shM 7760 7788 9954538,
  .shM 8579 8663 9954538,
  .shM 6986 6990 19909076,
  .shM 8459 8480 229206885,
  .shM 2836 2840 69681766,
  .shM 6445 7005 9954538,
  .shM 8491 8495 39818152,
  .shM 1520 2850 9954538,
  .shM 6455 7015 9954538,
  .shM 8495 8505 29863614,
  .shM 8800 8820 9954538,
  .shM 6485 6486 19909076,
  .shM 6030 6590 9954538,
  .shM 5939 5951 69681766,
  .shM 1185 2515 9954538,
  .shM 5846 5857 9954538,
  .shM 6053 6613 129408994,
  .shM 7146 7510 9954538,
  .shM 6757 7212 107467316,
  .shM 5972 6532 9954538,
  .shM 1206 2536 9954538,
  .shM 4645 4711 9954538,
  .shM 7862 7872 37785550,
  .shM 4766 5582 2724595,
  .shM 7586 7641 9954538,
  .shM 4484 4485 9954538,
  .shM 6632 7087 9954538,
  .shM 6710 7165 9954538,
  .shM 7231 7595 19909076,
  .shM 4774 4775 22382238,
  .shM 7935 7936 59727228,
  .shM 5591 5636 9954538,
  .shM 7936 7981 9954538,
  .shM 5301 5309 9954538,
  .shM 6640 7095 47740088,
  .shM 2618 2619 8035039,
  .shM 1336 1344 39818152,
  .shM 6839 7294 5571242,
  .shM 3814 3859 139363532,
  .shM 7294 7339 9954538,
  .shM 1389 1425 19909076,
  .shM 6324 6360 159272608,
  .shM 8025 8245 49772690,
  .shM 2030 3170 9954538,
  .shM 1061 2391 37785550,
  .shM 2391 2482 9954538,
  .shM 1230 2560 9954538,
  .shM 6725 7180 29863614,
  .shM 1350 1351 29219499,
  .shM 6286 6846 3236836,
  .shM 2719 2726 9954538,
  .shM 7703 7710 4383296,
  .shM 4870 4871 19909076,
  .shM 7382 7746 29863614,
  .shM 1460 2790 9954538,
  .shM 6395 6955 19909076,
  .shM 8280 8445 9954538,
  .shM 706 2036 9954538,
  .shM 5096 5097 9954538,
  .shM 3536 3537 9954538,
  .shM 3627 3628 24937876,
  .shM 2566 3706 11987140,
  .shM 4740 4741 9954538,
  .shM 2632 2687 9954538,
  .shM 1357 1402 19909076,
  .shM 8381 8387 9954538,
  .shM 8037 8038 17876474,
  .shM 5693 5721 19909076,
  .shM 8066 8286 19909076,
  .shM 1466 1487 9954538,
  .shM 5721 5742 9954538,
  .shM 7780 7801 19909076,
  .shM 8655 8676 39818152,
  .shM 1887 1888 428879022,
  .shM 2041 2177 89590842,
  .shM 3317 3437 39818152,
  .shM 3437 3542 19909076,
  .shM 2492 2493 29863614,
  .shM 2570 2571 37884402,
  .shM 4746 5562 4256213,
  .shM 1361 1362 23164145,
  .shM 7962 8182 9954538,
  .shM 6297 6342 97721250
]

private def certR4S5S3C5 : List DualEntry := [
  .shM 8006 8007 19909076,
  .shM 5662 5698 17389356,
  .shM 8042 8043 46230387,
  .shM 5698 5726 18620296,
  .shM 8263 8291 26321311,
  .shM 3961 3962 49772690,
  .shM 6987 7442 9954538,
  .shM 8576 8597 9954538,
  .shM 3962 3977 19909076,
  .shM 7456 7457 9954538,
  .shM 8492 8612 179181684,
  .shM 201 391 149318070,
  .shM 714 715 99545380,
  .shM 2177 2181 79636304,
  .shM 2181 2301 9954538,
  .shM 1072 1076 19909076,
  .shM 6007 6011 27831012,
  .shM 3637 4606 9954538,
  .shM 1244 1245 9954538,
  .shM 6179 6180 4433895,
  .shM 3777 3781 5889334,
  .shM 7907 7911 9954538,
  .shM 4801 4805 13053538,
  .shM 6861 7316 9954538,
  .shM 2696 2741 39818152,
  .shM 7357 7361 69681766,
  .shM 8395 8396 11303848,
  .shM 6378 6382 9954538,
  .shM 8011 8047 9954538,
  .shM 1447 1475 9954538,
  .shM 6406 6410 282811471,
  .shM 8291 8295 161440172,
  .shM 3962 3966 19909076,
  .shM 7425 7446 29863614,
  .shM 8316 8481 195492825,
  .shM 8685 8741 378272444,
  .shM 5751 5766 8130408,
  .shM 8096 8111 169227146,
  .shM 8700 8756 119454456,
  .shM 4959 4960 9954538,
  .shM 7471 7835 9954538,
  .shM 8700 8710 29863614,
  .shM 391 394 29863614,
  .shM 715 718 69681766,
  .shM 2181 2184 29863614,
  .shM 2184 2304 9954538,
  .shM 3444 3549 29863614,
  .shM 1167 1170 9954538,
  .shM 6102 6105 9954538,
  .shM 3718 4687 19909076,
  .shM 7559 7562 9954538,
  .shM 6183 6249 19909076,
  .shM 2696 2699 48157032,
  .shM 6861 6864 9954538,
  .shM 2741 2744 29863614,
  .shM 6906 6909 29863614,
  .shM 8234 8399 19909076,
  .shM 6349 6385 9954538,
  .shM 8050 8270 49772690,
  .shM 3920 3948 71929879,
  .shM 6973 7428 29863614,
  .shM 8580 8583 199090760,
  .shM 3948 3969 61975341,
  .shM 7446 7449 19909076,
  .shM 8484 8604 59727228,
  .shM 3969 3984 99545380,
  .shM 7449 7464 9954538,
  .shM 8604 8619 49772690,
  .shM 2851 2854 19909076,
  .shM 7009 7019 79636304,
  .shM 8499 8509 9954538,
  .shM 8804 8824 79636304,
  .shM 6459 6465 9954538,
  .shM 8344 8350 19909076,
  .shM 8804 8810 9954538,
  .shM 1575 1592 9954538,
  .shM 3072 4041 19909076,
  .shM 3343 4312 39818152,
  .shM 3357 4326 9954538,
  .shM 3114 4083 9954538,
  .shM 5822 5835 31929678,
  .shM 2426 3566 7610402,
  .shM 7045 7046 40224829,
  .shM 4351 5167 9954538,
  .shM 5940 5952 9954538,
  .shM 5272 5363 39413017,
  .shM 4547 4625 9954538,
  .shM 2973 2984 8173077,
  .shM 4362 5178 19909076,
  .shM 2358 2449 19909076,
  .shM 3589 3667 14874007,
  .shM 2527 2593 19909076,
  .shM 6198 6758 19909076,
  .shM 3147 4116 9954538,
  .shM 5178 5188 9954538,
  .shM 2368 2459 9954538,
  .shM 6624 6702 6097806,
  .shM 3743 4712 9954538,
  .shM 3798 4767 4065204,
  .shM 4252 4261 47528723,
  .shM 5868 5877 19909076,
  .shM 6073 6633 19909076,
  .shM 2546 2612 19909076,
  .shM 7873 7882 7921936,
  .shM 6271 6272 6207426,
  .shM 1381 1382 9954538,
  .shM 5592 5637 9954538,
  .shM 7937 7982 39818152,
  .shM 3292 3300 5518210,
  .shM 2377 2385 29863614,
  .shM 5990 6550 9954538,
  .shM 6081 6641 49772690,
  .shM 5471 5479 9954538,
  .shM 6159 6225 29863614,
  .shM 3814 3815 39818152,
  .shM 2675 2720 9954538,
  .shM 6840 6885 19909076,
  .shM 8210 8375 59727228,
  .shM 6885 6921 9954538,
  .shM 8245 8246 39818152,
  .shM 1707 1878 4065204,
  .shM 3427 4396 9954538,
  .shM 3532 3623 4925738,
  .shM 6719 6726 9954538,
  .shM 6225 6232 59727228,
  .shM 3821 3822 48157032,
  .shM 7952 8172 9954538,
  .shM 4836 5652 28952068
]

private def certR4S5S3C6 : List DualEntry := [
  .shM 7990 7997 9954538,
  .shM 3867 3903 9954538,
  .shM 7711 7747 29863614,
  .shM 2763 2791 19909076,
  .shM 6956 7411 136446645,
  .shM 8538 8566 9954538,
  .shM 3177 4146 9954538,
  .shM 2292 2293 9954538,
  .shM 6557 6563 9954538,
  .shM 6648 6654 9954538,
  .shM 4598 4676 6348551,
  .shM 7187 7551 9954538,
  .shM 7616 7617 9954538,
  .shM 3822 3828 16260816,
  .shM 7958 8178 35752948,
  .shM 4841 4842 2032602,
  .shM 7717 8003 23974280,
  .shM 2763 2769 19909076,
  .shM 7752 7753 9954538,
  .shM 1439 1467 16243353,
  .shM 6934 6962 19909076,
  .shM 8446 8452 46855803,
  .shM 3937 3958 9954538,
  .shM 7437 7438 9954538,
  .shM 8473 8593 89590842,
  .shM 1717 1718 46627530,
  .shM 3317 3318 229579790,
  .shM 3318 3438 110125334,
  .shM 3438 3543 39818152,
  .shM 3633 3634 49772690,
  .shM 2571 2572 5988186,
  .shM 1242 1308 29863614,
  .shM 7258 7622 19909076,
  .shM 7313 7677 59727228,
  .shM 6342 6343 9954538,
  .shM 8183 8228 9954538,
  .shM 3914 4883 14019742,
  .shM 8044 8264 49772690,
  .shM 3914 3942 19909076,
  .shM 7394 7422 666954046,
  .shM 8457 8577 9954538,
  .shM 5727 5748 19909076,
  .shM 8072 8093 79636304,
  .shM 8682 8738 19909076,
  .shM 5748 5763 9954538,
  .shM 8093 8108 59727228,
  .shM 8738 8753 9954538,
  .shM 559 563 29863614,
  .shM 2046 3186 9954538,
  .shM 4287 4291 9954538,
  .shM 5226 5227 11323414,
  .shM 4512 4516 129408994,
  .shM 3634 3638 9954538,
  .shM 1242 1246 9954538,
  .shM 6177 6181 53001402,
  .shM 1308 1312 9954538,
  .shM 6247 6807 19909076,
  .shM 2693 2697 49772690,
  .shM 7317 7681 69681766,
  .shM 4847 4851 9954538,
  .shM 7726 8012 39818152,
  .shM 4883 4887 38197463,
  .shM 6383 6943 9954538,
  .shM 8268 8433 49772690,
  .shM 6967 6971 95005192,
  .shM 8457 8461 9954538,
  .shM 3967 4936 29863614,
  .shM 8076 8097 19909076,
  .shM 8741 8742 19909076,
  .shM 5752 5767 59727228,
  .shM 8108 8112 9954538,
  .shM 8742 8757 9954538,
  .shM 4951 4961 19314957,
  .shM 7472 7836 39818152,
  .shM 8627 8711 119454456,
  .shM 392 395 79636304,
  .shM 718 719 9954538,
  .shM 2184 2185 9954538,
  .shM 2302 2305 9954538,
  .shM 1079 1080 29863614,
  .shM 1080 1171 19909076,
  .shM 6103 6106 103862869,
  .shM 4610 4688 39818152,
  .shM 7199 7563 29863614,
  .shM 4688 4754 29863614,
  .shM 7563 7629 19909076,
  .shM 4754 4809 19909076,
  .shM 7320 7684 9954538,
  .shM 3840 3885 9954538,
  .shM 7320 7365 45171121,
  .shM 1415 1451 32861426,
  .shM 6383 6386 78376326,
  .shM 8051 8271 258817988,
  .shM 3921 3949 29863614,
  .shM 6974 7429 19909076,
  .shM 8556 8584 19909076,
  .shM 4936 4939 19909076,
  .shM 7450 7814 9954538,
  .shM 8605 8689 89590842,
  .shM 4951 4954 9954538,
  .shM 7465 7829 69681766,
  .shM 8703 8704 39818152,
  .shM 3995 4964 9954538,
  .shM 7465 7475 288681602,
  .shM 8510 8630 109499918,
  .shM 1530 1531 39818152,
  .shM 6460 6466 9954538,
  .shM 8131 8351 89590842,
  .shM 8805 8811 19909076,
  .shM 1896 1898 39818152,
  .shM 721 857 9954538,
  .shM 2187 2307 9954538,
  .shM 4519 4521 9954538,
  .shM 3641 3643 19909076,
  .shM 6108 6668 19909076,
  .shM 4688 4690 9954538,
  .shM 7201 7565 85193598,
  .shM 6186 6252 29863614,
  .shM 2700 2702 32588209,
  .shM 6865 6867 93988086,
  .shM 7972 8192 109499918,
  .shM 4854 4856 9954538,
  .shM 7365 7367 15307507,
  .shM 2747 2783 9954538,
  .shM 6386 6388 48512712,
  .shM 8237 8273 9954538,
  .shM 4892 4920 9954538,
  .shM 6976 7431 45232502
]

private def certR4S5S3C7 : List DualEntry := [
  .shM 8464 8466 9954538,
  .shM 3951 3972 9954538,
  .shM 6995 6997 19909076,
  .shM 8485 8487 79636304,
  .shM 3985 3987 19909076,
  .shM 7452 7467 9954538,
  .shM 8502 8622 9954538,
  .shM 2855 2857 29863614,
  .shM 6462 7022 9954538,
  .shM 8347 8512 29863614,
  .shM 8825 8827 9954538,
  .shM 4972 5788 9954538,
  .shM 8127 8133 29863614,
  .shM 8776 8778 59727228,
  .shM 2866 4006 19909076,
  .shM 7847 7850 49772690,
  .shM 8722 8725 9954538,
  .shM 8846 8850 9954538,
  .shM 2887 2904 29863614,
  .shM 4042 4178 19909076,
  .shM 2084 2204 9954538,
  .shM 4057 4071 9465762,
  .shM 2218 3358 11987140,
  .shM 3358 3463 9954538,
  .shM 4219 4220 38909897,
  .shM 2323 2336 9746066,
  .shM 6488 6501 17716579,
  .shM 5941 6032 9954538,
  .shM 4232 5048 29863614,
  .shM 4456 4457 743822,
  .shM 7047 7059 23814385,
  .shM 6044 6122 9954538,
  .shM 4242 4243 9954538,
  .shM 4467 4468 19909076,
  .shM 4559 5375 4511087,
  .shM 2527 2528 19909076,
  .shM 6133 6693 9954538,
  .shM 6133 6199 11512405,
  .shM 1684 1855 19909076,
  .shM 5068 5069 9954538,
  .shM 1129 1130 19909076,
  .shM 2528 2538 9954538,
  .shM 2594 2604 9867475,
  .shM 6769 7224 17262403,
  .shM 4713 4768 9954538,
  .shM 7928 7929 9954538,
  .shM 4382 5198 9954538,
  .shM 5982 5983 14267594,
  .shM 2546 2547 19909076,
  .shM 7166 7167 19909076,
  .shM 5472 5538 19389070,
  .shM 4722 4777 19909076,
  .shM 7288 7652 35752948,
  .shM 3852 3853 9954538,
  .shM 6878 7333 9954538,
  .shM 180 181 38226402,
  .shM 3157 3165 9954538,
  .shM 3301 3421 19153952,
  .shM 4494 4495 9954538,
  .shM 2477 3617 9954538,
  .shM 7538 7539 9954538,
  .shM 7241 7605 9954538,
  .shM 7660 7946 19909076,
  .shM 3861 4830 9954538,
  .shM 7660 7705 69681766,
  .shM 3896 3897 19909076,
  .shM 6922 7377 9954538,
  .shM 8412 8532 9954538,
  .shM 2167 2168 19909076,
  .shM 5892 5893 9954538,
  .shM 5998 6558 19909076,
  .shM 1154 1232 28110386,
  .shM 6160 6167 39818152,
  .shM 2627 2628 31409098,
  .shM 1298 1353 8201310,
  .shM 6848 7303 9954538,
  .shM 2683 2728 7245703,
  .shM 7667 7712 9954538,
  .shM 2763 2764 9954538,
  .shM 6333 6369 29863614,
  .shM 8253 8254 49772690,
  .shM 3904 3932 9954538,
  .shM 7411 7412 9954538,
  .shM 8539 8567 19909076,
  .shM 4283 5099 9572847,
  .shM 6558 6564 9954538,
  .shM 6655 7110 29863614,
  .shM 6095 6173 19909076,
  .shM 2628 2634 4254319,
  .shM 7612 7618 9954538,
  .shM 7309 7673 139363532,
  .shM 3829 3874 9954538,
  .shM 7718 8004 9954538,
  .shM 5659 5695 29863614,
  .shM 7754 8040 9954538,
  .shM 3910 3938 23765808,
  .shM 7417 7418 9954538,
  .shM 8572 8573 29863614,
  .shM 4907 4928 9954538,
  .shM 7439 7803 29863614,
  .shM 8657 8678 9954538,
  .shM 559 560 130434489,
  .shM 3183 4152 9954538,
  .shM 4288 4408 9954538,
  .shM 4512 4513 9954538,
  .shM 5415 5420 1919499,
  .shM 2495 2573 545814,
  .shM 1308 1309 9954538,
  .shM 7259 7623 49772690,
  .shM 7678 7964 19909076,
  .shM 8009 8229 69681766,
  .shM 6380 6940 9954538,
  .shM 8394 8430 49772690,
  .shM 4884 4912 9954538,
  .shM 7423 7787 151976088,
  .shM 8578 8662 9954538,
  .shM 6408 6429 19909076,
  .shM 8094 8314 122112474,
  .shM 1508 1509 29863614,
  .shM 6429 6444 9954538,
  .shM 8109 8329 29863614,
  .shM 8788 8789 9954538,
  .shM 1893 1894 19909076,
  .shM 4155 4156 9954538,
  .shM 5104 5108 19492132,
  .shM 5108 5228 9537594,
  .shM 4516 4517 19909076,
  .shM 2495 2499 9954538
]

private def certR4S5S3C8 : List DualEntry := [
  .shM 1243 1247 29863614,
  .shM 7119 7197 9954538,
  .shM 6244 6248 140629489,
  .shM 1313 1368 9954538,
  .shM 6303 6863 9954538,
  .shM 1412 1413 19909076,
  .shM 6303 6348 64816806,
  .shM 7727 8013 9954538,
  .shM 3918 3919 9954538,
  .shM 8048 8049 29863614,
  .shM 1476 1477 11471344,
  .shM 7399 7427 59727228,
  .shM 8554 8582 99545380,
  .shM 3964 3968 9954538,
  .shM 7448 7812 39818152,
  .shM 8686 8687 9954538,
  .shM 4937 4952 9954538,
  .shM 7463 7827 39818152,
  .shM 8618 8702 22567094,
  .shM 2852 2853 9954538,
  .shM 7008 7018 9954538,
  .shM 8343 8508 39818152,
  .shM 8822 8823 9954538,
  .shM 1896 1897 79636304,
  .shM 720 856 39818152,
  .shM 856 976 29863614,
  .shM 976 1081 9954538,
  .shM 2501 2502 19909076,
  .shM 1249 1250 29863614,
  .shM 6745 7200 9954538,
  .shM 6248 6251 110765875,
  .shM 1316 1371 9954538,
  .shM 7685 7971 29863614,
  .shM 5668 5671 3856732,
  .shM 7730 8016 79636304,
  .shM 4855 4891 11987140,
  .shM 7763 7766 19909076,
  .shM 1479 1480 9954538,
  .shM 6975 7430 59727228,
  .shM 8582 8585 59727228,
  .shM 6415 6436 168828901,
  .shM 8101 8321 19909076,
  .shM 1513 1516 9954538,
  .shM 7465 7466 29863614,
  .shM 8501 8621 9954538,
  .shM 2855 2856 9954538,
  .shM 7011 7021 50170935,
  .shM 8346 8511 69681766,
  .shM 8806 8826 9954538,
  .shM 5786 5787 9954538,
  .shM 8126 8132 9954538,
  .shM 8771 8777 29863614,
  .shM 397 398 19909076,
  .shM 721 722 9954538,
  .shM 3192 3328 5416088,
  .shM 3446 3448 8921746,
  .shM 4520 4522 19909076,
  .shM 4611 4613 59727228,
  .shM 1174 1252 9954538,
  .shM 6669 6747 49772690,
  .shM 4755 4757 9954538,
  .shM 7268 7632 21175033,
  .shM 3843 4812 4273676,
  .shM 7321 7323 38552195,
  .shM 1373 1418 9954538,
  .shM 6351 6353 39818152,
  .shM 8018 8238 19909076,
  .shM 4891 4893 14019742,
  .shM 7766 7768 9954538,
  .shM 1454 1482 4065204,
  .shM 6949 6977 238908912,
  .shM 8302 8467 19909076,
  .shM 6436 6438 158874363,
  .shM 8103 8323 19909076,
  .shM 1517 1518 9954538,
  .shM 6438 6453 138965287,
  .shM 8323 8338 9954538,
  .shM 8796 8798 9954538,
  .shM 6463 7023 69681766,
  .shM 8503 8513 19909076,
  .shM 8808 8828 159272608,
  .shM 6463 6469 29465369,
  .shM 7848 8134 19909076,
  .shM 8773 8779 29863614,
  .shM 2864 2867 9954538,
  .shM 7029 7032 29863614,
  .shM 8357 8522 49772690,
  .shM 8834 8837 29863614,
  .shM 2052 2053 9954538,
  .shM 4297 4298 9954538,
  .shM 979 1084 11987140,
  .shM 6019 6579 9954538,
  .shM 5429 5430 9954538,
  .shM 1175 1253 16631162,
  .shM 6110 6188 39818152,
  .shM 3788 3789 19909076,
  .shM 7268 7269 29863614,
  .shM 5628 5629 9954538,
  .shM 7688 7974 39818152,
  .shM 4857 4858 27831012,
  .shM 7688 7733 228954374,
  .shM 2784 2785 9954538,
  .shM 6390 6950 19909076,
  .shM 8275 8440 59727228,
  .shM 3953 4922 15843872,
  .shM 6978 7433 19909076,
  .shM 8560 8588 39818152,
  .shM 3974 4943 7921936,
  .shM 6999 7454 39818152,
  .shM 8489 8609 79636304,
  .shM 4957 4958 19909076,
  .shM 7469 7833 9954538,
  .shM 8624 8708 49772690,
  .shM 2859 3999 9954538,
  .shM 7024 7479 19909076,
  .shM 8624 8634 9954538,
  .shM 1534 1535 9954538,
  .shM 6469 6470 9954538,
  .shM 8135 8355 19909076,
  .shM 8780 8815 9954538,
  .shM 4974 4977 19909076,
  .shM 7849 7852 19909076,
  .shM 8724 8727 19909076,
  .shM 8848 8852 29863614,
  .shM 7033 7034 9954538,
  .shM 8523 8524 9954538,
  .shM 8838 8839 9954538,
  .force 0 1 [(7359, 5)] 500384918
]

private def certR4S5S3C9 : List DualEntry := [
  .force 10 1 [(6859, 5)] 327233797,
  .force 100 1 [(6299, 5)] 462998326,
  .force 414 2 [(6151, 4)] 133663313,
  .force 436 2 [(6147, 4)] 255169728,
  .force 1420 2 [(4512, 4)] 159481080,
  .force 384 2 [(6164, 4)] 206333988,
  .force 570 3 [(6080, 3)] 67649164,
  .force 483 3 [(7785, 3)] 169512127,
  .force 991 3 [(3832, 3)] 201885488,
  .force 573 3 [(6077, 3)] 223273512,
  .force 1028 4 [(2401, 2)] 318962160,
  .force 1253 4 [(1887, 2)] 637924320,
  .force 687 4 [(8091, 2)] 312779717,
  .force 741 4 [(5980, 2)] 63792432,
  .force 895 5 [(5860, 1)] 39818152,
  .force 914 5 [(5795, 1)] 49772690,
  .force 905 5 [(5800, 1)] 522357771,
  .force 1017 5 [(1505, 1)] 159481080,
  .force 80 1 [(5668, 4), (6535, 1)] 9954538,
  .force 160 1 [(6160, 4), (2814, 1)] 9954538,
  .force 824 1 [(4807, 4), (5975, 1)] 881392,
  .force 205 1 [(6160, 4), (2629, 1)] 9954538,
  .force 34 1 [(6846, 4), (2414, 1)] 9954538,
  .force 80 1 [(5732, 4), (6489, 1)] 9954538,
  .force 159 1 [(5480, 4), (6420, 1)] 9954538,
  .force 209 1 [(6225, 4), (2289, 1)] 19909076,
  .force 239 1 [(6797, 4), (1419, 1)] 19909076,
  .force 211 1 [(5553, 4), (5854, 1)] 9954538,
  .force 180 1 [(5558, 4), (5859, 1)] 7834873,
  .force 210 1 [(6786, 4), (1704, 1)] 16052344,
  .force 202 1 [(5471, 4), (6419, 1)] 4141713,
  .force 160 1 [(5420, 4), (7920, 1)] 9954538,
  .force 220 1 [(6225, 4), (2282, 1)] 19909076,
  .force 40 1 [(7352, 4), (1808, 1)] 9954538,
  .force 39 1 [(6852, 4), (2369, 1)] 19909076,
  .force 198 1 [(5394, 4), (8084, 1)] 6174315,
  .force 519 1 [(6846, 4), (209, 1)] 4685100,
  .force 250 1 [(6784, 4), (1488, 1)] 5808566,
  .force 138 1 [(6897, 4), (1624, 1)] 9954538,
  .force 126 1 [(5732, 4), (5797, 1)] 28039484,
  .force 228 1 [(6223, 4), (2288, 1)] 11987140,
  .force 39 1 [(7716, 4), (1747, 1)] 33720346,
  .force 130 1 [(5663, 4), (5809, 1)] 9954538,
  .force 165 1 [(5564, 4), (5874, 1)] 9954538,
  .force 139 1 [(7352, 4), (1557, 1)] 30814476,
  .force 139 1 [(6897, 4), (1623, 1)] 9954538,
  .force 111 1 [(6337, 4), (2309, 1)] 9954538,
  .force 113 1 [(4397, 3), (8006, 2)] 2464979,
  .force 62 1 [(4855, 3), (6714, 2)] 54833656,
  .force 71 1 [(4940, 3), (6594, 2)] 49981162,
  .force 191 1 [(4412, 3), (7581, 2)] 7921936,
  .force 221 1 [(6218, 3), (3528, 2)] 59727228,
  .force 149 1 [(4373, 3), (7778, 2)] 9954538,
  .force 14 1 [(5756, 3), (6594, 2)] 19909076,
  .force 64 1 [(4848, 3), (6639, 2)] 1036840,
  .force 168 1 [(4390, 3), (7620, 2)] 4065204,
  .force 697 1 [(3941, 3), (5964, 2)] 19909076,
  .force 9 1 [(5728, 3), (6601, 2)] 29863614,
  .force 108 1 [(4674, 3), (6273, 2)] 6207426,
  .force 57 1 [(6851, 3), (3609, 2)] 9954538,
  .force 185 1 [(6052, 3), (3937, 2)] 17876474,
  .force 224 1 [(4362, 3), (7743, 2)] 9954538,
  .force 128 1 [(4955, 3), (5944, 2)] 19909076,
  .force 97 1 [(4955, 3), (6046, 2)] 9954538,
  .force 215 1 [(4721, 3), (5994, 2)] 9954538,
  .force 69 1 [(4520, 3), (7932, 2)] 9954538,
  .force 60 1 [(4855, 3), (7169, 2)] 4893572,
  .force 221 1 [(4737, 3), (5969, 2)] 9954538,
  .force 128 1 [(4912, 3), (5950, 2)] 19909076,
  .force 161 1 [(4340, 3), (8569, 2)] 31896216,
  .force 137 1 [(7306, 3), (3157, 2)] 8872798,
  .force 132 1 [(7294, 3), (3183, 2)] 14337834,
  .force 168 1 [(4586, 3), (6241, 2)] 9954538,
  .force 225 1 [(7344, 3), (3115, 2)] 19909076,
  .force 136 1 [(4937, 3), (5943, 2)] 19909076,
  .force 57 1 [(7670, 3), (3293, 2)] 49017566,
  .force 17 1 [(7660, 3), (4279, 2)] 29863614,
  .force 189 1 [(4599, 3), (6206, 2)] 31614962,
  .force 711 1 [(3624, 3), (6341, 2)] 9954538,
  .force 94 1 [(7659, 3), (3174, 2)] 2598546,
  .force 56 1 [(7660, 3), (3310, 2)] 22161452,
  .force 52 1 [(6716, 3), (3843, 2)] 24182752,
  .force 736 1 [(3446, 3), (7599, 2)] 11987140,
  .force 12 1 [(5505, 3), (6827, 2)] 9954538,
  .force 67 1 [(4520, 3), (7940, 2)] 19909076,
  .force 11 1 [(5771, 3), (6594, 2)] 9954538,
  .force 12 1 [(5707, 3), (6598, 2)] 21941678,
  .force 635 1 [(3986, 3), (6606, 2)] 19909076,
  .force 13 1 [(6699, 3), (4921, 2)] 5889334,
  .force 69 1 [(4891, 3), (6598, 2)] 2032602,
  .force 137 1 [(7293, 3), (3178, 2)] 3114342,
  .force 889 1 [(7257, 3), (1872, 2)] 19909076,
  .force 162 1 [(6372, 3), (3476, 2)] 7895924,
  .force 56 1 [(6841, 3), (3626, 2)] 9734764,
  .force 148 1 [(6060, 3), (3952, 2)] 19909076,
  .force 17 1 [(5273, 3), (8569, 2)] 9954538,
  .force 63 1 [(4511, 3), (8211, 2)] 19909076,
  .force 17 1 [(5324, 3), (7934, 2)] 654355,
  .force 150 1 [(4596, 3), (6273, 2)] 4965669,
  .force 134 1 [(6281, 3), (3536, 2)] 19909076,
  .force 70 1 [(4647, 3), (6965, 2)] 24718102,
  .force 388 2 [(5332, 3), (7492, 1)] 11365964,
  .force 475 2 [(7237, 3), (1352, 1)] 29863614,
  .force 345 2 [(6840, 3), (3013, 1)] 29863614,
  .force 347 2 [(6284, 3), (3403, 1)] 29863614,
  .force 400 2 [(5272, 3), (8441, 1)] 28247956,
  .force 267 2 [(7656, 3), (5092, 1)] 19909076,
  .force 388 2 [(6103, 3), (3648, 1)] 19909076,
  .force 316 2 [(5552, 3), (7273, 1)] 9954538,
  .force 383 2 [(6716, 3), (3018, 1)] 15384259,
  .force 400 2 [(5492, 3), (5837, 1)] 9954538,
  .force 555 2 [(6098, 3), (1345, 1)] 11987140,
  .force 381 2 [(6088, 3), (3672, 1)] 65825034,
  .force 475 2 [(7229, 3), (1461, 1)] 9954538,
  .force 391 2 [(5323, 3), (7492, 1)] 9300183,
  .force 406 2 [(5460, 3), (5912, 1)] 5889334,
  .force 316 2 [(5471, 3), (8276, 1)] 9954538,
  .force 370 2 [(5317, 3), (7637, 1)] 3856732,
  .force 317 2 [(5596, 3), (7123, 1)] 47764958,
  .force 473 2 [(7240, 3), (1347, 1)] 13811270,
  .force 387 2 [(5562, 3), (5808, 1)] 3578660,
  .force 827 2 [(3686, 3), (8325, 1)] 19909076,
  .force 533 2 [(6278, 3), (977, 1)] 12093097,
  .force 307 2 [(5731, 3), (7207, 1)] 21941678,
  .force 264 2 [(7659, 3), (5089, 1)] 9954538,
  .force 302 2 [(7708, 3), (2961, 1)] 29863614,
  .force 823 2 [(3946, 3), (7040, 1)] 9954538,
  .force 372 2 [(5314, 3), (7642, 1)] 19909076
]

private def certR4S5S3C10 : List DualEntry := [
  .force 263 2 [(7295, 3), (5416, 1)] 11987140,
  .force 475 2 [(7227, 3), (1522, 1)] 12168677,
  .force 329 2 [(6280, 3), (3631, 1)] 2350694,
  .force 475 2 [(7344, 3), (1096, 1)] 122029789,
  .force 383 2 [(5483, 3), (5868, 1)] 3832824,
  .force 408 2 [(5374, 3), (6327, 1)] 35712200,
  .force 341 2 [(5622, 3), (5862, 1)] 5769937,
  .force 512 2 [(6372, 3), (1317, 1)] 43883356,
  .force 333 2 [(6284, 3), (3599, 1)] 9954538,
  .force 737 2 [(2410, 2), (6162, 2)] 59907624,
  .force 380 2 [(4655, 2), (5995, 2)] 14019742,
  .force 650 2 [(2561, 2), (8427, 2)] 57903098,
  .force 378 2 [(4651, 2), (6015, 2)] 23242907,
  .force 357 2 [(4872, 2), (5961, 2)] 9954538,
  .force 332 2 [(4219, 2), (8414, 2)] 5299171,
  .force 301 2 [(4932, 2), (7139, 2)] 3475041,
  .force 328 2 [(4219, 2), (8427, 2)] 73428878,
  .force 650 2 [(2682, 2), (8042, 2)] 17876474,
  .force 297 2 [(4467, 2), (8042, 2)] 29655142,
  .force 556 3 [(5226, 2), (7297, 1)] 31896216,
  .force 675 3 [(7584, 2), (1450, 1)] 49772690,
  .force 673 3 [(7620, 2), (1351, 1)] 25798410,
  .force 558 3 [(5187, 2), (7391, 1)] 9954538,
  .force 532 3 [(6206, 2), (4946, 1)] 8203190,
  .force 543 3 [(5211, 2), (8325, 1)] 9954538,
  .force 533 3 [(6207, 2), (4880, 1)] 9954538,
  .force 530 3 [(5746, 2), (6120, 1)] 19909076,
  .force 674 3 [(8006, 2), (1016, 1)] 8089660,
  .force 853 3 [(2794, 2), (6183, 1)] 289240,
  .force 866 3 [(2841, 2), (5870, 1)] 9073146,
  .force 518 3 [(8006, 2), (4094, 1)] 31896216,
  .force 503 3 [(8226, 2), (4430, 1)] 19909076,
  .force 668 3 [(8569, 2), (1314, 1)] 9954538,
  .force 841 3 [(2632, 2), (7674, 1)] 19909076,
  .force 727 4 [(5090, 1), (7000, 1)] 9954538,
  .force 853 4 [(1459, 1), (8694, 1)] 17015940,
  .force 868 4 [(1295, 1), (6440, 1)] 19909076,
  .force 868 4 [(1301, 1), (6425, 1)] 9954538,
  .force 855 4 [(1491, 1), (7900, 1)] 9644655,
  .force 1145 1 [(4747, 4), (5078, 1)] 9954538,
  .force 971 1 [(5657, 4), (979, 1)] 21941678,
  .force 1419 1 [(5419, 4), (1283, 1)] 9333362,
  .force 956 1 [(5657, 4), (1084, 1)] 2611420,
  .force 956 1 [(4843, 4), (5325, 1)] 9954538,
  .force 969 1 [(5605, 4), (1083, 1)] 9954538,
  .force 964 1 [(3841, 3), (5387, 2)] 2032602,
  .force 965 1 [(5478, 3), (2689, 2)] 9954538,
  .force 960 1 [(3841, 3), (5396, 2)] 7921936,
  .force 962 1 [(3922, 3), (5358, 2)] 9954538,
  .force 986 1 [(5662, 3), (2386, 2)] 14019742,
  .force 1000 1 [(5388, 3), (2864, 2)] 9954538,
  .force 958 1 [(3713, 3), (5643, 2)] 9954538,
  .force 968 1 [(3705, 3), (5593, 2)] 9954538,
  .force 1250 1 [(3779, 3), (5203, 2)] 19909076,
  .force 967 1 [(3816, 3), (5411, 2)] 19909076,
  .force 967 1 [(3910, 3), (5360, 2)] 19909076,
  .force 963 1 [(5599, 3), (2495, 2)] 9954538,
  .force 1110 2 [(3833, 3), (4130, 1)] 9954538,
  .force 973 2 [(4882, 3), (1146, 1)] 29863614,
  .force 975 2 [(3782, 3), (4859, 1)] 7730927,
  .force 1107 2 [(5692, 3), (207, 1)] 19909076,
  .force 987 2 [(3918, 3), (4383, 1)] 93599865,
  .force 979 2 [(4720, 3), (1472, 1)] 17876474,
  .force 977 2 [(3778, 3), (4764, 1)] 9954538,
  .force 1330 2 [(4401, 3), (1444, 1)] 19909076,
  .force 1330 2 [(4395, 3), (1508, 1)] 9954538,
  .force 978 2 [(2774, 2), (4634, 2)] 59727228,
  .force 972 2 [(2763, 2), (4800, 2)] 213503,
  .force 978 2 [(2855, 2), (4628, 2)] 81463902,
  .force 1226 2 [(2152, 2), (4930, 2)] 9954538,
  .force 1001 2 [(2823, 2), (4484, 2)] 19909076,
  .force 1122 3 [(2826, 2), (2998, 1)] 88224121,
  .force 988 3 [(3934, 2), (1414, 1)] 9954538,
  .force 1122 3 [(4930, 2), (171, 1)] 19909076,
  .force 990 3 [(3764, 2), (1514, 1)] 9954538,
  .force 989 3 [(2795, 2), (3711, 1)] 9954538,
  .force 988 3 [(3961, 2), (1381, 1)] 19909076
]

def certR4S5Shard3 : List DualEntry :=
  (((certR4S5S3C0 ++ certR4S5S3C1) ++ (certR4S5S3C2 ++ (certR4S5S3C3 ++ certR4S5S3C4))) ++ ((certR4S5S3C5 ++ (certR4S5S3C6 ++ certR4S5S3C7)) ++ (certR4S5S3C8 ++ (certR4S5S3C9 ++ certR4S5S3C10))))

private def certR4S5S4C0 : List DualEntry := [
  .shL 22 21 95688648,
  .shL 23 3 95688648,
  .shL 460 270 63792432,
  .shL 443 253 31896216,
  .shL 288 271 223273512,
  .shL 235 234 31896216,
  .shL 462 461 31896216,
  .shL 666 650 43883356,
  .shL 45 26 21941678,
  .shL 463 445 63792432,
  .shL 96 95 261252101,
  .shL 956 955 19330258,
  .shL 7 6 317960573,
  .shL 64 63 30859376,
  .shL 481 480 63792432,
  .shL 668 652 206685818,
  .shL 1092 1091 17459530,
  .shL 28 27 107675788,
  .shL 65 47 11987140,
  .shL 653 652 213499370,
  .shL 669 668 128873644,
  .shL 1093 973 31896216,
  .shL 851 698 53837894,
  .shL 864 851 21941678,
  .shL 239 29 11987140,
  .shL 276 258 217384178,
  .shL 654 653 149706938,
  .shL 670 499 31896216,
  .shL 838 685 14671804,
  .shL 852 699 31035682,
  .shL 351 350 51846040,
  .shL 1317 1226 223273512,
  .shL 877 724 75779572,
  .shL 30 10 295337581,
  .shL 277 276 185487962,
  .shL 484 294 31896216,
  .shL 824 671 31014824,
  .shL 529 528 129219725,
  .shL 352 351 27871760,
  .shL 154 153 31896216,
  .shL 1239 1134 107675788,
  .shL 1145 1025 19822013,
  .shL 31 11 87233409,
  .shL 68 67 31896216,
  .shL 485 295 31896216,
  .shL 672 671 20117548,
  .shL 1096 976 31896216,
  .shL 854 701 27925114,
  .shL 1123 1110 227547188,
  .shL 879 867 9302476,
  .shL 1409 1408 31896216,
  .shL 1342 1341 31896216,
  .shL 747 737 31896216,
  .shL 1352 1261 31896216,
  .shL 242 241 31896216,
  .shL 469 279 31896216,
  .shL 810 657 95688648,
  .shL 117 102 95688648,
  .shL 1097 977 31896216,
  .shL 1216 1215 31896216,
  .shL 1004 1003 77603702,
  .shL 156 155 50082573,
  .shL 1136 1016 95688648,
  .shL 738 727 31896216,
  .shL 1487 1421 159481080,
  .shL 1037 1027 155207404,
  .shL 1431 1421 31896216,
  .shL 757 748 31896216,
  .shL 1362 1353 191377296,
  .shL 33 13 53837894,
  .shL 470 452 31896216,
  .shL 103 102 127584864,
  .shL 842 689 63792432,
  .shL 992 978 63792432,
  .shL 869 868 43883356,
  .shL 157 156 18186357,
  .shL 1333 1242 63792432,
  .shL 1148 1028 31896216,
  .shL 578 568 95688648,
  .shL 1263 1253 414650808,
  .shL 187 178 31896216,
  .shL 1047 1038 191377296,
  .shL 1507 1506 95688648,
  .shL 766 758 95688648,
  .shL 1371 1363 191377296,
  .shL 1651 1615 31896216,
  .shL 642 641 31896216,
  .shL 812 659 127584864,
  .shL 329 328 29545522,
  .shL 533 532 26079664,
  .shL 1113 1099 63792432,
  .shL 870 869 11987140,
  .shL 158 157 31896216,
  .shL 1334 1243 136520795,
  .shL 1254 1149 86752717,
  .shL 179 178 42914606,
  .shL 1039 1029 401771989,
  .shL 1433 1355 159481080,
  .shL 588 579 63792432,
  .shL 1273 1168 542235672,
  .shL 1608 1563 31896216,
  .shL 1056 1048 63792432,
  .shL 1516 1450 127584864,
  .shL 603 413 31896216,
  .shL 1288 1281 63792432,
  .shL 1623 1578 95688648,
  .shL 72 54 31896216,
  .shL 505 489 31896216,
  .shL 980 979 85276418,
  .shL 1114 994 63792432,
  .shL 1232 1127 127584864,
  .shL 1244 1139 350858376,
  .shL 751 741 31896216,
  .shL 921 913 95688648,
  .shL 420 414 210366550,
  .shL 36 35 63792432,
  .shL 73 55 31896216,
  .shL 490 489 161439049,
  .shL 506 316 31896216,
  .shL 521 520 63792432,
  .shL 535 534 155101447,
  .shL 1115 995 63792432,
  .shL 1128 1127 31896216,
  .shL 1020 1019 50398106,
  .shL 171 170 67394159,
  .shL 752 742 31896216,
  .shL 914 905 171499395,
  .shL 205 204 40078453
]

private def certR4S5S4C1 : List DualEntry := [
  .shL 421 420 178470334,
  .shL 616 611 95688648,
  .shL 266 265 31896216,
  .shL 491 490 111716122,
  .shL 507 491 47923690,
  .shL 846 693 31896216,
  .shL 536 535 95688648,
  .shL 1221 1116 31896216,
  .shL 1129 1009 95688648,
  .shL 732 720 31896216,
  .shL 1337 1336 191377296,
  .shL 182 181 17430591,
  .shL 591 590 31896216,
  .shL 599 409 31896216,
  .shL 606 605 31896216,
  .shL 783 777 191387563,
  .shL 788 783 127595131,
  .shL 621 617 31896216,
  .shL 75 57 71714368,
  .shL 508 492 255169728,
  .shL 523 508 127584864,
  .shL 347 346 60542728,
  .shL 150 149 48872225,
  .shL 1130 1010 159481080,
  .shL 562 372 31896216,
  .shL 1247 1142 31896216,
  .shL 583 573 191377296,
  .shL 763 762 287065944,
  .shL 417 416 31896216,
  .shL 613 607 95688648,
  .shL 428 427 31623371,
  .shL 622 618 287065944,
  .shL 796 625 31896216,
  .shL 286 268 31896216,
  .shL 493 492 127584864,
  .shL 680 509 31896216,
  .shL 1104 984 31896216,
  .shL 862 861 65408090,
  .shL 361 360 63792432,
  .shL 1011 1010 191377296,
  .shL 563 551 95688648,
  .shL 1248 1143 31896216,
  .shL 898 887 31896216,
  .shL 193 192 31896216,
  .shL 201 200 31896216,
  .shL 418 411 14956692,
  .shL 424 418 159481080,
  .shL 429 424 127584864,
  .shL 433 429 63792432,
  .shL 626 625 159481080,
  .shL 799 797 31896216,
  .shL 269 268 198097623,
  .shL 304 287 186081055,
  .shL 320 319 31896216,
  .shL 125 110 2032602,
  .shL 985 970 63792432,
  .shL 863 862 31896216,
  .shL 362 349 63792432,
  .shL 1132 1012 95688648,
  .shL 735 723 63792432,
  .shL 1340 1249 63792432,
  .shL 899 888 31896216,
  .shL 909 908 31896216,
  .shL 918 917 63792432,
  .shL 419 209 29343608,
  .shL 425 215 31896216,
  .shL 620 619 127584864,
  .shL 795 624 31896216,
  .shL 951 798 31896216,
  .shL 440 439 95688648,
  .shM 5796 5810 29863614,
  .shM 5916 6476 9954538,
  .shM 5824 5825 9954538,
  .shM 5930 5942 237511993,
  .shM 6033 6111 111369568,
  .shM 5813 5918 19909076,
  .shM 6581 6582 9954538,
  .shM 7048 7049 29863614,
  .shM 5849 5954 19909076,
  .shM 6123 6683 19909076,
  .shM 7502 7568 29863614,
  .shM 5814 5827 192562656,
  .shM 7037 7038 9954538,
  .shM 7049 7050 19909076,
  .shM 7491 7492 9197467,
  .shM 4628 5444 21736674,
  .shM 5444 5510 1827598,
  .shM 7854 7855 9954538,
  .shM 4628 4638 9954538,
  .shM 6134 6200 45898364,
  .shM 1320 2650 19909076,
  .shM 7270 7634 29863614,
  .shM 5933 6493 9954538,
  .shM 6024 6036 9954538,
  .shM 7128 7129 30072086,
  .shM 6047 6607 99545380,
  .shM 6125 6685 409386890,
  .shM 6191 6751 59727228,
  .shM 5861 5966 19909076,
  .shM 6057 6135 49772690,
  .shM 4705 5521 9954538,
  .shM 1320 1321 461973952,
  .shM 6255 6256 165578886,
  .shM 8140 8141 59727228,
  .shM 3679 4648 19909076,
  .shM 7514 7523 39818152,
  .shM 6704 6770 9954538,
  .shM 1330 2660 39818152,
  .shM 6265 6825 59727228,
  .shM 1330 1375 49772690,
  .shM 6265 6310 9954538,
  .shM 5801 5802 242028403,
  .shM 5934 6494 19909076,
  .shM 5829 5841 105554111,
  .shM 5357 5435 9954538,
  .shM 5841 5852 75690497,
  .shM 7052 7063 9954538,
  .shM 6126 6192 47740088,
  .shM 5852 5862 65735959,
  .shM 7141 7151 89590842,
  .shM 7151 7217 79636304,
  .shM 4760 4761 29863614,
  .shM 7867 7922 19909076,
  .shM 5862 5871 51596820,
  .shM 3679 3680 29863614,
  .shM 3737 3746 9954538,
  .shM 7217 7226 59727228,
  .shM 3801 4770 19909076
]

private def certR4S5S4C2 : List DualEntry := [
  .shM 7931 8151 69681766,
  .shM 4815 5631 9954538,
  .shM 7931 7976 69681766,
  .shM 4383 5199 19909076,
  .shM 6067 6075 69681766,
  .shM 4649 4657 9954538,
  .shM 1218 1284 36067377,
  .shM 6211 6219 9954538,
  .shM 2669 3809 29863614,
  .shM 6834 7289 51805292,
  .shM 2669 2714 59727228,
  .shM 6319 6879 9954538,
  .shM 8204 8369 9954538,
  .shM 6355 6915 19909076,
  .shM 8240 8405 19909076,
  .shM 6481 6482 50809530,
  .shM 6495 6586 9954538,
  .shM 5947 6038 80026313,
  .shM 7494 7495 9954538,
  .shM 6608 6609 9954538,
  .shM 6192 6193 27831012,
  .shM 5967 5968 9954538,
  .shM 5456 5457 9954538,
  .shM 4706 4707 18568467,
  .shM 7858 7868 6279343,
  .shM 5577 5578 9954538,
  .shM 8142 8143 19909076,
  .shM 5071 5072 9954538,
  .shM 5977 6068 29863614,
  .shM 6145 6146 9954538,
  .shM 7876 7877 19909076,
  .shM 4762 4771 19909076,
  .shM 1332 1377 9954538,
  .shM 6267 6312 9954538,
  .shM 8152 8197 9954538,
  .shM 4383 4384 63736251,
  .shM 5985 6545 19909076,
  .shM 3688 3689 9954538,
  .shM 2614 2615 9954538,
  .shM 7599 7885 9954538,
  .shM 4779 5595 9954538,
  .shM 1340 1385 59727228,
  .shM 7334 7335 21941678,
  .shM 1420 1421 9954538,
  .shM 6320 6356 59727228,
  .shM 8021 8241 9954538,
  .shM 3302 4271 9954538,
  .shM 4391 4496 9954538,
  .shM 3618 4587 45915958,
  .shM 4587 4665 29480579,
  .shM 7533 7540 7530175,
  .shM 7242 7606 9954538,
  .shM 7940 7947 9954538,
  .shM 4824 4831 9954538,
  .shM 7342 7706 19909076,
  .shM 3862 3898 9954538,
  .shM 7342 7378 9954538,
  .shM 8526 8533 19909076,
  .shM 7770 8056 9954538,
  .shM 5818 5923 9954538,
  .shM 6496 6587 53629422,
  .shM 6038 6039 45915958,
  .shM 6676 6677 9954538,
  .shM 6050 6610 237293254,
  .shM 6688 7143 78020646,
  .shM 7143 7209 52237669,
  .shM 7065 7075 79636304,
  .shM 6697 6698 44091828,
  .shM 6763 6764 9954538,
  .shM 3793 3794 29863614,
  .shM 7274 7638 12419517,
  .shM 2999 3152 9954538,
  .shM 4482 5298 9954538,
  .shM 7075 7084 19909076,
  .shM 3739 3748 19909076,
  .shM 7228 7592 17876474,
  .shM 5587 5588 19909076,
  .shM 8152 8153 9954538,
  .shM 5588 5633 9954538,
  .shM 7647 7692 9954538,
  .shM 4384 4385 19909076,
  .shM 5978 5986 13560525,
  .shM 7084 7092 9954538,
  .shM 7170 7534 9954538,
  .shM 6715 6781 39818152,
  .shM 2670 2671 126685432,
  .shM 7941 8161 330532356,
  .shM 5596 5641 37810420,
  .shM 7700 7986 9954538,
  .shM 3856 3892 19909076,
  .shM 7371 7372 9954538,
  .shM 8407 8527 9954538,
  .shM 4272 4392 69681766,
  .shM 5993 6553 9954538,
  .shM 6077 6084 99545380,
  .shM 5475 5482 9954538,
  .shM 5541 5548 9954538,
  .shM 1341 1348 29863614,
  .shM 6836 6843 24605216,
  .shM 1392 1393 9954538,
  .shM 6321 6328 9954538,
  .shM 8168 8213 131441596,
  .shM 5677 5684 17901344,
  .shM 7743 8029 14645158,
  .shM 4868 4896 9954538,
  .shM 7743 7771 29863614,
  .shM 8645 8646 5318040,
  .shM 4392 4398 9954538,
  .shM 5993 5999 9954538,
  .shM 6650 7105 9954538,
  .shM 6168 6728 19909076,
  .shM 4738 5554 9954538,
  .shM 7893 7899 9954538,
  .shM 4793 5609 19909076,
  .shM 7948 7954 39818152,
  .shM 3869 4838 9954538,
  .shM 7707 7713 9954538,
  .shM 2729 2765 9954538,
  .shM 6894 6930 19909076,
  .shM 8384 8420 101577982,
  .shM 3933 4902 9954538,
  .shM 8255 8283 9954538,
  .shM 3954 4923 18293418,
  .shM 8063 8084 3780223,
  .shM 6483 6484 30900454,
  .shM 4532 5348 19909076,
  .shM 6040 6600 6097806,
  .shM 6600 6678 9954538
]

private def certR4S5S4C3 : List DualEntry := [
  .shM 5360 5371 9954538,
  .shM 6128 6129 29863614,
  .shM 5449 5515 19909076,
  .shM 7574 7860 9954538,
  .shM 6698 6699 34137290,
  .shM 6699 6765 19909076,
  .shM 5525 5580 9954538,
  .shM 4482 4483 9954538,
  .shM 6630 7085 19909076,
  .shM 4717 4718 9954538,
  .shM 1334 2664 9954538,
  .shM 7229 7284 9954538,
  .shM 2708 2709 27831012,
  .shM 6269 6314 9954538,
  .shM 8154 8199 14572686,
  .shM 6539 6547 29863614,
  .shM 4582 4660 4065204,
  .shM 3749 3757 9954538,
  .shM 1342 2672 9954538,
  .shM 7237 7292 19909076,
  .shM 3856 3857 59727228,
  .shM 7292 7337 9954538,
  .shM 1387 1423 24968762,
  .shM 6357 6358 49772690,
  .shM 8023 8243 9954538,
  .shM 3168 4137 29863614,
  .shM 4497 4498 9954538,
  .shM 4666 4667 9954538,
  .shM 7601 7608 30173497,
  .shM 4787 4788 9979408,
  .shM 2679 2724 9954538,
  .shM 8214 8379 9954538,
  .shM 5649 5685 39818152,
  .shM 7994 8030 39818152,
  .shM 1458 2788 9954538,
  .shM 6953 7408 9954538,
  .shM 8535 8563 9954538,
  .shM 2289 2290 9954538,
  .shM 3535 4504 9954538,
  .shM 6091 6651 9954538,
  .shM 5411 5489 9954538,
  .shM 4733 4739 19909076,
  .shM 7614 7900 309883,
  .shM 7305 7669 8872798,
  .shM 3825 3870 19909076,
  .shM 6329 6335 29863614,
  .shM 8000 8220 29863614,
  .shM 5685 5691 9954538,
  .shM 8036 8256 19909076,
  .shM 4903 5719 9954538,
  .shM 8569 8653 29863614,
  .shM 6959 6980 9954538,
  .shM 8469 8470 19909076,
  .shM 385 1715 19909076,
  .shM 2039 3179 9954538,
  .shM 965 2295 19909076,
  .shM 2400 3540 37467458,
  .shM 1161 2491 9954538,
  .shM 6656 7111 39818152,
  .shM 6096 6174 25717642,
  .shM 3709 3775 7998445,
  .shM 6240 6800 9954538,
  .shM 7674 7960 9954538,
  .shM 6335 6340 9954538,
  .shM 7719 8005 9954538,
  .shM 4880 5696 39818152,
  .shM 8421 8426 9954538,
  .shM 6376 6404 9954538,
  .shM 8546 8574 19909076,
  .shM 7783 7804 9954538,
  .shM 8679 8735 29863614,
  .shM 8694 8750 29863614,
  .shM 5820 5833 39818152,
  .shM 6589 7044 119861133,
  .shM 7044 7056 29863614,
  .shM 5845 5856 9954538,
  .shM 6052 6130 9954538,
  .shM 6690 6756 21941678,
  .shM 5865 5866 39818152,
  .shM 6531 6622 9954538,
  .shM 6699 6700 43883356,
  .shM 6206 6766 19909076,
  .shM 3795 3796 29863614,
  .shM 7221 7276 9954538,
  .shM 5299 5300 9954538,
  .shM 6149 6709 89590842,
  .shM 6149 6215 9954538,
  .shM 2665 3805 17132652,
  .shM 7594 7649 19909076,
  .shM 4774 4819 9954538,
  .shM 7649 7694 19909076,
  .shM 5882 5883 17876474,
  .shM 6078 6079 34137290,
  .shM 6149 6157 29655142,
  .shM 6223 6783 2032602,
  .shM 2665 2673 49772690,
  .shM 8162 8163 9954538,
  .shM 5635 5643 7804962,
  .shM 7943 7988 9954538,
  .shM 3893 3894 9954538,
  .shM 7338 7374 9954538,
  .shM 8528 8529 9954538,
  .shM 3305 3425 25798410,
  .shM 3425 3530 9954538,
  .shM 3620 3621 9954538,
  .shM 1229 2559 4375087,
  .shM 7179 7543 19909076,
  .shM 7179 7245 59727228,
  .shM 2680 3820 9954538,
  .shM 7950 8170 159272608,
  .shM 5605 5650 19909076,
  .shM 7702 7709 9954538,
  .shM 3900 3901 9954538,
  .shM 7744 7745 9954538,
  .shM 3928 3929 9954538,
  .shM 7381 7409 9954538,
  .shM 8444 8564 59727228,
  .shM 3175 3311 37565776,
  .shM 3430 3431 2252376,
  .shM 5995 6001 9954538,
  .shM 7101 7107 9954538,
  .shM 6730 7185 9954538,
  .shM 7251 7615 11687706,
  .shM 6291 6851 318092,
  .shM 1356 1401 9954538,
  .shM 6291 6336 9954538,
  .shM 8221 8386 41167462,
  .shM 8031 8037 208472
]

private def certR4S5S4C4 : List DualEntry := [
  .shM 4876 4904 19909076,
  .shM 8037 8065 19909076,
  .shM 2795 2816 9954538,
  .shM 6960 6981 9954538,
  .shM 8306 8471 9954538,
  .shM 196 386 29863614,
  .shM 1887 2040 9954538,
  .shM 3315 3316 9954538,
  .shM 3436 4405 9954538,
  .shM 1161 1162 77655531,
  .shM 6657 7112 9954538,
  .shM 6730 6735 9954538,
  .shM 3776 4745 29863614,
  .shM 7251 7256 1251728,
  .shM 7961 8181 9954538,
  .shM 4840 4845 14043650,
  .shM 1406 1442 19909076,
  .shM 6377 6937 9954538,
  .shM 1442 1470 9954538,
  .shM 7756 7784 37886961,
  .shM 6426 6986 29863614,
  .shM 8455 8476 9954538,
  .shM 2836 3976 9954538,
  .shM 6441 7001 9954538,
  .shM 8326 8491 49772690,
  .shM 196 200 228954374,
  .shM 1891 3031 9954538,
  .shM 846 850 9954538,
  .shM 2300 3440 49772690,
  .shM 2405 3545 9954538,
  .shM 1162 1166 49772690,
  .shM 6097 6101 114196051,
  .shM 2574 3714 19909076,
  .shM 6739 7194 30125852,
  .shM 3714 3780 9954538,
  .shM 6805 7260 9954538,
  .shM 2695 3835 19909076,
  .shM 6860 7315 9954538,
  .shM 2695 2740 9954538,
  .shM 6860 6905 19909076,
  .shM 8391 8395 21258386,
  .shM 5697 5701 9954538,
  .shM 7760 8046 9954538,
  .shM 2800 2804 21941678,
  .shM 5725 5729 9954538,
  .shM 8070 8074 29863614,
  .shM 2821 2825 9954538,
  .shM 6990 7445 9954538,
  .shM 8480 8600 29863614,
  .shM 2840 3980 59727228,
  .shM 7456 7460 59727228,
  .shM 8600 8615 19909076,
  .shM 3980 3990 19909076,
  .shM 7460 7470 19909076,
  .shM 8505 8625 19909076,
  .shM 5806 5807 19909076,
  .shM 5833 5834 9954538,
  .shM 7044 7045 80042981,
  .shM 5951 6511 29863614,
  .shM 6120 6680 9954538,
  .shM 5177 5282 19909076,
  .shM 6613 7068 79636304,
  .shM 4700 4701 9954538,
  .shM 7212 7576 87558240,
  .shM 5292 5383 9954538,
  .shM 4644 4645 19909076,
  .shM 5461 5527 17184481,
  .shM 1326 1327 92315437,
  .shM 5527 5582 7229943,
  .shM 7872 7927 9954538,
  .shM 5876 5981 9954538,
  .shM 4653 4654 19909076,
  .shM 7528 7529 9954538,
  .shM 7595 7881 9954538,
  .shM 5536 5591 19909076,
  .shM 7936 8156 39818152,
  .shM 6271 6316 9954538,
  .shM 8156 8201 19909076,
  .shM 5988 5989 29863614,
  .shM 4654 4662 9954538,
  .shM 4728 5544 7881188,
  .shM 2673 2674 9954538,
  .shM 7658 7944 19909076,
  .shM 3859 4828 39818152,
  .shM 7658 7703 225207262,
  .shM 2719 2755 19909076,
  .shM 6360 6920 19909076,
  .shM 8374 8410 49772690,
  .shM 700 836 14019742,
  .shM 2391 3531 17876474,
  .shM 3531 3622 19909076,
  .shM 3622 3700 9954538,
  .shM 7180 7544 19909076,
  .shM 2680 2681 9954538,
  .shM 7301 7665 6663750,
  .shM 3859 3866 9954538,
  .shM 8209 8216 9954538,
  .shM 5651 5687 19909076,
  .shM 7996 8032 9954538,
  .shM 3902 3930 9954538,
  .shM 6955 7410 9954538,
  .shM 8564 8565 29863614,
  .shM 3175 3176 26466495,
  .shM 3312 3432 9954538,
  .shM 4505 4506 9954538,
  .shM 4596 4597 26257627,
  .shM 3706 4675 9954538,
  .shM 6231 6237 7921936,
  .shM 3821 3827 29863614,
  .shM 2731 2732 19909076,
  .shM 1402 1438 9954538,
  .shM 8258 8423 151976722,
  .shM 6373 6401 10698360,
  .shM 8423 8451 142022184,
  .shM 1486 1487 14100510,
  .shM 6401 6422 743822,
  .shM 8086 8087 29863614,
  .shM 8676 8732 29863614,
  .shM 558 711 9954538,
  .shM 3317 4286 19909076,
  .shM 5221 5222 19909076,
  .shM 5222 5327 4311986,
  .shM 3633 4602 29863614,
  .shM 4602 4680 19909076,
  .shM 5557 5562 2119665,
  .shM 2691 2692 37785550,
  .shM 1362 1407 13209607,
  .shM 6337 6342 31687744
]

private def certR4S5S4C5 : List DualEntry := [
  .shM 8226 8227 29863614,
  .shM 6342 6378 39818152,
  .shM 8043 8263 36275849,
  .shM 6406 6966 39818152,
  .shM 8290 8291 114924804,
  .shM 4910 4931 9954538,
  .shM 7785 7806 119454456,
  .shM 8680 8681 79636304,
  .shM 4945 4946 11705886,
  .shM 7806 7821 49772690,
  .shM 8612 8696 169227146,
  .shM 1717 1721 29863614,
  .shM 715 2045 9954538,
  .shM 3317 3321 179181684,
  .shM 3437 3441 9954538,
  .shM 2405 2406 79636304,
  .shM 6011 6571 39818152,
  .shM 5331 5422 9954538,
  .shM 2574 2575 19909076,
  .shM 6180 6740 29863614,
  .shM 4746 4750 39818152,
  .shM 1365 1366 79636304,
  .shM 4805 5621 5535131,
  .shM 7676 7680 213318974,
  .shM 3836 3881 9954538,
  .shM 7680 7725 9954538,
  .shM 1411 1447 19909076,
  .shM 6938 6942 9954538,
  .shM 8231 8267 5622986,
  .shM 2801 2805 3262613,
  .shM 6410 6970 9954538,
  .shM 8456 8460 268772526,
  .shM 4934 4935 9954538,
  .shM 7809 7810 29863614,
  .shM 8477 8481 309278084,
  .shM 1507 1511 29863614,
  .shM 6442 6446 39818152,
  .shM 8111 8331 119454456,
  .shM 8787 8791 9954538,
  .shM 5766 5776 9954538,
  .shM 8111 8121 39818152,
  .shM 8756 8766 109499918,
  .shM 1721 1724 9954538,
  .shM 718 2048 39818152,
  .shM 3321 3324 149318070,
  .shM 3324 3444 69681766,
  .shM 3549 4518 19909076,
  .shM 2497 2500 9954538,
  .shM 6662 6665 9954538,
  .shM 4687 5503 9954538,
  .shM 2641 2644 13512445,
  .shM 6806 6809 9954538,
  .shM 3836 3839 141611645,
  .shM 7264 7319 9954538,
  .shM 3839 3884 101793493,
  .shM 7361 7364 9954538,
  .shM 2744 2780 19909076,
  .shM 6909 6945 19909076,
  .shM 8270 8435 19909076,
  .shM 4914 4917 9954538,
  .shM 7428 7792 19909076,
  .shM 8583 8667 189136222,
  .shM 3969 4938 9954538,
  .shM 7810 7813 19909076,
  .shM 8667 8688 179181684,
  .shM 3984 4953 9954538,
  .shM 7813 7828 9954538,
  .shM 8688 8703 169227146,
  .shM 3984 3994 79636304,
  .shM 7019 7474 59727228,
  .shM 8619 8629 39818152,
  .shM 2854 2860 9954538,
  .shM 7019 7025 9954538,
  .shM 8350 8515 9954538,
  .shM 8824 8830 69681766,
  .shM 2886 2903 29863614,
  .shM 4041 4177 9954538,
  .shM 4312 5128 29863614,
  .shM 5128 5142 9954538,
  .shM 780 2110 19909076,
  .shM 3370 3475 9954538,
  .shM 4444 4535 19909076,
  .shM 3126 4095 9388594,
  .shM 5835 5847 12020602,
  .shM 6511 6512 9954538,
  .shM 6042 6043 9954538,
  .shM 5363 5441 29458479,
  .shM 3126 3137 9954538,
  .shM 2347 2358 39818152,
  .shM 3578 3589 24828545,
  .shM 5374 5452 10359673,
  .shM 3667 3733 4919469,
  .shM 7212 7213 9954538,
  .shM 813 2143 3290788,
  .shM 5858 5868 9954538,
  .shM 4477 4568 9954538,
  .shM 6701 6702 3856732,
  .shM 5462 5528 19909076,
  .shM 5528 5583 9954538,
  .shM 4261 5077 29863614,
  .shM 3412 3517 9954538,
  .shM 6633 7088 9954538,
  .shM 2612 3752 9954538,
  .shM 1328 1337 9954538,
  .shM 6831 6832 29863614,
  .shM 2667 2712 11769367,
  .shM 6272 6317 9954538,
  .shM 7982 8202 19909076,
  .shM 4261 4269 19909076,
  .shM 2385 3525 9954538,
  .shM 1146 2476 19909076,
  .shM 6641 7096 39818152,
  .shM 6151 6159 54027009,
  .shM 6785 7240 7355992,
  .shM 3815 4784 29863614,
  .shM 3859 3860 39818152,
  .shM 7295 7340 57903098,
  .shM 2755 2756 9954538,
  .shM 7340 7376 18084946,
  .shM 8375 8411 49772690,
  .shM 3018 3171 43215271,
  .shM 5211 5212 9954538,
  .shM 6088 6648 69681766,
  .shM 7103 7181 29863614,
  .shM 6791 6792 19909076,
  .shM 6846 6847 9954538,
  .shM 1352 1397 9954538,
  .shM 6287 6332 235992025
]

private def certR4S5S4C6 : List DualEntry := [
  .shM 7996 7997 19909076,
  .shM 5652 5688 25054588,
  .shM 7747 8033 19909076,
  .shM 3931 4900 9954538,
  .shM 7411 7775 116537569,
  .shM 8649 8650 9954538,
  .shM 2167 2173 9954538,
  .shM 4402 5218 9954538,
  .shM 1068 1159 29863614,
  .shM 7103 7109 9954538,
  .shM 4670 4676 3605987,
  .shM 1237 1303 9954538,
  .shM 7897 7903 9954538,
  .shM 3828 4797 6306278,
  .shM 1358 1403 15199757,
  .shM 6337 6338 9954538,
  .shM 8003 8223 14019742,
  .shM 4842 4878 39818152,
  .shM 8033 8039 9954538,
  .shM 2769 2797 9954538,
  .shM 7416 7417 19909076,
  .shM 8451 8452 62644115,
  .shM 4906 4927 19909076,
  .shM 7801 7802 9954538,
  .shM 8593 8677 39818152,
  .shM 558 559 9954538,
  .shM 3318 4287 39818152,
  .shM 3438 4407 33554424,
  .shM 5223 5328 9954538,
  .shM 4512 4603 10163010,
  .shM 4603 4681 728478,
  .shM 2637 2638 51805292,
  .shM 7622 7908 9954538,
  .shM 7677 7963 29863614,
  .shM 6858 6903 14019742,
  .shM 8392 8393 9954538,
  .shM 6379 6939 117106922,
  .shM 8264 8429 29863614,
  .shM 4910 4911 26388573,
  .shM 7422 7786 9954538,
  .shM 8660 8661 9954538,
  .shM 6423 6428 9954538,
  .shM 8093 8313 9954538,
  .shM 1507 1508 87376703,
  .shM 6442 6443 65597359,
  .shM 8327 8328 9954538,
  .shM 8787 8788 29863614,
  .shM 1892 1893 219833724,
  .shM 4154 4155 19909076,
  .shM 5103 5107 9954538,
  .shM 5906 5907 19909076,
  .shM 6008 6012 9954538,
  .shM 4516 4607 79636304,
  .shM 2498 2576 19909076,
  .shM 6180 6181 126180282,
  .shM 2638 2642 9954538,
  .shM 6807 7262 9954538,
  .shM 5618 5622 34048215,
  .shM 7681 7967 59727228,
  .shM 6302 6347 194997769,
  .shM 8187 8232 19909076,
  .shM 4887 5703 8333849,
  .shM 7394 7398 467863286,
  .shM 8549 8553 9954538,
  .shM 7398 7426 428045134,
  .shM 8580 8581 39818152,
  .shM 6431 6432 39818152,
  .shM 8097 8317 9954538,
  .shM 1508 1512 57513089,
  .shM 6432 6447 19909076,
  .shM 8331 8332 9954538,
  .shM 8788 8792 9954538,
  .shM 5767 5777 9954538,
  .shM 7836 8122 29863614,
  .shM 8711 8767 109499918,
  .shM 395 1725 9954538,
  .shM 2048 2049 29863614,
  .shM 3322 3325 29863614,
  .shM 3444 3445 29863614,
  .shM 3445 3550 19909076,
  .shM 2410 2501 29863614,
  .shM 6106 6666 71263356,
  .shM 5501 5504 9954538,
  .shM 1249 1315 9954538,
  .shM 5567 5570 19909076,
  .shM 7629 7915 9954538,
  .shM 5622 5625 39818152,
  .shM 7967 7970 19909076,
  .shM 4851 4854 19909076,
  .shM 7365 7729 19909076,
  .shM 1450 1451 33696438,
  .shM 6386 6946 9954538,
  .shM 8433 8436 39818152,
  .shM 4915 4918 9954538,
  .shM 7429 7793 9954538,
  .shM 8584 8668 9954538,
  .shM 5752 5755 13978994,
  .shM 8079 8100 169227146,
  .shM 8744 8745 338454292,
  .shM 5767 5770 39818152,
  .shM 7829 8115 59727228,
  .shM 8745 8760 49772690,
  .shM 5770 5780 9954538,
  .shM 7475 7839 129408994,
  .shM 8630 8714 79636304,
  .shM 2855 2861 121512358,
  .shM 7020 7026 39818152,
  .shM 8351 8516 79636304,
  .shM 8825 8831 29863614,
  .shM 3036 3038 833888,
  .shM 2051 2187 19909076,
  .shM 3327 3447 9954538,
  .shM 5335 5337 7509232,
  .shM 4610 4612 9954538,
  .shM 7121 7123 51354280,
  .shM 5428 5506 9954538,
  .shM 1317 2647 9954538,
  .shM 6252 6812 19909076,
  .shM 3840 3842 15920381,
  .shM 6867 7322 84033548,
  .shM 1372 1417 2687929,
  .shM 5670 5672 9954538,
  .shM 7729 7731 9954538,
  .shM 3921 3923 29863614,
  .shM 6388 6948 9954538,
  .shM 8402 8438 69681766,
  .shM 5708 5736 13852018,
  .shM 7431 7795 35277964
]

private def certR4S5S4C7 : List DualEntry := [
  .shM 8558 8586 49772690,
  .shM 4939 4941 9954538,
  .shM 7450 7452 378272444,
  .shM 8586 8607 9954538,
  .shM 3987 4956 9954538,
  .shM 7816 7831 328499754,
  .shM 8704 8706 29863614,
  .shM 2857 3997 19909076,
  .shM 7475 7477 9954538,
  .shM 8512 8632 19909076,
  .shM 1527 1533 9954538,
  .shM 6462 6468 49772690,
  .shM 8133 8353 19909076,
  .shM 8811 8813 9954538,
  .shM 4006 4975 9954538,
  .shM 7850 8136 39818152,
  .shM 8778 8781 49772690,
  .shM 1558 1576 9746066,
  .shM 2904 3057 9954538,
  .shM 4178 4994 9954538,
  .shM 3224 3344 57694626,
  .shM 2084 2098 9954538,
  .shM 3344 3358 37785550,
  .shM 4327 4432 9954538,
  .shM 4220 5036 9954538,
  .shM 2335 2336 20117548,
  .shM 2426 2427 29863614,
  .shM 6501 6592 11827245,
  .shM 3371 3383 9954538,
  .shM 5953 6513 9954538,
  .shM 2516 2517 9954538,
  .shM 6681 6682 9954538,
  .shM 5048 5059 19909076,
  .shM 4468 5284 9954538,
  .shM 5374 5375 15397989,
  .shM 3590 3668 18134709,
  .shM 7148 7512 29863614,
  .shM 6758 6759 9954538,
  .shM 1855 2995 9954538,
  .shM 3284 3404 9954538,
  .shM 1130 2460 9954538,
  .shM 4569 4647 19165254,
  .shM 4647 4713 33928818,
  .shM 7214 7224 2646673,
  .shM 5529 5584 9954538,
  .shM 8148 8149 9954538,
  .shM 5869 5878 3976129,
  .shM 6542 6543 9954538,
  .shM 3678 3687 9954538,
  .shM 7167 7531 9954538,
  .shM 6218 6778 39818152,
  .shM 5538 5593 9434532,
  .shM 7652 7938 15843872,
  .shM 4777 4822 9954538,
  .shM 7652 7697 9954538,
  .shM 181 371 28271864,
  .shM 4126 4134 9954538,
  .shM 4389 4390 1081740,
  .shM 5303 5311 9954538,
  .shM 6082 6642 19909076,
  .shM 3695 3761 9954538,
  .shM 7883 7891 9954538,
  .shM 7946 8166 9954538,
  .shM 5601 5646 34672640,
  .shM 7705 7991 9954538,
  .shM 3897 4866 9954538,
  .shM 7705 7741 49772690,
  .shM 1708 1879 9954538,
  .shM 2168 3308 9954538,
  .shM 1062 1063 48019462,
  .shM 1063 1154 38064924,
  .shM 2555 2562 3369614,
  .shM 6167 6727 29863614,
  .shM 6786 6793 74445606,
  .shM 2628 2683 17200241,
  .shM 7660 7667 35054312,
  .shM 5652 5653 9954538,
  .shM 7997 7998 9954538,
  .shM 3868 3904 19909076,
  .shM 6893 6929 19909076,
  .shM 8254 8419 39818152,
  .shM 4873 4901 9954538,
  .shM 7748 7776 9954538,
  .shM 8567 8651 9954538,
  .shM 3433 3434 9954538,
  .shM 1069 1160 29863614,
  .shM 1160 1238 19909076,
  .shM 6173 6733 9954538,
  .shM 3708 3774 9954538,
  .shM 7898 7904 9954538,
  .shM 7673 7959 79636304,
  .shM 6294 6339 252560130,
  .shM 8179 8224 59727228,
  .shM 6339 6375 242605592,
  .shM 8259 8260 9954538,
  .shM 3938 4907 19909076,
  .shM 7754 7782 9954538,
  .shM 8573 8657 19909076,
  .shM 5723 5744 9954538,
  .shM 7803 8089 19909076,
  .shM 8733 8734 9954538,
  .shM 560 1890 13099698,
  .shM 713 849 17789411,
  .shM 5223 5224 9954538,
  .shM 6004 6009 14019742,
  .shM 6099 6100 45015493,
  .shM 6100 6178 39818152,
  .shM 2638 2639 31896216,
  .shM 7623 7909 9954538,
  .shM 7964 8184 9954538,
  .shM 8229 8394 59727228,
  .shM 7359 7395 171885164,
  .shM 8430 8550 29863614,
  .shM 6403 6408 133105674,
  .shM 8045 8073 9954538,
  .shM 2823 2824 9954538,
  .shM 6968 6989 29863614,
  .shM 8314 8479 112157936,
  .shM 2824 2839 9954538,
  .shM 6989 7004 9954538,
  .shM 8329 8494 19909076,
  .shM 199 203 9954538,
  .shM 1894 3034 9954538,
  .shM 849 853 9954538,
  .shM 972 973 9954538,
  .shM 5907 5908 9954538,
  .shM 4517 5333 9954538,
  .shM 3635 3639 19909076
]

private def certR4S5S4C8 : List DualEntry := [
  .shM 2576 2577 9954538,
  .shM 7560 7561 19909076,
  .shM 6248 6808 19909076,
  .shM 2643 2698 19909076,
  .shM 7314 7318 277461107,
  .shM 2698 2743 9954538,
  .shM 6344 6348 283193779,
  .shM 8188 8233 149318070,
  .shM 6348 6384 288283357,
  .shM 8233 8269 9954538,
  .shM 2803 2807 9954538,
  .shM 7427 7791 49772690,
  .shM 8582 8666 29863614,
  .shM 5732 5753 59727228,
  .shM 7812 8098 29863614,
  .shM 8739 8743 9954538,
  .shM 5753 5768 49772690,
  .shM 7827 8113 29863614,
  .shM 8701 8702 17251058,
  .shM 3992 3993 9954538,
  .shM 7463 7473 99545380,
  .shM 8508 8628 29863614,
  .shM 205 206 9954538,
  .shM 1897 3037 9954538,
  .shM 2050 2186 9954538,
  .shM 976 2306 9954538,
  .shM 2408 2411 9954538,
  .shM 3641 3642 19909076,
  .shM 2502 2580 9954538,
  .shM 7561 7564 9954538,
  .shM 6251 6811 19909076,
  .shM 6303 6306 368317906,
  .shM 7971 8191 19909076,
  .shM 6348 6351 49772690,
  .shM 8016 8236 39818152,
  .shM 5704 5707 21941678,
  .shM 8049 8052 19909076,
  .shM 3949 3950 19909076,
  .shM 7791 7794 9954538,
  .shM 8666 8669 19909076,
  .shM 6975 6996 169625391,
  .shM 8485 8486 29863614,
  .shM 2831 2846 9954538,
  .shM 7466 7830 19909076,
  .shM 8690 8705 69681766,
  .shM 3995 3996 9954538,
  .shM 7473 7476 19909076,
  .shM 8511 8631 59727228,
  .shM 1531 1532 29863614,
  .shM 6461 6467 9954538,
  .shM 8346 8352 9954538,
  .shM 8777 8812 19909076,
  .shM 398 1728 9954538,
  .shM 1899 2052 49772690,
  .shM 4297 5113 9954538,
  .shM 4415 4417 39818152,
  .shM 6016 6018 39818152,
  .shM 4613 5429 19909076,
  .shM 3720 3722 9954538,
  .shM 6747 7202 39818152,
  .shM 5571 5573 19909076,
  .shM 7632 7918 11220495,
  .shM 4810 4812 14267594,
  .shM 7323 7687 28597657,
  .shM 2703 2748 19909076,
  .shM 6353 6913 29863614,
  .shM 8238 8403 9954538,
  .shM 5707 5709 33928818,
  .shM 8053 8054 49772690,
  .shM 1481 1482 5889334,
  .shM 6977 7432 19909076,
  .shM 8559 8587 9954538,
  .shM 6977 6998 59727228,
  .shM 8467 8488 9954538,
  .shM 2833 2848 19909076,
  .shM 7011 7013 99545380,
  .shM 8502 8503 49772690,
  .shM 1526 1528 19909076,
  .shM 7023 7478 59727228,
  .shM 8623 8633 9954538,
  .shM 1532 1534 19909076,
  .shM 6469 7029 9556293,
  .shM 8134 8354 9954538,
  .shM 8808 8814 39818152,
  .shM 4004 4007 49772690,
  .shM 7484 7487 9954538,
  .shM 8522 8642 19909076,
  .shM 8844 8847 69681766,
  .shM 3192 3193 9954538,
  .shM 3448 3449 16370436,
  .shM 3449 3554 6415898,
  .shM 1084 1175 26585700,
  .shM 6019 6110 9954538,
  .shM 2582 2583 8163870,
  .shM 6188 6748 9954538,
  .shM 3789 4758 9954538,
  .shM 7269 7633 19909076,
  .shM 6308 6309 19909076,
  .shM 7974 8194 29863614,
  .shM 4858 5674 9954538,
  .shM 7733 8019 209045298,
  .shM 3924 3925 9954538,
  .shM 6950 7405 9954538,
  .shM 8440 8560 49772690,
  .shM 4922 5738 5889334,
  .shM 7433 7797 9954538,
  .shM 8588 8672 29863614,
  .shM 4942 4943 21941678,
  .shM 7454 7818 29863614,
  .shM 8672 8693 19909076,
  .shM 5759 5774 9954538,
  .shM 8118 8119 59727228,
  .shM 8708 8764 29863614,
  .shM 4958 4968 9954538,
  .shM 7479 7843 9954538,
  .shM 8708 8718 9954538,
  .shM 2864 2865 16052344,
  .shM 7024 7030 9954538,
  .shM 8355 8520 9954538,
  .shM 8834 8835 9954538,
  .shM 4977 5793 9954538,
  .shM 8137 8138 19909076,
  .shM 8782 8783 19909076,
  .shM 4008 4009 29863614,
  .shM 7488 7489 9954538,
  .shM 8643 8644 9954538,
  .shM 8848 8849 9954538,
  .force 170 1 [(6239, 5)] 95221272
]

private def certR4S5S4C9 : List DualEntry := [
  .force 95 1 [(6344, 5)] 293148317,
  .force 230 1 [(6231, 5)] 31896216,
  .force 1026 2 [(4681, 4)] 9226060,
  .force 984 2 [(4789, 4)] 63792432,
  .force 972 2 [(4883, 4)] 34132259,
  .force 256 2 [(7394, 4)] 1072692676,
  .force 1027 3 [(3633, 3)] 218999836,
  .force 1343 3 [(3317, 3)] 478443240,
  .force 537 3 [(6276, 3)] 406942864,
  .force 531 3 [(6297, 3)] 107675788,
  .force 1007 4 [(2665, 2)] 255169728,
  .force 691 4 [(7935, 2)] 227653145,
  .force 693 4 [(7931, 2)] 288681602,
  .force 762 4 [(5934, 2)] 512340883,
  .force 1149 5 [(195, 1)] 673763424,
  .force 894 5 [(5865, 1)] 31896216,
  .force 1019 5 [(1325, 1)] 465048914,
  .force 208 1 [(6224, 4), (2294, 1)] 9954538,
  .force 211 1 [(6786, 4), (1703, 1)] 9954538,
  .force 208 1 [(6784, 4), (1714, 1)] 19868328,
  .force 164 1 [(6158, 4), (2818, 1)] 2817267,
  .force 58 1 [(7716, 4), (1576, 1)] 208472,
  .force 96 1 [(5732, 4), (5929, 1)] 5472390,
  .force 802 1 [(4888, 4), (7039, 1)] 9954538,
  .force 249 1 [(7716, 4), (417, 1)] 9954538,
  .force 204 1 [(6160, 4), (2630, 1)] 9954538,
  .force 18 1 [(6845, 4), (3554, 1)] 3538640,
  .force 34 1 [(6791, 4), (2704, 1)] 9954538,
  .force 204 1 [(5545, 4), (5899, 1)] 7881188,
  .force 135 1 [(5659, 4), (5804, 1)] 31896216,
  .force 445 1 [(7352, 4), (209, 1)] 4632580,
  .force 164 1 [(6171, 4), (2658, 1)] 9954538,
  .force 90 1 [(5608, 4), (6559, 1)] 9954538,
  .force 864 1 [(4608, 4), (8360, 1)] 9954538,
  .force 819 1 [(4884, 4), (6028, 1)] 9954538,
  .force 413 1 [(6160, 4), (1305, 1)] 21889849,
  .force 184 1 [(6171, 4), (2594, 1)] 19822013,
  .force 250 1 [(7716, 4), (416, 1)] 9954538,
  .force 37 1 [(6782, 4), (2869, 1)] 9954538,
  .force 85 1 [(5618, 4), (6534, 1)] 9954538,
  .force 169 1 [(6165, 4), (2649, 1)] 9954538,
  .force 250 1 [(6846, 4), (1068, 1)] 39818152,
  .force 109 1 [(6231, 4), (2689, 1)] 9126170,
  .force 186 1 [(5502, 4), (6189, 1)] 9954538,
  .force 204 1 [(6159, 4), (2634, 1)] 5700219,
  .force 215 1 [(6784, 4), (1707, 1)] 14019742,
  .force 247 1 [(6782, 4), (1539, 1)] 9954538,
  .force 54 1 [(8258, 3), (3224, 2)] 92692450,
  .force 197 1 [(7231, 3), (3178, 2)] 6631724,
  .force 136 1 [(4798, 3), (5979, 2)] 3164739,
  .force 52 1 [(6703, 3), (3940, 2)] 7921936,
  .force 18 1 [(7670, 3), (4262, 2)] 9954538,
  .force 452 1 [(6837, 3), (2504, 2)] 6140475,
  .force 195 1 [(4720, 3), (6009, 2)] 21941678,
  .force 149 1 [(6082, 3), (3825, 2)] 29863614,
  .force 441 1 [(7344, 3), (2582, 2)] 18118408,
  .force 192 1 [(4596, 3), (6209, 2)] 27087190,
  .force 175 1 [(4729, 3), (6000, 2)] 19909076,
  .force 645 1 [(3910, 3), (6600, 2)] 13811270,
  .force 13 1 [(5463, 3), (6965, 2)] 4511087,
  .force 192 1 [(4400, 3), (7588, 2)] 25798410,
  .force 18 1 [(7751, 3), (4232, 2)] 20817331,
  .force 175 1 [(4585, 3), (6235, 2)] 4089112,
  .force 218 1 [(7227, 3), (3190, 2)] 39818152,
  .force 189 1 [(7252, 3), (3148, 2)] 9002244,
  .force 215 1 [(4736, 3), (5970, 2)] 9954538,
  .force 636 1 [(3702, 3), (6901, 2)] 9954538,
  .force 17 1 [(5463, 3), (6959, 2)] 25352527,
  .force 144 1 [(4415, 3), (7646, 2)] 31896216,
  .force 173 1 [(7251, 3), (3157, 2)] 11987140,
  .force 565 1 [(7246, 3), (2043, 2)] 9954538,
  .force 209 1 [(4851, 3), (5933, 2)] 19909076,
  .force 120 1 [(4352, 3), (8570, 2)] 19909076,
  .force 188 1 [(4611, 3), (6202, 2)] 9954538,
  .force 641 1 [(3509, 3), (8070, 2)] 7921936,
  .force 149 1 [(4403, 3), (7648, 2)] 19909076,
  .force 54 1 [(6841, 3), (3627, 2)] 34892414,
  .force 126 1 [(4835, 3), (6009, 2)] 3856732,
  .force 165 1 [(6107, 3), (3755, 2)] 19241953,
  .force 162 1 [(8037, 3), (3073, 2)] 44326312,
  .force 636 1 [(3551, 3), (7985, 2)] 9954538,
  .force 137 1 [(4876, 3), (5953, 2)] 19909076,
  .force 65 1 [(4689, 3), (6880, 2)] 9954538,
  .force 218 1 [(4716, 3), (6016, 2)] 9954538,
  .force 70 1 [(4457, 3), (8575, 2)] 39074330,
  .force 212 1 [(4578, 3), (6229, 2)] 4089112,
  .force 59 1 [(8257, 3), (3223, 2)] 9954538,
  .force 152 1 [(4372, 3), (7778, 2)] 9954538,
  .force 71 1 [(4810, 3), (6627, 2)] 3856732,
  .force 11 1 [(6697, 3), (4973, 2)] 79636304,
  .force 216 1 [(7227, 3), (3192, 2)] 15662335,
  .force 213 1 [(4719, 3), (5998, 2)] 29863614,
  .force 227 1 [(4589, 3), (6208, 2)] 29863614,
  .force 197 1 [(7233, 3), (3175, 2)] 13562333,
  .force 194 1 [(7351, 3), (3114, 2)] 784665,
  .force 194 1 [(6092, 3), (3743, 2)] 19909076,
  .force 8 1 [(6708, 3), (4942, 2)] 31896216,
  .force 142 1 [(4415, 3), (7654, 2)] 27831012,
  .force 150 1 [(6079, 3), (3829, 2)] 9954538,
  .force 134 1 [(4783, 3), (6004, 2)] 4065204,
  .force 152 1 [(6062, 3), (3937, 2)] 2032602,
  .force 836 2 [(3967, 3), (6189, 1)] 29863614,
  .force 381 2 [(5323, 3), (7513, 1)] 9954538,
  .force 263 2 [(7659, 3), (5100, 1)] 19909076,
  .force 558 2 [(6079, 3), (1372, 1)] 655327,
  .force 333 2 [(5549, 3), (6263, 1)] 9954538,
  .force 366 2 [(6103, 3), (3792, 1)] 9954538,
  .force 472 2 [(7665, 3), (813, 1)] 13245326,
  .force 316 2 [(5694, 3), (7035, 1)] 1991854,
  .force 387 2 [(5496, 3), (5847, 1)] 7888474,
  .force 285 2 [(7994, 3), (3208, 1)] 9954538,
  .force 379 2 [(6719, 3), (3026, 1)] 9954538,
  .force 827 2 [(3837, 3), (7071, 1)] 19909076,
  .force 265 2 [(7232, 3), (5711, 1)] 9954538,
  .force 298 2 [(7657, 3), (3038, 1)] 12234992,
  .force 472 2 [(7659, 3), (834, 1)] 9954538,
  .force 330 2 [(6280, 3), (3620, 1)] 19909076,
  .force 407 2 [(5293, 3), (7542, 1)] 19909076,
  .force 316 2 [(5545, 3), (7297, 1)] 2073350,
  .force 472 2 [(7658, 3), (837, 1)] 15002630,
  .force 482 2 [(7752, 3), (559, 1)] 31896216,
  .force 368 2 [(6079, 3), (3842, 1)] 3988695,
  .force 318 2 [(5483, 3), (8148, 1)] 19909076,
  .force 376 2 [(6731, 3), (3029, 1)] 2774992,
  .force 347 2 [(6844, 3), (2994, 1)] 13180334,
  .force 558 2 [(6071, 3), (1481, 1)] 9954538,
  .force 343 2 [(6839, 3), (3029, 1)] 5146944,
  .force 890 2 [(3706, 3), (5903, 1)] 7921936
]

private def certR4S5S4C10 : List DualEntry := [
  .force 307 2 [(5703, 3), (7234, 1)] 9954538,
  .force 267 2 [(7994, 3), (4993, 1)] 29863614,
  .force 368 2 [(6073, 3), (3939, 1)] 27907521,
  .force 391 2 [(5272, 3), (8645, 1)] 6933698,
  .force 318 2 [(5549, 3), (7278, 1)] 9954538,
  .force 343 2 [(6838, 3), (3038, 1)] 26749272,
  .force 380 2 [(6719, 3), (3015, 1)] 9954538,
  .force 347 2 [(6329, 3), (3370, 1)] 39818152,
  .force 822 2 [(3967, 3), (7060, 1)] 57100507,
  .force 401 2 [(4497, 2), (6132, 2)] 71239633,
  .force 658 2 [(2579, 2), (7283, 2)] 10053390,
  .force 397 2 [(4242, 2), (7190, 2)] 38304186,
  .force 299 2 [(4467, 2), (8031, 2)] 30072086,
  .force 658 2 [(2335, 2), (8427, 2)] 89799314,
  .force 401 2 [(4632, 2), (5997, 2)] 29863614,
  .force 399 2 [(4630, 2), (6015, 2)] 9954538,
  .force 332 2 [(4242, 2), (8029, 2)] 78906303,
  .force 401 2 [(4787, 2), (5940, 2)] 69681766,
  .force 328 2 [(4776, 2), (6175, 2)] 9954538,
  .force 674 3 [(7675, 2), (1206, 1)] 19909076,
  .force 839 3 [(2566, 2), (8658, 1)] 21941678,
  .force 516 3 [(5766, 2), (7493, 1)] 9746066,
  .force 868 3 [(2686, 2), (5902, 1)] 17587234,
  .force 675 3 [(7585, 2), (1443, 1)] 21840267,
  .force 838 3 [(2762, 2), (7819, 1)] 9954538,
  .force 542 3 [(5725, 2), (5891, 1)] 9954538,
  .force 672 3 [(7625, 2), (1456, 1)] 11778668,
  .force 866 3 [(2292, 2), (8658, 1)] 6953186,
  .force 557 3 [(5326, 2), (6262, 1)] 18293418,
  .force 841 3 [(2686, 2), (7555, 1)] 9954538,
  .force 671 3 [(8070, 2), (1061, 1)] 83028588,
  .force 675 3 [(7934, 2), (1079, 1)] 39818152,
  .force 837 3 [(2805, 2), (8377, 1)] 6691925,
  .force 838 3 [(2768, 2), (7783, 1)] 7269874,
  .force 853 4 [(1431, 1), (8750, 1)] 9954538,
  .force 855 4 [(1229, 1), (8325, 1)] 14329625,
  .force 868 4 [(1486, 1), (6240, 1)] 14100510,
  .force 715 4 [(5090, 1), (8325, 1)] 7612053,
  .force 855 4 [(1520, 1), (7892, 1)] 9954538,
  .force 960 1 [(4743, 4), (5615, 1)] 3711001,
  .force 964 1 [(5551, 4), (1374, 1)] 9954538,
  .force 969 1 [(5612, 4), (1039, 1)] 9954538,
  .force 1091 1 [(5657, 4), (859, 1)] 9954538,
  .force 1407 1 [(5414, 4), (1409, 1)] 9954538,
  .force 1408 1 [(5419, 4), (1338, 1)] 59727228,
  .force 1025 1 [(3768, 3), (5326, 2)] 9954538,
  .force 964 1 [(3922, 3), (5357, 2)] 19909076,
  .force 968 1 [(3907, 3), (5364, 2)] 9954538,
  .force 966 1 [(5458, 3), (2812, 2)] 5197341,
  .force 1025 1 [(5420, 3), (2618, 2)] 17989577,
  .force 986 1 [(3879, 3), (5308, 2)] 29863614,
  .force 962 1 [(3915, 3), (5361, 2)] 9954538,
  .force 960 1 [(3834, 3), (5399, 2)] 9954538,
  .force 962 1 [(3720, 3), (5587, 2)] 11987140,
  .force 965 1 [(5601, 3), (2487, 2)] 4809026,
  .force 967 1 [(3708, 3), (5589, 2)] 13564850,
  .force 955 1 [(5532, 3), (2864, 2)] 19909076,
  .force 1330 2 [(4407, 3), (1423, 1)] 24803928,
  .force 1330 2 [(4394, 3), (1517, 1)] 9954538,
  .force 1330 2 [(4411, 3), (1420, 1)] 19909076,
  .force 1107 2 [(5698, 3), (180, 1)] 87999092,
  .force 973 2 [(3913, 3), (4585, 1)] 9954538,
  .force 1014 2 [(3623, 3), (4944, 1)] 9954538,
  .force 1107 2 [(3908, 3), (4151, 1)] 9954538,
  .force 979 2 [(4782, 3), (1173, 1)] 39818152,
  .force 977 2 [(3777, 3), (4767, 1)] 5889334,
  .force 1001 2 [(2403, 2), (4870, 2)] 19909076,
  .force 1226 2 [(2763, 2), (4285, 2)] 19909076,
  .force 1226 2 [(2167, 2), (4881, 2)] 7921936,
  .force 978 2 [(2663, 2), (4688, 2)] 9954538,
  .force 990 3 [(3776, 2), (1460, 1)] 39818152,
  .force 990 3 [(3781, 2), (1456, 1)] 14019742,
  .force 1122 3 [(3935, 2), (558, 1)] 29863614,
  .force 1002 3 [(2800, 2), (3426, 1)] 21941678,
  .force 1122 3 [(4909, 2), (186, 1)] 19909076,
  .force 1122 3 [(2795, 2), (3028, 1)] 9954538,
  .force 1122 3 [(2801, 2), (3015, 1)] 5640397
]

def certR4S5Shard4 : List DualEntry :=
  (((certR4S5S4C0 ++ certR4S5S4C1) ++ (certR4S5S4C2 ++ (certR4S5S4C3 ++ certR4S5S4C4))) ++ ((certR4S5S4C5 ++ (certR4S5S4C6 ++ certR4S5S4C7)) ++ (certR4S5S4C8 ++ (certR4S5S4C9 ++ certR4S5S4C10))))

def certR4S5Entries : List DualEntry :=
  ((certR4S5Shard0 ++ certR4S5Shard1) ++ (certR4S5Shard2 ++ (certR4S5Shard3 ++ certR4S5Shard4)))

end KS45KerR3

private theorem KS45KerR3.certR4S5_ok :
    KS45KerR3.checkGeneralDualCert 4 5 11 14 KS45KerR3.certR4S5D KS45KerR3.certR4S5Num KS45KerR3.certR4S5Den KS45KerR3.certR4S5Entries = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  have hks : KS45SupR3.KSHyp 4 5 :=
    KS45KerR3.ks_of_general_dual_cert (r := 4) (s := 5) (dL := 11) (dM := 14)
      (D := KS45KerR3.certR4S5D) (num_c := KS45KerR3.certR4S5Num) (den_c := KS45KerR3.certR4S5Den)
      (by decide) (by decide) (by decide) (by decide)
      (by unfold KS45SupR3.starCard KS45KerR3.certR4S5Num KS45KerR3.certR4S5Den; decide)
      KS45KerR3.certR4S5Entries KS45KerR3.certR4S5_ok
  intro F hFr hFsh hFM
  have hres := hks (by omega) F hFr hFsh hFM
  simpa [KS45SupR3.starCard] using hres
