import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
Pure-kernel proof of `(KS_{5, 2})` (`OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1.H1`),
closing the `(r = 5, s = 2)` Kleitman-point inequality at `n = 15` via Track 90's zero-branching
homogeneous shifted-closure dual LP certificate (`2,176` exact rational rows).
-/

namespace KS52Support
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

end KS52Support


/-
# Zero-Mathlib Pure-Kernel Dual LP Checker for `(KS_{r, 2})`

Standalone Lean 4 core (`Init`-only, zero Mathlib imports) definitions of `BinTree`,
strictly-sorted `List Nat` combinatorics, `combos`, `DualEntry`, `stepEntry`, and
`checkDualCert`. Separating this kernel checker from Mathlib proofs allows `CertDataR4`
and `CertDataR5` to run `decide +kernel` in `< 1 GB` RAM!
-/

namespace Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean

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

def set {α : Type} : {d : Nat} → BinTree α d → Nat → α → BinTree α d
  | 0, .leaf _, _, v => .leaf v
  | _ + 1, .node l r, i, v =>
    if i % 2 == 0 then .node (l.set (i / 2) v) r else .node l (r.set (i / 2) v)

def modify {α : Type} : {d : Nat} → BinTree α d → Nat → (α → α) → BinTree α d
  | 0, .leaf w, _, f => .leaf (f w)
  | _ + 1, .node l r, i, f =>
    if i % 2 == 0 then .node (l.modify (i / 2) f) r else .node l (r.modify (i / 2) f)

def ofListAux {α : Type} {d : Nat} : List α → Nat → BinTree (Option α) d → BinTree (Option α) d
  | [], _, t => t
  | x :: xs, idx, t => ofListAux xs (idx + 1) (t.set idx (some x))

def ofListOpt {α : Type} (d : Nat) (xs : List α) : BinTree (Option α) d :=
  ofListAux xs 0 (replicate none d)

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

def notMemList (u : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (u ≠ x) && notMemList u xs

def sortedDisj : List Nat → List Nat → Bool
  | [], _ => true
  | a :: as, bs => notMemList a bs && sortedDisj as bs

def isForbAux (t : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (3 * t + 2 ≤ x) && isForbAux (t + 1) xs

def isForb (xs : List Nat) : Bool := isForbAux 0 xs

def combosFuel : Nat → Nat → Nat → List (List Nat)
  | 0, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | _ + 1, _, 0 => [[]]
  | rem + 1, start, k + 1 =>
    (combosFuel rem (start + 1) k).map (start :: ·) ++ combosFuel rem (start + 1) (k + 1)

def combos (n k : Nat) : List (List Nat) := combosFuel n 0 k

/- ### 3. Dual Certificate Entry Types & Pure-Kernel Checker -/

inductive DualEntry where
  | shL (i1 i2 : Nat) (w : Nat)
  | shM (j1 j2 : Nat) (w : Nat)
  | xy12 (i j : Nat) (e' a1 a2 : List Nat) (w : Nat)
  | xy21 (i j : Nat) (e1 e2 a' : List Nat) (u : Nat) (w : Nat)
  | part (i j1 j2 : Nat) (w : Nat)

def stepEntry {dL dM : Nat} (nB r : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM)
    (state : Bool × BinTree Int dL × BinTree Int dM)
    (entry : DualEntry) : Bool × BinTree Int dL × BinTree Int dM :=
  if !state.1 then state else
  let accL := state.2.1
  let accM := state.2.2
  match entry with
  | .shL i1 i2 w =>
    if i1 < 2 ^ dL && i2 < 2 ^ dL then
      match L_tree.get i1, L_tree.get i2 with
      | some e1, some e2 =>
        if domList e2 e1 then
          let wi : Int := Int.ofNat w
          (true, (accL.modify i1 (· + wi)).modify i2 (· + (-wi)), accM)
        else (false, accL, accM)
      | _, _ => (false, accL, accM)
    else (false, accL, accM)
  | .shM j1 j2 w =>
    if j1 < 2 ^ dM && j2 < 2 ^ dM then
      match M_tree.get j1, M_tree.get j2 with
      | some a1, some a2 =>
        if domList a1 a2 then
          let wi : Int := Int.ofNat w
          (true, accL, (accM.modify j1 (· + wi)).modify j2 (· + (-wi)))
        else (false, accL, accM)
      | _, _ => (false, accL, accM)
    else (false, accL, accM)
  | .xy12 i j e' a1 a2 w =>
    if i < 2 ^ dL && j < 2 ^ dM then
      match L_tree.get i, M_tree.get j with
      | some e, some a =>
        if isSortedLt nB e' && isSortedLt nB a1 && isSortedLt nB a2 &&
           domList e' e && domList a1 a && domList a2 a &&
           sortedDisj e' a1 && sortedDisj e' a2 && sortedDisj a1 a2 &&
           decide (e'.length = r - 1) && decide (a1.length = r) && decide (a2.length = r) then
          let wi : Int := Int.ofNat w
          (true, accL.modify i (· + wi), accM.modify j (· + (-wi)))
        else (false, accL, accM)
      | _, _ => (false, accL, accM)
    else (false, accL, accM)
  | .xy21 i j e1 e2 a' u w =>
    if i < 2 ^ dL && j < 2 ^ dM then
      match L_tree.get i, M_tree.get j with
      | some e, some a =>
        if isSortedLt nB e1 && isSortedLt nB e2 && isSortedLt nB a' &&
           domList e1 e && domList e2 e && domList a' a &&
           decide (u < nB) && notMemList u e1 && notMemList u e2 && notMemList u a' &&
           sortedDisj e1 e2 && sortedDisj e1 a' && sortedDisj e2 a' &&
           decide (e1.length = r - 1) && decide (e2.length = r - 1) && decide (a'.length = r) then
          let wi : Int := Int.ofNat w
          (true, accL.modify i (· + wi), accM.modify j (· + (-wi)))
        else (false, accL, accM)
      | _, _ => (false, accL, accM)
    else (false, accL, accM)
  | .part i j1 j2 w =>
    if i < 2 ^ dL && j1 < 2 ^ dM && j2 < 2 ^ dM then
      match L_tree.get i, M_tree.get j1, M_tree.get j2 with
      | some e, some a1, some a2 =>
        if sortedDisj e a1 && sortedDisj e a2 && sortedDisj a1 a2 then
          let wi : Int := Int.ofNat w
          (true, accL.modify i (· + wi), (accM.modify j1 (· + (-wi))).modify j2 (· + (-wi)))
        else (false, accL, accM)
      | _, _, _ => (false, accL, accM)
    else (false, accL, accM)

def checkDualCert (r dL dM : Nat) (D num_c den_c : Nat) (entries : List DualEntry) : Bool :=
  let nB := 3 * r - 1
  let L_list := combos nB (r - 1)
  let M_list := combos nB r
  if !(decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) then
    false
  else
    let L_tree : BinTree (Option (List Nat)) dL := BinTree.ofListOpt dL L_list
    let M_tree : BinTree (Option (List Nat)) dM := BinTree.ofListOpt dM M_list
    let init : Bool × BinTree Int dL × BinTree Int dM :=
      (true, BinTree.replicate 0 dL, BinTree.replicate 0 dM)
    let res := entries.foldl (stepEntry nB r L_tree M_tree) init
    let reqL : Int := Int.ofNat D * Int.ofNat num_c
    let reqM : Int := Int.ofNat D * Int.ofNat den_c
    res.1 &&
      BinTree.allPair (fun opt v =>
        match opt with
        | none => true
        | some e => isForb e || decide (reqL ≤ v)) L_tree res.2.1 &&
      BinTree.allPair (fun opt v =>
        match opt with
        | none => true
        | some _ => decide (0 ≤ reqM + v)) M_tree res.2.2

end Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean


/-
# Pure-Kernel Zero-Branching Dual LP Certificate Soundness for `(KS_{r, 2})`

Generic, all-rank (`r ≥ 2`) pure-kernel soundness theorem `ks_s2_of_dual_cert` for
Track 90's zero-branching homogeneous shifted-closure partition dual certificates
(`shL`, `shM`, `xy12`, `xy21`, `part`).

All finite combinatorics run on `BinTree` + strictly-sorted `List Nat` inside the Lean 4
kernel (`decide +kernel`), with zero `native_decide`, zero `sorry`, and zero custom axioms.
-/

namespace Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean

open Finset Nat
open KS52Support

/- ### 1. Complete Binary Trees of Depth `d` (Lemmas) -/

namespace BinTree

lemma get_replicate {α : Type} (v : α) : ∀ (d i : Nat), (replicate v d).get i = v
  | 0, _ => rfl
  | d + 1, i => by
    simp only [replicate, get]
    split_ifs <;> exact get_replicate v d (i / 2)

lemma get_set_eq {α : Type} : ∀ {d : Nat} (t : BinTree α d) (i : Nat) (v : α),
    (t.set i v).get i = v
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, i, v => by
    simp only [set]
    by_cases h : (i % 2 == 0) = true
    · simp only [h, ↓reduceIte, get]; exact get_set_eq l (i / 2) v
    · simp only [h, Bool.false_eq_true, ↓reduceIte, get]; exact get_set_eq r (i / 2) v

lemma get_set_ne {α : Type} : ∀ {d : Nat} (t : BinTree α d) {i j : Nat}
    (_hi : i < 2 ^ d) (_hj : j < 2 ^ d) (_hne : i ≠ j) (v : α),
    (t.set i v).get j = t.get j
  | 0, .leaf _, i, j, hi, hj, hne, _ => by omega
  | d + 1, .node l r, i, j, hi, hj, hne, v => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [set]
    by_cases h1 : (i % 2 == 0) = true <;> by_cases h2 : (j % 2 == 0) = true
    · simp only [h1, h2, ↓reduceIte, get]
      have hne' : i / 2 ≠ j / 2 := by
        have hi0 : i % 2 = 0 := by simpa using h1
        have hj0 : j % 2 = 0 := by simpa using h2
        omega
      exact get_set_ne l (by omega) (by omega) hne' v
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, get]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, get]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, get]
      have hi1 : i % 2 = 1 := by
        have hne0 : i % 2 ≠ 0 := by simpa using h1
        omega
      have hj1 : j % 2 = 1 := by
        have hne0 : j % 2 ≠ 0 := by simpa using h2
        omega
      have hne' : i / 2 ≠ j / 2 := by omega
      exact get_set_ne r (by omega) (by omega) hne' v

lemma get_ofListAux {α : Type} {d : Nat} : ∀ (xs : List α) (idx : Nat) (t : BinTree (Option α) d)
    (_hfit : idx + xs.length ≤ 2 ^ d) (j : Nat) (_hj : j < 2 ^ d),
    (ofListAux xs idx t).get j =
      if h : idx ≤ j ∧ j < idx + xs.length then some (xs[j - idx]'(by omega)) else t.get j
  | [], idx, t, _, j, _ => by
    simp only [ofListAux, List.length_nil, Nat.add_zero]
    split_ifs with h
    · omega
    · rfl
  | x :: xs, idx, t, hfit, j, hj => by
    simp only [ofListAux, List.length_cons] at hfit ⊢
    rw [get_ofListAux xs (idx + 1) (t.set idx (some x)) (by omega) j hj]
    by_cases h1 : idx + 1 ≤ j ∧ j < idx + 1 + xs.length
    · rw [dif_pos h1]
      have h2 : idx ≤ j ∧ j < idx + (xs.length + 1) := by omega
      rw [dif_pos h2]
      have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
      simp [hsub]
    · rw [dif_neg h1]
      by_cases hjeq : j = idx
      · subst hjeq
        have h2 : j ≤ j ∧ j < j + (xs.length + 1) := by omega
        rw [dif_pos h2, get_set_eq]
        simp
      · have h2 : ¬ (idx ≤ j ∧ j < idx + (xs.length + 1)) := by omega
        rw [dif_neg h2, get_set_ne t (by omega) hj (Ne.symm hjeq)]

lemma get_ofListOpt {α : Type} (d : Nat) (xs : List α) (hfit : xs.length ≤ 2 ^ d)
    (j : Nat) (hj : j < 2 ^ d) :
    (ofListOpt d xs).get j = if h : j < xs.length then some (xs[j]'h) else none := by
  unfold ofListOpt
  rw [get_ofListAux xs 0 (replicate none d) (by simpa using hfit) j hj]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, get_replicate]

lemma dot_replicate_zero : ∀ (d : Nat) (f : Nat → Int), (replicate (0 : Int) d).dot f = 0
  | 0, _ => by simp [replicate, dot]
  | d + 1, f => by simp [replicate, dot, dot_replicate_zero d]

lemma dot_modify_add : ∀ {d : Nat} (t : BinTree Int d) (f : Nat → Int) (i : Nat)
    (_hi : i < 2 ^ d) (c : Int),
    (t.modify i (· + c)).dot f = t.dot f + c * f i
  | 0, .leaf w, f, i, hi, c => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [modify, dot]
    ring
  | d + 1, .node l r, f, i, hi, c => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [modify]
    by_cases h : (i % 2 == 0) = true
    · have hi0 : i % 2 = 0 := by simpa using h
      simp only [h, ↓reduceIte, dot]
      rw [dot_modify_add l (fun k => f (2 * k)) (i / 2) (by omega) c]
      have h2 : 2 * (i / 2) = i := by omega
      rw [h2]; ring
    · have hi1 : i % 2 = 1 := by
        have hne0 : i % 2 ≠ 0 := by simpa using h
        omega
      simp only [h, Bool.false_eq_true, ↓reduceIte, dot]
      rw [dot_modify_add r (fun k => f (2 * k + 1)) (i / 2) (by omega) c]
      have h2 : 2 * (i / 2) + 1 = i := by omega
      rw [h2]; ring

private lemma sum_range_two_mul (g : Nat → Int) :
    ∀ n : Nat, ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul g n, Finset.sum_range_succ]
    ring

/-- Sum of `f i` for `i < 2 ^ d`. -/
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

/- ### 2. Strictly-Sorted `List Nat` Combinatorics (Lemmas) -/

/-- Convert a list of naturals `< n` to `Finset (Fin n)` (dropping out-of-range elements). -/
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

lemma notMemList_not_mem {n : Nat} : ∀ (u : Fin n) (xs : List Nat),
    notMemList u.val xs = true → u ∉ toFinset n xs
  | u, [], _ => by simp [toFinset]
  | u, x :: xs, h => by
    simp only [notMemList, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [mem_toFinset_iff, List.mem_cons]
    rintro (hux | hmem)
    · exact h.1 hux
    · exact notMemList_not_mem u xs h.2 ((mem_toFinset_iff xs u).mpr hmem)

lemma sortedDisj_disjoint {n : Nat} : ∀ (xs ys : List Nat),
    isSortedLt n xs = true → isSortedLt n ys = true → sortedDisj xs ys = true →
    Disjoint (toFinset n xs) (toFinset n ys)
  | [], ys, _, _, _ => by simp [toFinset]
  | a :: as, bs, ha, hb, hd => by
    simp only [sortedDisj, Bool.and_eq_true] at hd
    rw [Finset.disjoint_left]
    intro v hva hvb
    rw [mem_toFinset_iff] at hva
    rcases List.mem_cons.mp hva with hva_eq | hva_tail
    · have ha_lt : a < n := isSortedLt_lt (a :: as) ha a (by simp)
      have hv_eq : v = ⟨a, ha_lt⟩ := Fin.ext hva_eq
      exact notMemList_not_mem ⟨a, ha_lt⟩ bs hd.1 (hv_eq ▸ hvb)
    · have hdisj := sortedDisj_disjoint as bs (isSortedLt_tail a as ha) hb hd.2
      exact Finset.disjoint_left.mp hdisj ((mem_toFinset_iff as v).mpr hva_tail) hvb

/- ### 3. Core Shifted-Dominance Lemma (`shifted_of_domList`) -/

private lemma shift_replace_local {n : ℕ} {F : Finset (Finset (Fin n))} (hsh : IsShifted F)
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
      have hdom' : domList (a :: as) (a :: bs) = true := by
        simp [domList, hdom.2]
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
      have hdom' : domList (a :: as) (a :: stepDown as bs) = true := by
        simp [domList, hdom_t]
      have hd' : domDist (a :: as) (a :: stepDown as bs) < domDist (a :: as) (a :: bs) := by
        simp only [domDist]; omega
      have ha_lt_u : a < u.val := by
        apply ha_lt_tail u.val
        rw [← mem_toFinset_iff, hset_t]
        exact Finset.mem_insert_self u _
      have ha_lt_v : a < v.val := by
        have : u.val < v.val := huv
        omega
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

/-- **Shifted Dominance (`shifted_of_domList`):** If `F` is shifted on `Fin n` and `xs ≤ ys`
componentwise (both strictly sorted `< n`), then `toFinset ys ∈ F → toFinset xs ∈ F`. -/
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

/- ### 4. Embedding `Fin nB ↪ Fin m` (`nB < m`) & Lifting `shifted_of_domList` -/

private def embFin {n m : Nat} (h : n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)⟩

private lemma top_notMem_map_embFin {n m : Nat} (h : n < m) (A : Finset (Fin n)) :
    (⟨n, h⟩ : Fin m) ∉ A.map (embFin (by omega)) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ hi
  have : i.val = n := congrArg Fin.val hi
  have := i.isLt; omega

private lemma toFinset_map_embFin {n m : Nat} (hnm : n ≤ m) (xs : List Nat)
    (hxs : isSortedLt n xs = true) :
    (toFinset n xs).map (embFin hnm) = toFinset m xs := by
  ext z
  simp only [Finset.mem_map, mem_toFinset_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hz
    have hzlt : z.val < n := isSortedLt_lt xs hxs z.val hz
    exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩

private lemma isSortedLt_mono {n m : Nat} (hnm : n ≤ m) :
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
      | nil =>
        intro hp _
        simp [isSortedLt.go, hp, hnm]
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

/-- Link shifted-dominance: if `xs ≤ ys` componentwise in `Fin n`, then
`insert ⟨n, hnm⟩ ys ∈ F → insert ⟨n, hnm⟩ xs ∈ F`. -/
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

/-- Base shifted-dominance: if `xs ≤ ys` componentwise in `Fin n`, then `ys ∈ F → xs ∈ F`. -/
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

/- ### 5. All-Rank Forbidden Link Theorem (`isForb → x e = 0`) -/

private def arithList (start step : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => start :: arithList (start + step) step k

private lemma isSortedLt_go_arithList :
    ∀ (k prev start n : Nat), prev < start → start + (k - 1) * 3 < n →
      isSortedLt.go n prev (arithList start 3 k) = true
  | 0, _, _, _, _, _ => rfl
  | 1, prev, start, n, hps, hsn => by
    simp only [arithList, isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hps, by omega⟩, trivial⟩
  | k + 2, prev, start, n, hps, hsn => by
    have hrec := isSortedLt_go_arithList (k + 1) start (start + 3) n (by omega) (by omega)
    change (decide (prev < start) && decide (start < n) &&
      isSortedLt.go n start (arithList (start + 3) 3 (k + 1))) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hps, by omega⟩, hrec⟩

private lemma isSortedLt_arithList (start k n : Nat) (hbound : start + (k - 1) * 3 < n) :
    isSortedLt n (arithList start 3 k) = true := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero =>
      simp only [arithList, isSortedLt, isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, trivial⟩
    | succ k'' =>
      have hrec := isSortedLt_go_arithList (k'' + 1) start (start + 3) n (by omega) (by omega)
      change (decide (start < n) && isSortedLt.go n start (arithList (start + 3) 3 (k'' + 1))) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hrec⟩

private lemma mem_arithList_iff :
    ∀ (k start v : Nat), v ∈ arithList start 3 k ↔ ∃ i < k, v = start + i * 3
  | 0, _, _ => by simp [arithList]
  | k + 1, start, v => by
    simp only [arithList, List.mem_cons, mem_arithList_iff k (start + 3) v]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨i + 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (by omega)
      | succ j => exact Or.inr ⟨j, by omega, by omega⟩

private lemma domList_arithList_of_isForbAux (a : Nat) (ha : a ≤ 2) :
    ∀ (t : Nat) (xs : List Nat), isForbAux t xs = true →
      domList (arithList (3 * t + a) 3 xs.length) xs = true
  | _, [], _ => rfl
  | t, x :: xs, hf => by
    simp only [isForbAux, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [List.length_cons, arithList, domList, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have h := domList_arithList_of_isForbAux a ha (t + 1) xs hf.2
    simpa [show 3 * (t + 1) + a = 3 * t + a + 3 by omega] using h

private lemma three_matching_contradiction {n : Nat} {F : Finset (Finset (Fin n))}
    (hM : ¬ F.HasHypergraphMatching 3) {E0 E1 E2 : Finset (Fin n)}
    (h0 : E0 ∈ F) (h1 : E1 ∈ F) (h2 : E2 ∈ F)
    (hne0 : E0.Nonempty) (hne1 : E1.Nonempty) (hne2 : E2.Nonempty)
    (hd01 : Disjoint E0 E1) (hd02 : Disjoint E0 E2) (hd12 : Disjoint E1 E2) : False := by
  have hne01 : E0 ≠ E1 := fun h => hne1.ne_empty (by have := hd01; rw [h, Finset.disjoint_self_iff_empty] at this; exact this)
  have hne02 : E0 ≠ E2 := fun h => hne2.ne_empty (by have := hd02; rw [h, Finset.disjoint_self_iff_empty] at this; exact this)
  have hne12 : E1 ≠ E2 := fun h => hne2.ne_empty (by have := hd12; rw [h, Finset.disjoint_self_iff_empty] at this; exact this)
  apply hM
  refine ⟨{E0, E1, E2}, ?_, ?_, ?_⟩
  · intro E hE; simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne12), Finset.card_singleton]
  · intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact (hXY rfl).elim
    · exact hd01
    · exact hd02
    · exact hd01.symm
    · exact (hXY rfl).elim
    · exact hd12
    · exact hd02.symm
    · exact hd12.symm
    · exact (hXY rfl).elim

/-- **All-Rank Forbidden Link Lemma:** For `r ≥ 2`, `nB = 3 * r - 1`, if `e` has length `r - 1`
and `isForb e = true` (`∀ t, e[t] ≥ 3 * t + 2`), then `insert last e ∉ F`! -/
lemma forbidden_not_mem_link {r : Nat} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin (3 * r)))} (hsh : IsShifted F) (hM : ¬ F.HasHypergraphMatching 3)
    {e : List Nat} (he_sort : isSortedLt (3 * r - 1) e = true) (he_len : e.length = r - 1)
    (he_forb : isForb e = true) :
    insert (⟨3 * r - 1, by omega⟩ : Fin (3 * r))
      ((toFinset (3 * r - 1) e).map (embFin (by omega))) ∉ F := by
  intro hmem
  set nB := 3 * r - 1
  have hnB_lt : nB < 3 * r := by omega
  set e0 := arithList 0 3 (r - 1)
  set e1 := arithList 1 3 (r - 1)
  set e2 := arithList 2 3 (r - 1)
  have hs0 : isSortedLt nB e0 = true := isSortedLt_arithList 0 (r - 1) nB (by omega)
  have hs1 : isSortedLt nB e1 = true := isSortedLt_arithList 1 (r - 1) nB (by omega)
  have hs2 : isSortedLt nB e2 = true := isSortedLt_arithList 2 (r - 1) nB (by omega)
  have hd0 : domList e0 e = true := by
    have := domList_arithList_of_isForbAux 0 (by omega) 0 e he_forb
    simpa [he_len, e0] using this
  have hd1 : domList e1 e = true := by
    have := domList_arithList_of_isForbAux 1 (by omega) 0 e he_forb
    simpa [he_len, e1] using this
  have hd2 : domList e2 e = true := by
    have := domList_arithList_of_isForbAux 2 (by omega) 0 e he_forb
    simpa [he_len, e2] using this
  set last : Fin (3 * r) := ⟨nB, hnB_lt⟩
  have hL0 : insert last ((toFinset nB e0).map (embFin (by omega))) ∈ F :=
    link_shifted_of_domList hnB_lt hsh hs0 he_sort hd0 hmem
  have hL1 : insert last ((toFinset nB e1).map (embFin (by omega))) ∈ F :=
    link_shifted_of_domList hnB_lt hsh hs1 he_sort hd1 hmem
  have hL2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F :=
    link_shifted_of_domList hnB_lt hsh hs2 he_sort hd2 hmem
  set u : Fin (3 * r) := ⟨3 * r - 3, by omega⟩
  set v : Fin (3 * r) := ⟨3 * r - 2, by omega⟩
  set E0 : Finset (Fin (3 * r)) := insert last ((toFinset nB e0).map (embFin (by omega)))
  set E1 : Finset (Fin (3 * r)) := insert u ((toFinset nB e1).map (embFin (by omega)))
  set E2 : Finset (Fin (3 * r)) := insert v ((toFinset nB e2).map (embFin (by omega)))
  have hmem_info : ∀ (a : Nat), a ≤ 2 → ∀ (z : Fin (3 * r)),
      z ∈ (toFinset nB (arithList a 3 (r - 1))).map (embFin (by omega)) →
      z.val < 3 * r - 3 ∧ z.val % 3 = a := by
    intro a ha z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨t, ht, hval⟩ := (mem_arithList_iff (r - 1) a i.val).mp ((mem_toFinset_iff _ i).mp hi)
    change i.val < 3 * r - 3 ∧ i.val % 3 = a
    omega
  have hu_not1 : u ∉ insert last ((toFinset nB e1).map (embFin (by omega))) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨by intro h; have := congrArg Fin.val h; dsimp [u, last] at this; omega, ?_⟩
    intro h; have := (hmem_info 1 (by omega) u h).1; dsimp [u] at this; omega
  have hv_not2 : v ∉ insert last ((toFinset nB e2).map (embFin (by omega))) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨by intro h; have := congrArg Fin.val h; dsimp [v, last] at this; omega, ?_⟩
    intro h; have := (hmem_info 2 (by omega) v h).1; dsimp [v] at this; omega
  have hE1_mem : E1 ∈ F := by
    have h1 := shift_replace_local hsh hL1 (show u < last from show u.val < last.val by dsimp [u, last]; omega)
      hu_not1 (Finset.mem_insert_self _ _)
    rwa [Finset.erase_insert (top_notMem_map_embFin hnB_lt (toFinset nB e1))] at h1
  have hE2_mem : E2 ∈ F := by
    have h2 := shift_replace_local hsh hL2 (show v < last from show v.val < last.val by dsimp [v, last]; omega)
      hv_not2 (Finset.mem_insert_self _ _)
    rwa [Finset.erase_insert (top_notMem_map_embFin hnB_lt (toFinset nB e2))] at h2
  have hd01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    simp only [E0, E1, Finset.mem_insert] at hz0 hz1
    rcases hz0 with rfl | hz0 <;> rcases hz1 with h1 | hz1
    · have := congrArg Fin.val h1; dsimp [last, u] at this; omega
    · have := (hmem_info 1 (by omega) last hz1).1; dsimp [last] at this; omega
    · have := (hmem_info 0 (by omega) z hz0).1; have h2 := congrArg Fin.val h1; dsimp [u] at h2; omega
    · have h0 := (hmem_info 0 (by omega) z hz0).2; have h1' := (hmem_info 1 (by omega) z hz1).2; omega
  have hd02 : Disjoint E0 E2 := by
    rw [Finset.disjoint_left]; intro z hz0 hz2
    simp only [E0, E2, Finset.mem_insert] at hz0 hz2
    rcases hz0 with rfl | hz0 <;> rcases hz2 with h2 | hz2
    · have := congrArg Fin.val h2; dsimp [last, v] at this; omega
    · have := (hmem_info 2 (by omega) last hz2).1; dsimp [last] at this; omega
    · have := (hmem_info 0 (by omega) z hz0).1; have h2' := congrArg Fin.val h2; dsimp [v] at h2'; omega
    · have h0 := (hmem_info 0 (by omega) z hz0).2; have h2' := (hmem_info 2 (by omega) z hz2).2; omega
  have hd12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [E1, E2, Finset.mem_insert] at hz1 hz2
    rcases hz1 with rfl | hz1 <;> rcases hz2 with h2 | hz2
    · have := congrArg Fin.val h2; dsimp [u, v] at this; omega
    · have := (hmem_info 2 (by omega) u hz2).1; dsimp [u] at this; omega
    · have := (hmem_info 1 (by omega) z hz1).1; have h2' := congrArg Fin.val h2; dsimp [v] at h2'; omega
    · have h1' := (hmem_info 1 (by omega) z hz1).2; have h2' := (hmem_info 2 (by omega) z hz2).2; omega
  exact three_matching_contradiction hM hL0 hE1_mem hE2_mem
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
    hd01 hd02 hd12

/- ### 6. Structurally Recursive Lexicographic Combinations Generator `combos` (Lemmas) -/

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
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    have := hSge v hv
    have := v.isLt
    omega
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
      refine List.nodup_append.mpr ⟨h1_nd.map (fun a b h => (List.cons.inj h).2), h2_nd, ?_⟩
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

/- ### 8. Row Soundness & Master Theorem `ks_s2_of_dual_cert` -/

private lemma map_embFin_disjoint {n m : Nat} (hnm : n ≤ m) {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (A.map (embFin hnm)) (B.map (embFin hnm)) := by
  rw [Finset.disjoint_left] at h ⊢
  intro z hz1 hz2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz1
  obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hz2
  have : j = i := (embFin hnm).injective hji
  subst this; exact h hi hj

private lemma stepEntry_sound {r dL dM : Nat} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r)))) (hsh : IsShifted F) (hM : ¬ F.HasHypergraphMatching 3)
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM)
    (hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e → isSortedLt (3 * r - 1) e = true ∧ e.length = r - 1)
    (hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a → isSortedLt (3 * r - 1) a = true ∧ a.length = r)
    (state : Bool × BinTree Int dL × BinTree Int dM) (entry : DualEntry) :
    let nB := 3 * r - 1
    let last : Fin (3 * r) := ⟨nB, by omega⟩
    let xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin (by omega))) ∈ F then 1 else 0
    let yF : Finset (Fin nB) → Int := fun S => if S.map (embFin (by omega)) ∉ F then 1 else 0
    let xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
    let yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
    (state.1 = true → state.2.1.dot xV + state.2.2.dot yV ≤ 0) →
    ((stepEntry nB r L_tree M_tree state entry).1 = true →
      (stepEntry nB r L_tree M_tree state entry).2.1.dot xV +
      (stepEntry nB r L_tree M_tree state entry).2.2.dot yV ≤ 0) := by
  intro nB last xF yF xV yV hprev hok
  have hnB_lt : nB < 3 * r := by omega
  have hst_true : state.1 = true := by
    by_contra hf
    have hf' : state.1 = false := Bool.eq_false_iff.mpr hf
    simp [stepEntry, hf'] at hok
  have hprev_le : state.2.1.dot xV + state.2.2.dot yV ≤ 0 := hprev hst_true
  simp only [stepEntry, hst_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases entry with
  | shL i1 i2 w =>
    simp only at hok ⊢
    by_cases hbd : (i1 < 2 ^ dL && i2 < 2 ^ dL) = true
    · simp only [hbd, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      cases h1 : L_tree.get i1 with
      | none => simp [h1] at hok
      | some e1 =>
        cases h2 : L_tree.get i2 with
        | none => simp [h1, h2] at hok
        | some e2 =>
          simp only [h1, h2] at hok ⊢
          by_cases hdom : domList e2 e1 = true
          · simp only [hdom, ↓reduceIte] at hok ⊢
            rw [BinTree.dot_modify_add _ _ i2 hbd.2, BinTree.dot_modify_add _ _ i1 hbd.1]
            have hrow : xV i1 - xV i2 ≤ 0 := by
              simp only [xV, h1, h2, xF]
              by_cases hm1 : insert last ((toFinset nB e1).map (embFin (by omega))) ∈ F
              · have hm2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F :=
                  link_shifted_of_domList hnB_lt hsh (hL_valid i2 e2 hbd.2 h2).1
                    (hL_valid i1 e1 hbd.1 h1).1 hdom hm1
                simp [hm1, hm2]
              · by_cases hm2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F <;>
                  simp [hm1, hm2]
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
          · simp [hdom] at hok
    · simp [hbd] at hok
  | shM j1 j2 w =>
    simp only at hok ⊢
    by_cases hbd : (j1 < 2 ^ dM && j2 < 2 ^ dM) = true
    · simp only [hbd, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      cases h1 : M_tree.get j1 with
      | none => simp [h1] at hok
      | some a1 =>
        cases h2 : M_tree.get j2 with
        | none => simp [h1, h2] at hok
        | some a2 =>
          simp only [h1, h2] at hok ⊢
          by_cases hdom : domList a1 a2 = true
          · simp only [hdom, ↓reduceIte] at hok ⊢
            rw [BinTree.dot_modify_add _ _ j2 hbd.2, BinTree.dot_modify_add _ _ j1 hbd.1]
            have hrow : yV j1 - yV j2 ≤ 0 := by
              simp only [yV, h1, h2, yF]
              by_cases hm2 : (toFinset nB a2).map (embFin (by omega)) ∈ F
              · have hm1 : (toFinset nB a1).map (embFin (by omega)) ∈ F :=
                  base_shifted_of_domList (by omega) hsh (hM_valid j1 a1 hbd.1 h1).1
                    (hM_valid j2 a2 hbd.2 h2).1 hdom hm2
                simp [hm1, hm2]
              · by_cases hm1 : (toFinset nB a1).map (embFin (by omega)) ∈ F <;>
                  simp [hm1, hm2]
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
          · simp [hdom] at hok
    · simp [hbd] at hok
  | xy12 i j e' a1 a2 w =>
    simp only at hok ⊢
    by_cases hbd : (i < 2 ^ dL && j < 2 ^ dM) = true
    · simp only [hbd, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      cases h1 : L_tree.get i with
      | none => simp [h1] at hok
      | some e =>
        cases h2 : M_tree.get j with
        | none => simp [h1, h2] at hok
        | some a =>
          simp only [h1, h2] at hok ⊢
          by_cases hchk : (isSortedLt nB e' && isSortedLt nB a1 && isSortedLt nB a2 &&
              domList e' e && domList a1 a && domList a2 a &&
              sortedDisj e' a1 && sortedDisj e' a2 && sortedDisj a1 a2 &&
              decide (e'.length = r - 1) && decide (a1.length = r) && decide (a2.length = r)) = true
          · simp only [hchk, ↓reduceIte] at hok ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hse', hsa1⟩, hsa2⟩, hde'⟩, hda1⟩, hda2⟩, hd_e1⟩, hd_e2⟩, hd_12⟩, hle'⟩, hla1⟩, hla2⟩
            rw [BinTree.dot_modify_add _ _ i hbd.1, BinTree.dot_modify_add _ _ j hbd.2]
            have hrow : xV i - yV j ≤ 0 := by
              simp only [xV, yV, h1, h2, xF, yF]
              by_cases hxe : insert last ((toFinset nB e).map (embFin (by omega))) ∈ F
              · by_cases hya : (toFinset nB a).map (embFin (by omega)) ∈ F
                · exfalso
                  have he'F : insert last ((toFinset nB e').map (embFin (by omega))) ∈ F :=
                    link_shifted_of_domList hnB_lt hsh hse' (hL_valid i e hbd.1 h1).1 hde' hxe
                  have ha1F : (toFinset nB a1).map (embFin (by omega)) ∈ F :=
                    base_shifted_of_domList (by omega) hsh hsa1 (hM_valid j a hbd.2 h2).1 hda1 hya
                  have ha2F : (toFinset nB a2).map (embFin (by omega)) ∈ F :=
                    base_shifted_of_domList (by omega) hsh hsa2 (hM_valid j a hbd.2 h2).1 hda2 hya
                  have hd1 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e' a1 hse' hsa1 hd_e1)
                  have hd2 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e' a2 hse' hsa2 hd_e2)
                  have hd3 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint a1 a2 hsa1 hsa2 hd_12)
                  have hne1 : ((toFinset nB a1).map (embFin (show nB ≤ 3 * r by omega))).Nonempty := by
                    apply Finset.card_pos.mp
                    rw [Finset.card_map, card_toFinset_of_isSortedLt a1 hsa1, hla1]; omega
                  have hne2 : ((toFinset nB a2).map (embFin (show nB ≤ 3 * r by omega))).Nonempty := by
                    apply Finset.card_pos.mp
                    rw [Finset.card_map, card_toFinset_of_isSortedLt a2 hsa2, hla2]; omega
                  exact three_matching_contradiction hM he'F ha1F ha2F
                    (Finset.insert_nonempty _ _) hne1 hne2
                    (Finset.disjoint_insert_left.mpr ⟨top_notMem_map_embFin hnB_lt _, hd1⟩)
                    (Finset.disjoint_insert_left.mpr ⟨top_notMem_map_embFin hnB_lt _, hd2⟩)
                    hd3
                · simp [hxe, hya]
              · by_cases hya : (toFinset nB a).map (embFin (by omega)) ∈ F <;> simp [hxe, hya]
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
          · simp [hchk] at hok
    · simp [hbd] at hok
  | xy21 i j e1 e2 a' u w =>
    simp only at hok ⊢
    by_cases hbd : (i < 2 ^ dL && j < 2 ^ dM) = true
    · simp only [hbd, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      cases h1 : L_tree.get i with
      | none => simp [h1] at hok
      | some e =>
        cases h2 : M_tree.get j with
        | none => simp [h1, h2] at hok
        | some a =>
          simp only [h1, h2] at hok ⊢
          by_cases hchk : (isSortedLt nB e1 && isSortedLt nB e2 && isSortedLt nB a' &&
              domList e1 e && domList e2 e && domList a' a &&
              decide (u < nB) && notMemList u e1 && notMemList u e2 && notMemList u a' &&
              sortedDisj e1 e2 && sortedDisj e1 a' && sortedDisj e2 a' &&
              decide (e1.length = r - 1) && decide (e2.length = r - 1) && decide (a'.length = r)) = true
          · simp only [hchk, ↓reduceIte] at hok ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hse1, hse2⟩, hsa'⟩, hde1⟩, hde2⟩, hda'⟩, hult⟩, hun1⟩, hun2⟩, huna⟩, hd_12⟩, hd_1a⟩, hd_2a⟩, hle1⟩, hle2⟩, hla'⟩
            rw [BinTree.dot_modify_add _ _ i hbd.1, BinTree.dot_modify_add _ _ j hbd.2]
            have hrow : xV i - yV j ≤ 0 := by
              simp only [xV, yV, h1, h2, xF, yF]
              by_cases hxe : insert last ((toFinset nB e).map (embFin (by omega))) ∈ F
              · by_cases hya : (toFinset nB a).map (embFin (by omega)) ∈ F
                · exfalso
                  have he1F : insert last ((toFinset nB e1).map (embFin (by omega))) ∈ F :=
                    link_shifted_of_domList hnB_lt hsh hse1 (hL_valid i e hbd.1 h1).1 hde1 hxe
                  have he2F_raw : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F :=
                    link_shifted_of_domList hnB_lt hsh hse2 (hL_valid i e hbd.1 h1).1 hde2 hxe
                  have ha'F : (toFinset nB a').map (embFin (by omega)) ∈ F :=
                    base_shifted_of_domList (by omega) hsh hsa' (hM_valid j a hbd.2 h2).1 hda' hya
                  set uF : Fin nB := ⟨u, hult⟩
                  set uTop : Fin (3 * r) := ⟨u, by omega⟩
                  have hu_lt : uTop < last := show uTop.val < last.val by dsimp [uTop, last]; omega
                  have hu_not_e1 : uTop ∉ (toFinset nB e1).map (embFin (show nB ≤ 3 * r by omega)) := by
                    intro h; obtain ⟨k, hk, hku⟩ := Finset.mem_map.mp h
                    have hval : k.val = u := congrArg Fin.val hku
                    have hkeq : k = uF := Fin.ext hval
                    exact notMemList_not_mem uF e1 hun1 (hkeq ▸ hk)
                  have hu_not_e2 : uTop ∉ (toFinset nB e2).map (embFin (show nB ≤ 3 * r by omega)) := by
                    intro h; obtain ⟨k, hk, hku⟩ := Finset.mem_map.mp h
                    have hval : k.val = u := congrArg Fin.val hku
                    have hkeq : k = uF := Fin.ext hval
                    exact notMemList_not_mem uF e2 hun2 (hkeq ▸ hk)
                  have hu_not_a' : uTop ∉ (toFinset nB a').map (embFin (show nB ≤ 3 * r by omega)) := by
                    intro h; obtain ⟨k, hk, hku⟩ := Finset.mem_map.mp h
                    have hval : k.val = u := congrArg Fin.val hku
                    have hkeq : k = uF := Fin.ext hval
                    exact notMemList_not_mem uF a' huna (hkeq ▸ hk)
                  have he2F : insert uTop ((toFinset nB e2).map (embFin (show nB ≤ 3 * r by omega))) ∈ F := by
                    have hsh2 := shift_replace_local hsh he2F_raw hu_lt
                      (by simp only [Finset.mem_insert, not_or]; exact ⟨hu_lt.ne, hu_not_e2⟩)
                      (Finset.mem_insert_self _ _)
                    rwa [Finset.erase_insert (top_notMem_map_embFin hnB_lt (toFinset nB e2))] at hsh2
                  have hd12 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e1 e2 hse1 hse2 hd_12)
                  have hd1a := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e1 a' hse1 hsa' hd_1a)
                  have hd2a := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e2 a' hse2 hsa' hd_2a)
                  have hne_a' : ((toFinset nB a').map (embFin (show nB ≤ 3 * r by omega))).Nonempty := by
                    apply Finset.card_pos.mp
                    rw [Finset.card_map, card_toFinset_of_isSortedLt a' hsa', hla']; omega
                  exact three_matching_contradiction hM he1F he2F ha'F
                    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) hne_a'
                    (Finset.disjoint_insert_left.mpr ⟨by
                      simp only [Finset.mem_insert, not_or]
                      exact ⟨hu_lt.ne.symm, top_notMem_map_embFin hnB_lt _⟩,
                      Finset.disjoint_insert_right.mpr ⟨hu_not_e1, hd12⟩⟩)
                    (Finset.disjoint_insert_left.mpr ⟨top_notMem_map_embFin hnB_lt _, hd1a⟩)
                    (Finset.disjoint_insert_left.mpr ⟨hu_not_a', hd2a⟩)
                · simp [hxe, hya]
              · by_cases hya : (toFinset nB a).map (embFin (by omega)) ∈ F <;> simp [hxe, hya]
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
          · simp [hchk] at hok
    · simp [hbd] at hok
  | part i j1 j2 w =>
    simp only at hok ⊢
    by_cases hbd : (i < 2 ^ dL && j1 < 2 ^ dM && j2 < 2 ^ dM) = true
    · simp only [hbd, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      cases h1 : L_tree.get i with
      | none => simp [h1] at hok
      | some e =>
        cases h2 : M_tree.get j1 with
        | none => simp [h1, h2] at hok
        | some a1 =>
          cases h3 : M_tree.get j2 with
          | none => simp [h1, h2, h3] at hok
          | some a2 =>
            simp only [h1, h2, h3] at hok ⊢
            by_cases hchk : (sortedDisj e a1 && sortedDisj e a2 && sortedDisj a1 a2) = true
            · simp only [hchk, ↓reduceIte] at hok ⊢
              simp only [Bool.and_eq_true] at hchk
              rcases hchk with ⟨⟨hd_e1, hd_e2⟩, hd_12⟩
              rw [BinTree.dot_modify_add _ _ i hbd.1.1,
                  BinTree.dot_modify_add _ _ j2 hbd.2,
                  BinTree.dot_modify_add _ _ j1 hbd.1.2]
              have hrow : xV i - yV j1 - yV j2 ≤ 0 := by
                simp only [xV, yV, h1, h2, h3, xF, yF]
                by_cases hxe : insert last ((toFinset nB e).map (embFin (by omega))) ∈ F
                · by_cases ha1 : (toFinset nB a1).map (embFin (by omega)) ∈ F
                  · by_cases ha2 : (toFinset nB a2).map (embFin (by omega)) ∈ F
                    · exfalso
                      have hse := (hL_valid i e hbd.1.1 h1).1
                      have hsa1 := (hM_valid j1 a1 hbd.1.2 h2).1
                      have hsa2 := (hM_valid j2 a2 hbd.2 h3).1
                      have hd1 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e a1 hse hsa1 hd_e1)
                      have hd2 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint e a2 hse hsa2 hd_e2)
                      have hd3 := map_embFin_disjoint (show nB ≤ 3 * r by omega) (sortedDisj_disjoint a1 a2 hsa1 hsa2 hd_12)
                      have hne1 : ((toFinset nB a1).map (embFin (show nB ≤ 3 * r by omega))).Nonempty := by
                        apply Finset.card_pos.mp
                        rw [Finset.card_map, card_toFinset_of_isSortedLt a1 hsa1, (hM_valid j1 a1 hbd.1.2 h2).2]; omega
                      have hne2 : ((toFinset nB a2).map (embFin (show nB ≤ 3 * r by omega))).Nonempty := by
                        apply Finset.card_pos.mp
                        rw [Finset.card_map, card_toFinset_of_isSortedLt a2 hsa2, (hM_valid j2 a2 hbd.2 h3).2]; omega
                      exact three_matching_contradiction hM hxe ha1 ha2
                        (Finset.insert_nonempty _ _) hne1 hne2
                        (Finset.disjoint_insert_left.mpr ⟨top_notMem_map_embFin hnB_lt _, hd1⟩)
                        (Finset.disjoint_insert_left.mpr ⟨top_notMem_map_embFin hnB_lt _, hd2⟩)
                        hd3
                    · simp [hxe, ha1, ha2]
                  · by_cases ha2 : (toFinset nB a2).map (embFin (by omega)) ∈ F <;> simp [hxe, ha1, ha2]
                · by_cases ha1 : (toFinset nB a1).map (embFin (by omega)) ∈ F <;>
                    by_cases ha2 : (toFinset nB a2).map (embFin (by omega)) ∈ F <;> simp [hxe, ha1, ha2]
              have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
              nlinarith
            · simp [hchk] at hok
    · simp [hbd] at hok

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

/-- **Master Pure-Kernel Dual Certificate Soundness Theorem (`ks_s2_of_dual_cert`):**
Any rank `r ≥ 2` whose dual certificate passes `checkDualCert r dL dM D num_c den_c entries = true`
and satisfies the exact ratio identity `C(3r-3, r) * den_c = num_c * starCard (3r-1) (r-1) 2`
immediately yields `LadderTheorem.KSHyp r 2`! -/
theorem ks_s2_of_dual_cert {r dL dM D num_c den_c : Nat} (hr : 2 ≤ r)
    (hnum : 0 < num_c) (hden : 0 < den_c)
    (hratio : (3 * (r - 1)).choose r * den_c = num_c * starCard (3 * r - 1) (r - 1) 2)
    (entries : List DualEntry)
    (hcert : checkDualCert r dL dM D num_c den_c entries = true) :
    KSHyp r 2 := by
  intro _ F hFr hFsh hFM
  set nB := 3 * r - 1
  have hnB_lt : nB < 3 * r := by omega
  set last : Fin (3 * r) := ⟨nB, hnB_lt⟩
  set F0 := F.filter (fun E => last ∉ E)
  set F1 := F.filter (fun E => last ∈ E)
  set M := nB.choose r - #F0
  unfold checkDualCert at hcert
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
  set L_tree := BinTree.ofListOpt dL L_list
  set M_tree := BinTree.ofListOpt dM M_list
  set res := entries.foldl (stepEntry nB r L_tree M_tree) (true, BinTree.replicate 0 dL, BinTree.replicate 0 dM)
  set reqL : Int := Int.ofNat D * Int.ofNat num_c
  set reqM : Int := Int.ofNat D * Int.ofNat den_c
  have hres_ok : res.1 = true := hcert.1.1
  have hchkL := hcert.1.2
  have hchkM := hcert.2
  have hL_props := (combosFrom_props nB (r - 1)).1
  have hM_props := (combosFrom_props nB r).1
  have hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e → isSortedLt nB e = true ∧ e.length = r - 1 := by
    intro i e hi hget
    rw [BinTree.get_ofListOpt dL L_list hfit.1 i hi] at hget
    by_cases hilt : i < L_list.length
    · rw [dif_pos hilt] at hget
      injection hget with heq; subst heq
      have hmem : L_list[i] ∈ L_list := List.getElem_mem hilt
      exact ⟨(hL_props _ hmem).2.2, (hL_props _ hmem).1⟩
    · rw [dif_neg hilt] at hget; cases hget
  have hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a → isSortedLt nB a = true ∧ a.length = r := by
    intro j a hj hget
    rw [BinTree.get_ofListOpt dM M_list hfit.2.1 j hj] at hget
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
  have hfold : ∀ (es : List DualEntry) (st : Bool × BinTree Int dL × BinTree Int dM),
      (st.1 = true → st.2.1.dot xV + st.2.2.dot yV ≤ 0) →
      ((es.foldl (stepEntry nB r L_tree M_tree) st).1 = true →
        (es.foldl (stepEntry nB r L_tree M_tree) st).2.1.dot xV +
        (es.foldl (stepEntry nB r L_tree M_tree) st).2.2.dot yV ≤ 0) := by
    intro es
    induction es with
    | nil => intro st h; exact h
    | cons e es ih =>
      intro st h
      exact ih (stepEntry nB r L_tree M_tree st e)
        (stepEntry_sound hr F hFsh hFM L_tree M_tree hL_valid hM_valid st e h)
  have hdot_le : res.2.1.dot xV + res.2.2.dot yV ≤ 0 := by
    apply hfold entries (true, BinTree.replicate 0 dL, BinTree.replicate 0 dM)
    · intro _; simp [BinTree.dot_replicate_zero]
    · exact hres_ok
  have hL_bound : reqL * (∑ i ∈ Finset.range (2 ^ dL), xV i) ≤ res.2.1.dot xV := by
    rw [BinTree.dot_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
    have hpi := BinTree.allPair_get _ L_tree res.2.1 hchkL i hilt
    cases hget : L_tree.get i with
    | none => simp [xV, hget]
    | some e =>
      simp only [hget, Bool.or_eq_true, decide_eq_true_eq] at hpi
      simp only [xV, hget]
      rcases hpi with hforb | hge
      · have hnot := forbidden_not_mem_link hr hFsh hFM (hL_valid i e hilt hget).1
          (hL_valid i e hilt hget).2 hforb
        have hx0 : xF (toFinset nB e) = 0 := if_neg hnot
        simp [hx0]
      · have hx01 : xF (toFinset nB e) = 0 ∨ xF (toFinset nB e) = 1 := by
          dsimp [xF]; split_ifs <;> simp
        rcases hx01 with hx0 | hx1
        · simp [hx0]
        · simp [hx1, hge]
  have hM_bound : -reqM * (∑ j ∈ Finset.range (2 ^ dM), yV j) ≤ res.2.2.dot yV := by
    rw [BinTree.dot_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < 2 ^ dM := Finset.mem_range.mp hj
    have hpj := BinTree.allPair_get _ M_tree res.2.2 hchkM j hjlt
    cases hget : M_tree.get j with
    | none => simp [yV, hget]
    | some a =>
      simp only [hget, decide_eq_true_eq] at hpj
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
      rw [BinTree.get_ofListOpt dL L_list hfit.1 i hilt, dif_neg hge]
    rw [h1]
    have h2 : ∑ i ∈ Finset.range L_list.length, xV i = (L_list.map (fun e => xF (toFinset nB e))).sum := by
      rw [list_map_sum_eq_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < L_list.length := Finset.mem_range.mp hi
      dsimp only [xV]
      rw [BinTree.get_ofListOpt dL L_list hfit.1 i (by omega), dif_pos hilt, dif_pos hilt]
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
      have h1 : (S1.map (embFin (show nB ≤ 3 * r by omega))) = (S2.map (embFin (show nB ≤ 3 * r by omega))) := by
        have h := congrArg (fun T => T.erase last) heq
        rw [Finset.erase_insert (top_notMem_map_embFin hnB_lt S1),
            Finset.erase_insert (top_notMem_map_embFin hnB_lt S2)] at h
        exact h
      exact Finset.map_injective (embFin (show nB ≤ 3 * r by omega)) h1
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
              have hlt3 : z.val < 3 * r := z.isLt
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
      rw [BinTree.get_ofListOpt dM M_list hfit.2.1 j hjlt, dif_neg hge]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range M_list.length, yV j = (M_list.map (fun a => yF (toFinset nB a))).sum := by
      rw [list_map_sum_eq_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < M_list.length := Finset.mem_range.mp hj
      dsimp only [yV]
      rw [BinTree.get_ofListOpt dM M_list hfit.2.1 j (by omega), dif_pos hjlt, dif_pos hjlt]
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
              have hlt3 : z.val < 3 * r := z.isLt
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
  have h1 : num_c * den_c * ((3 * (r - 1)).choose r * #F1) =
      den_c * ((3 * (r - 1)).choose r * (num_c * #F1)) := by ring
  have h2 : den_c * ((3 * (r - 1)).choose r * (num_c * #F1)) ≤
      den_c * ((3 * (r - 1)).choose r * (den_c * M)) :=
    Nat.mul_le_mul_left den_c (Nat.mul_le_mul_left _ hred_nat)
  have h3 : den_c * ((3 * (r - 1)).choose r * (den_c * M)) =
      num_c * den_c * (M * starCard nB (r - 1) 2) := by
    calc den_c * ((3 * (r - 1)).choose r * (den_c * M))
        = ((3 * (r - 1)).choose r * den_c) * (den_c * M) := by ring
      _ = (num_c * starCard nB (r - 1) 2) * (den_c * M) := by rw [hratio]
      _ = num_c * den_c * (M * starCard nB (r - 1) 2) := by ring
  have hfinal := Nat.le_of_mul_le_mul_left (by omega : num_c * den_c * ((3 * (r - 1)).choose r * #F1) ≤
      num_c * den_c * (M * starCard nB (r - 1) 2)) (Nat.mul_pos hnum hden)
  simpa [nB, last, F0, F1, M] using hfinal

end Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean


/-
# Auto-generated Pure-Kernel Dual Certificate Data for `(KS_{5, 2})`
- Rank `r = 5`, `nB = 14`, `num_c = 36`, `den_c = 23`, `D = 2233980052257204258408`
- Total entries: `2176` (zero branching!)
-/

namespace Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean

def certR5D : Nat := 2233980052257204258408
def certR5Num : Nat := 36
def certR5Den : Nat := 23

private def certR5Chunk0 : List DualEntry := [
  .shL 1 0 321693127525037413210752,
  .shL 3 2 321693127525037413210752,
  .shL 5 4 430696028892513614587628,
  .shL 7 6 534217337886146219391730,
  .shL 9 8 275056415195900916344866,
  .shL 11 1 241269845643778059908064,
  .shL 12 2 241269845643778059908064,
  .shL 13 3 241269845643778059908064,
  .shL 14 4 541118514999020650417528,
  .shL 15 5 350272747011254261284940,
  .shL 16 6 160846563762518706605376,
  .shL 17 7 453794056004886866089042,
  .shL 18 8 312480338547743803616438,
  .shL 19 9 194633133314641563042178,
  .shL 20 10 184310627274200846098953,
  .shL 22 21 798377862421784770507386,
  .shL 23 22 6701940156771612775224,
  .shL 24 23 80423281881259353302688,
  .shL 26 17 212524210361108806180978,
  .shL 27 18 86882891161552459941187,
  .shL 28 19 80423281881259353302688,
  .shL 30 22 469982794739975744521410,
  .shL 31 30 309136230977457037916034,
  .shL 32 31 80423281881259353302688,
  .shL 33 25 217735972887598580421911,
  .shL 34 26 132100928479849452878290,
  .shL 35 27 135775631275596442157621,
  .shL 35 34 25070932486922264447755,
  .shL 36 35 80423281881259353302688,
  .shL 37 29 174584268306433023517907,
  .shL 39 38 160846563762518706605376,
  .shL 41 40 80423281881259353302688,
  .shL 43 42 80423281881259353302688,
  .shL 45 39 80423281881259353302688,
  .shL 46 40 160846563762518706605376,
  .shL 47 46 80423281881259353302688,
  .shL 48 42 169668385007049754074750,
  .shL 49 48 89245103125790400772062,
  .shL 50 44 80423281881259353302688,
  .shL 52 51 250616349383462642401947,
  .shL 54 49 8821821244531047469374,
  .shL 54 53 71601460636728305833314,
  .shL 56 52 80423281881259353302688,
  .shL 57 53 160846563762518706605376,
  .shL 58 57 80423281881259353302688,
  .shL 59 55 80423281881259353302688,
  .shL 61 60 189888304441862361964680,
  .shL 63 61 80423281881259353302688,
  .shL 64 62 80423281881259353302688,
  .shL 66 11 160846563762518706605376,
  .shL 67 12 160846563762518706605376,
  .shL 68 13 160846563762518706605376,
  .shL 69 14 460695233117761297114840,
  .shL 70 15 269849465129994907982252,
  .shL 71 16 80423281881259353302688,
  .shL 72 17 160846563762518706605376,
  .shL 73 18 145174165504931990372563,
  .shL 74 19 33786569552122856436802,
  .shL 75 20 103887345392941492796265,
  .shL 76 21 160846563762518706605376,
  .shL 77 22 241269845643778059908064,
  .shL 78 77 80423281881259353302688,
  .shL 79 70 189426183248735554679564,
  .shL 80 25 232543033001209704784035,
  .shL 81 80 80423281881259353302688,
  .shL 82 73 64785421515458923493832,
  .shL 84 29 80423281881259353302688,
  .shL 85 30 80423281881259353302688,
  .shL 86 31 148289667214938331310658,
  .shL 87 79 109002901367476201376876,
  .shL 88 33 137312691006339227119223,
  .shL 89 34 26606714111667835127847,
  .shL 92 37 94160986425173670215219,
  .shL 93 38 144975911218267147094197,
  .shL 94 93 80423281881259353302688,
  .shL 95 40 160846563762518706605376,
  .shL 97 42 2602900052369485291208,
  .shL 99 44 138531801641781225068488,
  .shL 101 95 80423281881259353302688,
  .shL 105 99 58108519760521871765800,
  .shL 106 51 77604129783492944659096,
  .shL 107 52 89769785620943935796571,
  .shL 108 53 49208050700014163045651,
  .shL 110 55 120958935158152657028456,
  .shL 111 107 38897633510075309591032,
  .shL 114 110 40535653276893303725768,
  .shL 115 60 75153626234757069777319,
  .shL 116 61 29041740679343655359304,
  .shL 120 65 40148814208446381276281,
  .shL 122 121 400669027708205593424554,
  .shL 123 122 79138721360427606420122,
  .shL 124 123 160846563762518706605376,
  .shL 126 125 80423281881259353302688,
  .shL 128 127 56027212219491116723784,
  .shL 130 122 109465022560603008661992,
  .shL 131 86 67866385333678978007970,
  .shL 131 123 168497923450715776756442,
  .shL 132 131 124288270314986633135766,
  .shL 133 125 148507241405612065519059,
  .shL 134 133 68083959524352712216371,
  .shL 135 127 88649469165098464798857,
  .shL 137 92 13737704543914316912531,
  .shL 137 129 152878811147719630136109,
  .shL 138 131 21900909521268058055277,
  .shL 139 132 43864988433727279833078,
  .shL 146 140 78109940782637150059292,
  .shL 148 142 67681671578026229900568,
  .shL 150 105 29066779081178216406496,
  .shL 150 144 17793766766804029946611,
  .shL 154 149 17935383760720817467964,
  .shL 159 155 3529199462667153833016,
  .shL 161 160 125102882926403438470848,
  .shL 163 161 30419370501222000381487,
  .shL 164 162 80423281881259353302688,
  .shL 166 130 80423281881259353302688,
  .shL 167 131 61133388268796408214065,
  .shL 171 135 66275798071874058489648,
  .shL 172 171 2798258886945601208729,
  .shL 173 137 80423281881259353302688,
  .shL 174 138 69047282797120477184168,
  .shL 175 139 3284182294394034624331,
  .shL 176 140 98376943499763106459836,
  .shL 177 176 61921940043141976124681,
  .shL 178 142 37847412890191065518487,
  .shL 180 144 158330909636733991653100,
  .shL 186 180 80423281881259353302688,
  .shL 187 151 75502419985050489854897,
  .shL 189 153 77195349802934070700515,
  .shL 191 155 32714777656061071219407,
  .shL 191 190 11088589302660526105297,
  .shL 192 188 28220134211774451028730,
  .shL 197 161 36600031066494127370753,
  .shL 198 162 83407031205452722068528,
  .shL 200 198 35701003902255449208833,
  .shL 201 165 73721341724487740527464,
  .shL 203 202 80423281881259353302688,
  .shL 205 204 185741663837130599939399,
  .shL 207 206 65130523999218199304077,
  .shL 210 204 160846563762518706605376,
  .shL 211 205 105318381955871246636711,
  .shL 212 206 44170462528184545197952,
  .shL 213 207 12885554211993144360053,
  .shL 214 208 125102882926403438470848,
  .shL 216 215 59748381393649346989344,
  .shL 221 217 42411750422234517184623,
  .shL 225 224 34065974481598623188412,
  .shL 227 199 2278980387925388998277,
  .shL 228 226 99318217044199491625596,
  .shL 231 210 80423281881259353302688,
  .shL 232 211 79817157835901602466023,
  .shL 235 214 44679601045144085168160,
  .shL 236 215 73221045441874783609569,
  .shL 239 218 32834989353346275718699,
  .shL 240 219 73721341724487740527464,
  .shL 244 240 18183485877175480889191,
  .shL 247 244 869136815828186552366,
  .shL 249 228 80423281881259353302688,
  .shL 250 229 80423281881259353302688,
  .shL 252 251 113054673573958064408163,
  .shL 254 253 83402352076828610407513,
  .shL 256 252 32631391692698711105475,
  .shL 258 254 2979070195569257104825,
  .shL 259 255 80423281881259353302688,
  .shL 261 260 80423281881259353302688,
  .shL 264 262 80423281881259353302688,
  .shL 270 260 80423281881259353302688,
  .shL 272 269 87125222038030966077912,
  .shL 274 272 6701940156771612775224,
  .shL 280 274 29041740679343655359304,
  .shL 284 281 141764614330131174153453,
  .shL 286 66 80423281881259353302688,
  .shL 287 67 80423281881259353302688,
  .shL 288 68 80423281881259353302688,
  .shL 289 69 380271951236501943812152,
  .shL 290 289 147516114665179367308022,
  .shL 292 72 80423281881259353302688,
  .shL 294 74 4744828872779201077498,
  .shL 295 75 29041740679343655359304,
  .shL 296 76 80423281881259353302688,
  .shL 297 77 80423281881259353302688,
  .shL 298 289 152332554690063223201442,
  .shL 299 290 67092832783920014005334,
  .shL 300 80 71696469238690998178659,
  .shL 306 298 71909272808803869898754,
  .shL 307 87 28579619486216848074188,
  .shL 308 88 56889409125079873816535,
  .shL 322 321 22339800522572042584080,
  .shL 335 115 33832268230980285777064,
  .shL 341 121 80423281881259353302688,
  .shL 342 122 131642001905915625039752,
  .shL 343 123 80423281881259353302688,
  .shL 344 124 80423281881259353302688,
  .shL 345 125 53998344995627490826547,
  .shL 346 301 22339800522572042584080,
  .shL 348 347 434208631067285602684,
  .shL 349 129 29041740679343655359304,
  .shL 350 342 80423281881259353302688,
  .shL 357 137 21571848328115934412083,
  .shL 364 363 73721341724487740527464,
  .shL 365 359 18293768181289877536723,
  .shL 370 369 80423281881259353302688,
  .shL 371 151 49600462941352948615951,
  .shL 371 366 22339800522572042584080,
  .shL 375 374 80423281881259353302688,
  .shL 376 372 44475550994228087857655,
  .shL 379 378 80423281881259353302688,
  .shL 380 377 80423281881259353302688,
  .shL 382 381 160846563762518706605376,
  .shL 383 381 80423281881259353302688,
  .shL 384 382 80423281881259353302688,
  .shL 387 351 29041740679343655359304,
  .shL 389 353 66679200260099759576256,
  .shL 390 354 29792523545222452303293,
  .shL 391 355 22339800522572042584080,
  .shL 392 356 35830499029044940123611,
  .shL 396 395 22339800522572042584080,
  .shL 400 399 29041740679343655359304,
  .shL 405 404 6701940156771612775224,
  .shL 406 405 80423281881259353302688,
  .shL 407 402 80423281881259353302688,
  .shL 411 410 80423281881259353302688,
  .shL 412 408 160846563762518706605376,
  .shL 415 414 145993303102434656812181,
  .shL 416 413 80423281881259353302688,
  .shL 418 415 65570021221175303509493,
  .shL 418 417 95276542541343403095883,
  .shL 419 417 80423281881259353302688,
  .shL 420 418 80423281881259353302688,
  .shL 421 385 80423281881259353302688,
  .shL 422 202 80423281881259353302688,
  .shL 424 204 51060221702133051451849,
  .shL 425 397 66519105285103170834345,
  .shL 426 398 80423281881259353302688,
  .shL 427 399 80423281881259353302688,
  .shL 434 433 160846563762518706605376,
  .shL 439 438 80423281881259353302688,
  .shL 440 412 80423281881259353302688,
  .shL 443 442 80423281881259353302688,
  .shL 444 441 80423281881259353302688,
  .shL 445 442 56532037975908892644404,
  .shL 446 445 80423281881259353302688,
  .shL 447 445 241269845643778059908064,
  .shL 448 447 160846563762518706605376,
  .shL 449 448 80423281881259353302688,
  .shL 451 430 105832310154184202031994,
  .shL 452 431 80423281881259353302688,
  .shL 453 432 80423281881259353302688,
  .shL 454 433 80423281881259353302688,
  .shL 455 434 80423281881259353302688,
  .shL 456 451 25409028272924848729306
]

private def certR5Chunk1 : List DualEntry := [
  .shL 460 459 80423281881259353302688,
  .shL 461 457 241269845643778059908064,
  .shL 462 441 31941490439674754484765,
  .shL 464 463 225631985277977630099208,
  .shL 465 462 160846563762518706605376,
  .shL 467 464 145208703396718276796520,
  .shL 467 466 96061142247059783111544,
  .shL 468 466 80423281881259353302688,
  .shL 469 467 160846563762518706605376,
  .shL 470 469 80423281881259353302688,
  .shL 472 457 80423281881259353302688,
  .shL 473 458 80423281881259353302688,
  .shL 474 459 160846563762518706605376,
  .shL 475 474 80423281881259353302688,
  .shL 476 461 160846563762518706605376,
  .shL 479 478 80423281881259353302688,
  .shL 480 465 80423281881259353302688,
  .shL 482 481 562962973168815473118816,
  .shL 483 481 160846563762518706605376,
  .shL 484 482 482539691287556119816128,
  .shL 485 484 160846563762518706605376,
  .shL 486 476 80423281881259353302688,
  .shL 487 477 357334424996894555924731,
  .shL 488 478 219032428485464142744533,
  .shL 489 488 80423281881259353302688,
  .shL 490 487 276911143115635202622043,
  .shL 491 488 58185864722945436139157,
  .shL 492 491 160846563762518706605376,
  .shL 493 483 80423281881259353302688,
  .shL 494 484 241269845643778059908064,
  .shL 495 485 80423281881259353302688,
  .shL 496 490 196487861234375849319355,
  .shL 497 491 125205266290661563891397,
  .shL 497 496 116064579353116496016667,
  .shL 498 492 80423281881259353302688,
  .shL 499 497 160846563762518706605376,
  .shL 500 494 160846563762518706605376,
  .shL 501 281 80423281881259353302688,
  .shL 502 499 80423281881259353302688,
  .shL 503 500 80423281881259353302688,
  .shL 504 284 80423281881259353302688,
  .shL 505 285 80423281881259353302688,
  .shL 507 506 241269845643778059908064,
  .shL 509 508 80423281881259353302688,
  .shL 511 510 80423281881259353302688,
  .shL 513 512 139271045247447582669226,
  .shL 515 507 160846563762518706605376,
  .shL 516 508 167548503919290319380600,
  .shL 517 516 80423281881259353302688,
  .shL 518 510 109026696859010900531229,
  .shL 519 518 18790996874650944266329,
  .shL 521 513 58847763366188229366538,
  .shL 522 514 63559496403780496849236,
  .shL 524 523 133225813024643758724800,
  .shL 530 524 58888231500810112773333,
  .shL 531 525 22339800522572042584080,
  .shL 535 529 64160991895721019589269,
  .shL 537 536 80423281881259353302688,
  .shL 542 538 64298972037316830136905,
  .shL 551 515 80423281881259353302688,
  .shL 552 516 29041740679343655359304,
  .shL 554 518 9812418103100602962212,
  .shL 559 523 80423281881259353302688,
  .shL 565 529 30175559390128631001712,
  .shL 565 564 24754112338723608011833,
  .shL 566 560 63802757275582324145867,
  .shL 571 570 80423281881259353302688,
  .shL 572 536 32919438008189879645972,
  .shL 572 567 25164043350497431072636,
  .shL 576 575 80423281881259353302688,
  .shL 577 573 80423281881259353302688,
  .shL 580 579 274779546427636123784184,
  .shL 581 578 80423281881259353302688,
  .shL 583 582 80423281881259353302688,
  .shL 584 582 402116409406296766513440,
  .shL 585 584 241269845643778059908064,
  .shL 586 585 160846563762518706605376,
  .shL 588 587 80423281881259353302688,
  .shL 590 589 22339800522572042584080,
  .shL 599 598 80423281881259353302688,
  .shL 605 601 80423281881259353302688,
  .shL 616 595 211204425186700653256031,
  .shL 617 596 80423281881259353302688,
  .shL 618 597 80423281881259353302688,
  .shL 619 598 160846563762518706605376,
  .shL 620 619 80423281881259353302688,
  .shL 621 616 80423281881259353302688,
  .shL 622 601 68409420388172940058651,
  .shL 626 622 260868308404423720559323,
  .shL 637 622 80423281881259353302688,
  .shL 641 626 180445026523164367256635,
  .shL 651 641 100021744641905013953947,
  .shL 680 560 80423281881259353302688,
  .shL 681 561 41381063036250296445621,
  .shL 682 562 116166962717374621437216,
  .shL 683 563 125860863043108661069668,
  .shL 684 564 180906618703196486805418,
  .shL 685 684 67156313454702382719237,
  .shL 687 567 54400237163544271187043,
  .shL 687 686 10194466091334496777086,
  .shL 688 568 22339800522572042584080,
  .shL 688 682 52188584608207009582630,
  .shL 689 569 80423281881259353302688,
  .shL 690 570 160846563762518706605376,
  .shL 691 690 80423281881259353302688,
  .shL 693 573 160846563762518706605376,
  .shL 694 574 80423281881259353302688,
  .shL 695 575 207760144859919996031944,
  .shL 696 695 127336862978660642729256,
  .shL 697 693 80423281881259353302688,
  .shL 698 578 160846563762518706605376,
  .shL 699 579 80423281881259353302688,
  .shL 700 580 194356264546376770481496,
  .shL 700 696 46913581097401289426568,
  .shL 701 698 80423281881259353302688,
  .shL 702 582 80423281881259353302688,
  .shL 703 700 160846563762518706605376,
  .shL 704 584 80423281881259353302688,
  .shL 705 703 80423281881259353302688,
  .shL 706 586 80423281881259353302688,
  .shL 707 587 66976724633856308826545,
  .shL 711 683 45437581161849307766980,
  .shL 712 684 33327023367234750783493,
  .shL 713 593 29041740679343655359304,
  .shL 718 598 37977660888372472392936,
  .shL 718 717 135150879835147048171472,
  .shL 719 718 321693127525037413210752,
  .shL 720 715 80423281881259353302688,
  .shL 725 721 160846563762518706605376,
  .shL 736 616 50357861424181946650655,
  .shL 736 715 140740743292203868279704,
  .shL 737 716 250205765852806876941696,
  .shL 738 717 241269845643778059908064,
  .shL 739 718 241269845643778059908064,
  .shL 740 719 241269845643778059908064,
  .shL 741 736 113148316093860596375589,
  .shL 742 721 140740743292203868279704,
  .shL 742 737 8935920209028817033632,
  .shL 746 742 543364510408169812467557,
  .shL 756 636 22339800522572042584080,
  .shL 757 742 80423281881259353302688,
  .shL 761 746 462941228526910459164869,
  .shL 771 651 19598462760645660651259,
  .shL 771 761 382517946645651105862181,
  .shL 792 791 73721341724487740527464,
  .shL 794 793 22712673886602449728880,
  .shL 799 715 109465022560603008661992,
  .shL 800 716 80423281881259353302688,
  .shL 801 717 80423281881259353302688,
  .shL 802 718 160846563762518706605376,
  .shL 803 802 80423281881259353302688,
  .shL 805 721 80423281881259353302688,
  .shL 809 725 80423281881259353302688,
  .shL 820 799 29041740679343655359304,
  .shL 821 737 160846563762518706605376,
  .shL 822 738 160846563762518706605376,
  .shL 823 739 160846563762518706605376,
  .shL 824 740 160846563762518706605376,
  .shL 825 741 32725034212601243072901,
  .shL 826 742 239035865591520855649656,
  .shL 830 826 321693127525037413210752,
  .shL 841 826 241269845643778059908064,
  .shL 845 830 241269845643778059908064,
  .shL 855 771 321693127525037413210752,
  .shL 876 875 45870485493637245712570,
  .shL 877 821 80423281881259353302688,
  .shL 878 822 80423281881259353302688,
  .shL 879 823 80423281881259353302688,
  .shL 880 824 80423281881259353302688,
  .shL 882 826 160846563762518706605376,
  .shL 886 882 80423281881259353302688,
  .shL 897 841 160846563762518706605376,
  .shL 901 845 160846563762518706605376,
  .shL 911 855 241269845643778059908064,
  .shL 932 897 80423281881259353302688,
  .shL 936 901 80423281881259353302688,
  .shL 946 911 160846563762518706605376,
  .shL 966 946 80423281881259353302688,
  .shM 52 53 359670788413409885603688,
  .shM 53 54 205526164807662791773536,
  .shM 52 97 154144623605747093830152,
  .shM 53 98 102763082403831395886768,
  .shM 54 99 154144623605747093830152,
  .shM 133 134 485281029049482501748949,
  .shM 134 135 154144623605747093830152,
  .shM 133 161 154144623605747093830152,
  .shM 134 162 228373323039904012032029,
  .shM 135 163 51381541201915697943384,
  .shM 182 183 205526164807662791773536,
  .shM 183 184 102763082403831395886768,
  .shM 182 197 51381541201915697943384,
  .shM 183 198 51381541201915697943384,
  .shM 184 199 51381541201915697943384,
  .shM 200 201 256907706009578489716920,
  .shM 202 203 228978042029949627024608,
  .shM 201 204 102763082403831395886768,
  .shM 202 205 205526164807662791773536,
  .shM 203 206 126214959626118231137840,
  .shM 207 208 205526164807662791773536,
  .shM 208 209 102763082403831395886768,
  .shM 204 210 51381541201915697943384,
  .shM 205 211 102763082403831395886768,
  .shM 206 212 51381541201915697943384,
  .shM 207 213 51381541201915697943384,
  .shM 208 214 51381541201915697943384,
  .shM 209 215 51381541201915697943384,
  .shM 216 217 154144623605747093830152,
  .shM 217 218 102763082403831395886768,
  .shM 218 219 51381541201915697943384,
  .shM 97 262 102763082403831395886768,
  .shM 98 263 51381541201915697943384,
  .shM 99 264 102763082403831395886768,
  .shM 133 298 102763082403831395886768,
  .shM 134 299 51381541201915697943384,
  .shM 135 300 51381541201915697943384,
  .shM 161 326 102763082403831395886768,
  .shM 162 327 176991781837988314088645,
  .shM 327 328 67684622245317239980676,
  .shM 182 347 154144623605747093830152,
  .shM 347 348 51381541201915697943384,
  .shM 328 349 16303081043401542037292,
  .shM 346 361 51381541201915697943384,
  .shM 360 362 51381541201915697943384,
  .shM 349 364 51381541201915697943384,
  .shM 200 365 322815030877579824802168,
  .shM 201 366 102763082403831395886768,
  .shM 202 367 51381541201915697943384,
  .shM 203 368 51381541201915697943384,
  .shM 366 369 51381541201915697943384,
  .shM 205 370 51381541201915697943384,
  .shM 206 371 23451877222286835251072,
  .shM 207 372 102763082403831395886768,
  .shM 211 376 51381541201915697943384,
  .shM 372 378 51381541201915697943384,
  .shM 216 381 205526164807662791773536,
  .shM 381 382 102763082403831395886768,
  .shM 382 383 51381541201915697943384,
  .shM 392 399 102763082403831395886768,
  .shM 399 405 51381541201915697943384,
  .shM 418 419 73721341724487740527464,
  .shM 419 420 22339800522572042584080,
  .shM 427 433 51381541201915697943384,
  .shM 442 445 29041740679343655359304,
  .shM 418 446 176821027650450350691816,
  .shM 327 447 57925618390755376164585,
  .shM 467 468 40567769693458404856184,
  .shM 448 469 12832417189200300064526,
  .shM 465 480 33234541751232272092379,
  .shM 467 482 85925132053401845921075,
  .shM 485 486 256907706009578489716920
]

private def certR5Chunk2 : List DualEntry := [
  .shM 486 489 102763082403831395886768,
  .shM 487 490 51381541201915697943384,
  .shM 492 493 64884418172363121095073,
  .shM 489 495 51381541201915697943384,
  .shM 492 498 39282241657538197076979,
  .shM 493 499 47640123060179304671312,
  .shM 501 502 102763082403831395886768,
  .shM 446 530 51381541201915697943384,
  .shM 447 531 6544077188839678221201,
  .shM 547 550 8030632360304873411367,
  .shM 467 551 51381541201915697943384,
  .shM 542 557 37477364605759515475041,
  .shM 543 558 11107073529102725916977,
  .shM 482 566 34543590851486147977691,
  .shM 483 567 24653141621194245827476,
  .shM 485 569 51381541201915697943384,
  .shM 486 570 102763082403831395886768,
  .shM 487 571 58083481358687310718608,
  .shM 570 573 51381541201915697943384,
  .shM 501 585 51381541201915697943384,
  .shM 502 586 51381541201915697943384,
  .shM 504 588 4692734868383617105881,
  .shM 589 590 540623172646243430534736,
  .shM 591 592 154144623605747093830152,
  .shM 593 594 51381541201915697943384,
  .shM 590 595 437860090242412034647968,
  .shM 591 596 178718404180576340672640,
  .shM 592 597 51381541201915697943384,
  .shM 593 598 198565844543720929912212,
  .shM 600 601 166308475893101193465957,
  .shM 601 604 12163852287354099635805,
  .shM 602 605 102763082403831395886768,
  .shM 607 608 78052389942015894077283,
  .shM 608 609 26670848740100196133899,
  .shM 595 610 335097007838580638761200,
  .shM 596 611 75955321776744944785872,
  .shM 610 611 129570843030917846987664,
  .shM 611 612 51381541201915697943384,
  .shM 598 613 51381541201915697943384,
  .shM 599 614 33363487236761331683513,
  .shM 600 615 99535150325506113284595,
  .shM 601 616 102763082403831395886768,
  .shM 602 617 6701940156771612775224,
  .shM 605 620 51381541201915697943384,
  .shM 607 622 89496113977274425303317,
  .shM 622 623 38114572775358727359933,
  .shM 625 626 136209956455506164387825,
  .shM 572 628 51381541201915697943384,
  .shM 626 629 51381541201915697943384,
  .shM 627 630 60277370938880184920815,
  .shM 630 636 19598668385004320679723,
  .shM 632 638 51381541201915697943384,
  .shM 641 642 13473812573847019793227,
  .shM 610 645 102763082403831395886768,
  .shM 611 646 51381541201915697943384,
  .shM 616 651 51381541201915697943384,
  .shM 625 660 51381541201915697943384,
  .shM 626 661 33446874051674768501057,
  .shM 627 662 49187651621722823741177,
  .shM 674 675 34893760197151138464322,
  .shM 641 676 43750667417622639882372,
  .shM 680 681 154144623605747093830152,
  .shM 682 683 51381541201915697943384,
  .shM 681 684 102763082403831395886768,
  .shM 682 685 103521062520536618485588,
  .shM 684 690 51381541201915697943384,
  .shM 685 691 52139521318620920542204,
  .shM 672 692 51381541201915697943384,
  .shM 687 693 102763082403831395886768,
  .shM 696 697 35743680836115268134528,
  .shM 691 701 757980116705222598820,
  .shM 693 703 51381541201915697943384,
  .shM 696 706 34679122879478683670397,
  .shM 710 711 121886238634269634864475,
  .shM 711 712 70504697432353936921091,
  .shM 262 757 51381541201915697943384,
  .shM 264 759 51381541201915697943384,
  .shM 750 786 21009495177929311301995,
  .shM 751 787 25912836362260183363376,
  .shM 753 789 10274975996459753554520,
  .shM 754 790 29041740679343655359304,
  .shM 791 792 11539065459989589849443,
  .shM 298 793 51381541201915697943384,
  .shM 802 808 51381541201915697943384,
  .shM 326 821 51381541201915697943384,
  .shM 831 832 51381541201915697943384,
  .shM 814 835 14030384734736278642509,
  .shM 837 838 42676933859818925695,
  .shM 347 842 51381541201915697943384,
  .shM 847 851 6652932923973939250507,
  .shM 837 852 51381541201915697943384,
  .shM 838 853 42676933859818925695,
  .shM 840 855 10401665507491217800568,
  .shM 365 860 271433489675664126858784,
  .shM 860 861 117288866069917033028632,
  .shM 861 864 14525783666085637141864,
  .shM 381 876 51381541201915697943384,
  .shM 874 877 42676933859818925695,
  .shM 877 878 42676933859818925695,
  .shM 906 907 51381541201915697943384,
  .shM 904 908 29041740679343655359304,
  .shM 418 913 51381541201915697943384,
  .shM 914 915 21830411431524970846235,
  .shM 817 937 6389496905216506234798,
  .shM 446 941 74057945246618954805048,
  .shM 928 949 37077051391685826953628,
  .shM 953 957 14955323696321643624652,
  .shM 839 959 51381541201915697943384,
  .shM 841 961 38246447510636001788524,
  .shM 848 968 6711688180234331174545,
  .shM 474 969 28828597253267251486549,
  .shM 978 979 29041740679343655359304,
  .shM 860 980 102763082403831395886768,
  .shM 861 981 51381541201915697943384,
  .shM 492 987 5298362730701690489940,
  .shM 985 987 29041740679343655359304,
  .shM 988 989 51381541201915697943384,
  .shM 873 993 18879256479002803507757,
  .shM 994 995 51381541201915697943384,
  .shM 501 996 86101542260297214785183,
  .shM 994 997 51381541201915697943384,
  .shM 504 999 4904732463698556115602,
  .shM 1016 1020 19644617358809889938057,
  .shM 941 1025 22676404044703256861664,
  .shM 942 1026 29041740679343655359304,
  .shM 1009 1030 1648300657665209778312,
  .shM 1030 1031 1648300657665209778312,
  .shM 1014 1035 6701940156771612775224,
  .shM 1015 1036 5850368422922086316551,
  .shM 1021 1042 7779028749046235431551,
  .shM 1038 1042 14560771773525807152529,
  .shM 1047 1048 51381541201915697943384,
  .shM 563 1058 25756934314120218581669,
  .shM 1043 1058 629244617124416757429,
  .shM 980 1064 51381541201915697943384,
  .shM 571 1066 6701940156771612775224,
  .shM 1069 1071 50596941496199317927723,
  .shM 1072 1073 51381541201915697943384,
  .shM 1070 1076 22339800522572042584080,
  .shM 1078 1079 51381541201915697943384,
  .shM 996 1080 34720001058381516841799,
  .shM 1078 1081 125060205992543619545153,
  .shM 1081 1082 73678664790627921601769,
  .shM 1082 1083 22297123588712223658385,
  .shM 589 1084 51381541201915697943384,
  .shM 590 1085 51381541201915697943384,
  .shM 591 1086 51381541201915697943384,
  .shM 592 1087 51381541201915697943384,
  .shM 593 1088 20364200577485087411772,
  .shM 595 1090 51381541201915697943384,
  .shM 596 1091 51381541201915697943384,
  .shM 598 1093 95802762139889534025444,
  .shM 600 1095 51381541201915697943384,
  .shM 1097 1100 51381541201915697943384,
  .shM 607 1102 102763082403831395886768,
  .shM 1102 1103 51381541201915697943384,
  .shM 610 1105 51381541201915697943384,
  .shM 611 1106 51381541201915697943384,
  .shM 1093 1108 51381541201915697943384,
  .shM 615 1110 48153609123590415341211,
  .shM 1107 1111 40274467672812972026407,
  .shM 1118 1119 102763082403831395886768,
  .shM 625 1120 82720088665699852936159,
  .shM 1120 1121 33234541751232272092379,
  .shM 1113 1123 23528036079667320091622,
  .shM 1125 1127 51381541201915697943384,
  .shM 1128 1129 51381541201915697943384,
  .shM 1125 1131 71996750763277608006901,
  .shM 637 1132 51381541201915697943384,
  .shM 1134 1135 154144623605747093830152,
  .shM 641 1136 51381541201915697943384,
  .shM 1134 1137 51381541201915697943384,
  .shM 1135 1138 102763082403831395886768,
  .shM 1138 1139 51381541201915697943384,
  .shM 645 1140 51381541201915697943384,
  .shM 1141 1145 5676748547939466349621,
  .shM 1113 1148 5513704599676335267682,
  .shM 1115 1150 29041740679343655359304,
  .shM 1116 1151 47707893923985470967221,
  .shM 1118 1153 39621378164961492421196,
  .shM 1151 1153 11760163036954205522188,
  .shM 1119 1154 51381541201915697943384,
  .shM 1126 1161 18338902031303821657012,
  .shM 1160 1162 48051658926935905316194,
  .shM 1163 1164 64347095813866815363069,
  .shM 1131 1166 20615209561361910063517,
  .shM 1161 1167 135270146756179361742158,
  .shM 1134 1169 37164670777583975613256,
  .shM 1164 1170 12965554611951117419685,
  .shM 1169 1170 141179068993795976410467,
  .shM 1169 1172 51381541201915697943384,
  .shM 1170 1173 102763082403831395886768,
  .shM 1173 1174 51381541201915697943384,
  .shM 680 1175 80557848115516656346403,
  .shM 1175 1176 29176306913600958403019,
  .shM 1160 1180 51381541201915697943384,
  .shM 1161 1181 51381541201915697943384,
  .shM 687 1182 42445620992886880909752,
  .shM 1163 1183 154144623605747093830152,
  .shM 1183 1184 102763082403831395886768,
  .shM 1167 1187 83888605554263663798774,
  .shM 1169 1189 121617587061765629301997,
  .shM 1184 1190 51381541201915697943384,
  .shM 1189 1192 289166090981055948682597,
  .shM 1192 1193 135021467375308854852445,
  .shM 699 1194 102763082403831395886768,
  .shM 702 1197 18874476849567732087994,
  .shM 1187 1197 32507064352347965855390,
  .shM 1189 1199 102763082403831395886768,
  .shM 1199 1200 51381541201915697943384,
  .shM 1192 1202 102763082403831395886768,
  .shM 1193 1203 83639926173393156909061,
  .shM 1194 1204 51381541201915697943384,
  .shM 710 1205 51381541201915697943384,
  .shM 1202 1206 51381541201915697943384,
  .shM 712 1207 19123156230438238977707,
  .shM 1203 1207 32258384971477458965677,
  .shM 713 1208 51381541201915697943384,
  .shM 714 1209 51381541201915697943384,
  .shM 1210 1211 256907706009578489716920,
  .shM 1212 1213 51381541201915697943384,
  .shM 1214 1215 102763082403831395886768,
  .shM 1216 1217 51381541201915697943384,
  .shM 1211 1218 205526164807662791773536,
  .shM 1212 1219 701469736408762137140112,
  .shM 1219 1220 51381541201915697943384,
  .shM 1214 1221 225734368642235755519757,
  .shM 1215 1222 51381541201915697943384,
  .shM 1216 1223 334994624474322513340651,
  .shM 1223 1224 183749201598433735997343,
  .shM 1225 1226 102763082403831395886768,
  .shM 1227 1228 73611360385475017688891,
  .shM 1229 1230 48469005738109991459986,
  .shM 1226 1231 51381541201915697943384,
  .shM 1227 1232 51381541201915697943384,
  .shM 1228 1233 22229819183559319745507,
  .shM 1229 1234 109477808264077616019929,
  .shM 1236 1237 173699280292671082835636,
  .shM 1243 1244 198058890158437059841407,
  .shM 1244 1245 51381541201915697943384,
  .shM 1218 1246 154144623605747093830152,
  .shM 1219 1247 598706654004930741253344,
  .shM 1247 1248 444562030399183647423192,
  .shM 1221 1249 174352827440320057576373,
  .shM 1248 1249 99015074767386808773989,
  .shM 1223 1251 99863881673973079399924,
  .shM 1224 1252 153042560884128044367303,
  .shM 1225 1253 102763082403831395886768,
  .shM 1248 1254 191402332026049744819051,
  .shM 1227 1255 129680824369930569826237
]

private def certR5Chunk3 : List DualEntry := [
  .shM 1249 1255 119223278601959772520210,
  .shM 1255 1256 21038137641655507988831,
  .shM 1252 1258 59215398689325465514167,
  .shM 1254 1259 140020790824134046875667,
  .shM 1234 1262 58096267062161918076545,
  .shM 1262 1263 10870558038421672437525,
  .shM 1236 1264 96612306030450632431732,
  .shM 1237 1265 122317739090755384892252,
  .shM 1238 1266 109465022560603008661992,
  .shM 1265 1266 153396707642607476962,
  .shM 1243 1271 152675978045944008728649,
  .shM 1244 1272 97020398715815796475202,
  .shM 1272 1273 17418938626363179136289,
  .shM 1274 1275 191439747824640780038884,
  .shM 1256 1277 23704609129012414924201,
  .shM 1278 1279 51381541201915697943384,
  .shM 1259 1280 88639249622218348932283,
  .shM 1276 1281 114615519334596203363012,
  .shM 1278 1283 51381541201915697943384,
  .shM 1263 1284 5949696142212808989734,
  .shM 1265 1286 37036744111723437122632,
  .shM 1285 1286 14344797090192260820752,
  .shM 1287 1290 29041740679343655359304,
  .shM 1272 1293 33140780783745782843320,
  .shM 1280 1295 37863832465660401825564,
  .shM 1281 1296 63233978132680505419628,
  .shM 1282 1297 8801764634884539457128,
  .shM 1296 1297 11852436930764807476244,
  .shM 1298 1299 13370009742890861825319,
  .shM 1285 1300 43738684268495049897856,
  .shM 1305 1307 41707958838710669139339,
  .shM 1310 1311 133339040888107773005057,
  .shM 1312 1313 14993189820848354145942,
  .shM 1312 1315 25393197462058272168889,
  .shM 1317 1323 51381541201915697943384,
  .shM 1324 1325 13904176596156182468343,
  .shM 1326 1327 68576561879254574786960,
  .shM 1327 1328 17195020677338876843576,
  .shM 1246 1330 102763082403831395886768,
  .shM 1247 1331 102763082403831395886768,
  .shM 1248 1332 102763082403831395886768,
  .shM 1249 1333 102763082403831395886768,
  .shM 1251 1335 48482340472057381456540,
  .shM 1252 1336 42445620992886880909752,
  .shM 1253 1337 51381541201915697943384,
  .shM 1255 1339 205526164807662791773536,
  .shM 1339 1340 102763082403831395886768,
  .shM 1340 1341 51381541201915697943384,
  .shM 1258 1342 22209777633616204308266,
  .shM 1339 1344 51381541201915697943384,
  .shM 1264 1348 51381541201915697943384,
  .shM 1265 1349 43292811894484588487296,
  .shM 1266 1350 58236878066329918195570,
  .shM 1271 1355 101294436844028310785265,
  .shM 1274 1358 102763082403831395886768,
  .shM 1275 1359 140058206622725082095500,
  .shM 1276 1360 51381541201915697943384,
  .shM 1278 1362 90024971798362065203373,
  .shM 1359 1364 88676665420809384152116,
  .shM 1285 1369 51381541201915697943384,
  .shM 1372 1375 35743680836115268134528,
  .shM 1374 1375 5956850013459559928807,
  .shM 1292 1376 29041740679343655359304,
  .shM 1355 1376 22339800522572042584080,
  .shM 1377 1378 51381541201915697943384,
  .shM 1365 1380 10397304003423549318318,
  .shM 1366 1381 44679601045144085168160,
  .shM 1367 1382 29041740679343655359304,
  .shM 1389 1391 51381541201915697943384,
  .shM 1392 1393 102763082403831395886768,
  .shM 1310 1394 136972545435013942262311,
  .shM 1311 1395 81957499686192075061673,
  .shM 1312 1396 69078635277696382347161,
  .shM 1387 1397 33684447126135013539607,
  .shM 1396 1397 17697094075780684403777,
  .shM 1317 1401 58083481358687310718608,
  .shM 1402 1403 205526164807662791773536,
  .shM 1404 1405 51381541201915697943384,
  .shM 1400 1406 51381541201915697943384,
  .shM 1401 1407 6701940156771612775224,
  .shM 1403 1409 154144623605747093830152,
  .shM 1326 1410 51381541201915697943384,
  .shM 1408 1411 51381541201915697943384,
  .shM 1409 1412 102763082403831395886768,
  .shM 1412 1413 51381541201915697943384,
  .shM 1414 1415 102763082403831395886768,
  .shM 1416 1417 102763082403831395886768,
  .shM 1415 1420 51381541201915697943384,
  .shM 1416 1421 72271961377946916284717,
  .shM 1418 1423 58083481358687310718608,
  .shM 1371 1427 22339800522572042584080,
  .shM 1372 1428 51381541201915697943384,
  .shM 1374 1430 51381541201915697943384,
  .shM 1375 1431 51381541201915697943384,
  .shM 1377 1433 11047477821857271423225,
  .shM 1421 1436 20890420176031218341333,
  .shM 1383 1439 5088094756155335525326,
  .shM 1436 1440 20890420176031218341333,
  .shM 1432 1447 138506763239946664021296,
  .shM 1448 1449 51381541201915697943384,
  .shM 1441 1451 51381541201915697943384,
  .shM 1442 1452 15637860365800429808856,
  .shM 1443 1453 102763082403831395886768,
  .shM 1458 1459 205526164807662791773536,
  .shM 1455 1461 205166417082881676959015,
  .shM 1456 1462 134570825147560950778359,
  .shM 1461 1463 102763082403831395886768,
  .shM 1459 1465 154144623605747093830152,
  .shM 1464 1467 51381541201915697943384,
  .shM 1465 1468 102763082403831395886768,
  .shM 1468 1469 51381541201915697943384,
  .shM 1439 1474 51381541201915697943384,
  .shM 1441 1476 51381541201915697943384,
  .shM 1442 1477 102763082403831395886768,
  .shM 1443 1478 51381541201915697943384,
  .shM 1445 1480 51381541201915697943384,
  .shM 1446 1481 51381541201915697943384,
  .shM 1447 1482 87125222038030966077912,
  .shM 1448 1483 102763082403831395886768,
  .shM 1483 1484 51381541201915697943384,
  .shM 1450 1485 102763082403831395886768,
  .shM 1485 1486 51381541201915697943384,
  .shM 1452 1487 51381541201915697943384,
  .shM 1453 1488 51381541201915697943384,
  .shM 1457 1492 29041740679343655359304,
  .shM 1490 1492 22339800522572042584080,
  .shM 1493 1494 51381541201915697943384,
  .shM 1490 1496 183844300902120479010102,
  .shM 1462 1497 83189283945645252834975,
  .shM 1491 1497 70955339660101840995177,
  .shM 1463 1498 51381541201915697943384,
  .shM 1499 1500 308289247211494187660304,
  .shM 1466 1501 47496062110672450623662,
  .shM 1499 1502 51381541201915697943384,
  .shM 1500 1503 256907706009578489716920,
  .shM 1503 1504 51381541201915697943384,
  .shM 1505 1506 87125222038030966077912,
  .shM 1507 1508 11480131238486032035759,
  .shM 1506 1509 35743680836115268134528,
  .shM 1490 1510 4778191081714419260535,
  .shM 1507 1510 46603350120201278682849,
  .shM 1491 1511 102763082403831395886768,
  .shM 1493 1513 260589067759926867064214,
  .shM 1513 1514 51381541201915697943384,
  .shM 1496 1516 132462759700204781066718,
  .shM 1497 1517 102763082403831395886768,
  .shM 1512 1518 13325495167503602262251,
  .shM 1516 1518 29699677296373385179950,
  .shM 1513 1519 157825985356095471177446,
  .shM 1519 1520 308289247211494187660304,
  .shM 1519 1522 308289247211494187660304,
  .shM 1520 1523 102763082403831395886768,
  .shM 1523 1524 51381541201915697943384,
  .shM 1516 1526 51381541201915697943384,
  .shM 1517 1527 51381541201915697943384,
  .shM 1519 1529 51381541201915697943384,
  .shM 1520 1530 154144623605747093830152,
  .shM 1521 1531 6701940156771612775224,
  .shM 1522 1532 256907706009578489716920,
  .shM 1530 1533 102763082403831395886768,
  .shM 1533 1534 51381541201915697943384,
  .shM 1532 1536 205526164807662791773536,
  .shM 1536 1537 154144623605747093830152,
  .shM 1537 1538 102763082403831395886768,
  .shM 1538 1539 51381541201915697943384,
  .shM 1330 1540 51381541201915697943384,
  .shM 1331 1541 51381541201915697943384,
  .shM 1332 1542 51381541201915697943384,
  .shM 1333 1543 51381541201915697943384,
  .shM 1550 1551 16246444565239300750417,
  .shM 1555 1556 6050559501668337391112,
  .shM 1350 1560 6855336864414220252186,
  .shM 1556 1560 44526204337501477691198,
  .shM 1562 1563 51381541201915697943384,
  .shM 1355 1565 64886563238241759383418,
  .shM 1358 1568 51381541201915697943384,
  .shM 1362 1572 38643430596446367259989,
  .shM 1551 1572 6348613700252824448597,
  .shM 1571 1572 6389496905216506234798,
  .shM 1364 1574 51381541201915697943384,
  .shM 1365 1575 18644436675920106040986,
  .shM 1366 1576 51381541201915697943384,
  .shM 1572 1577 51381541201915697943384,
  .shM 1558 1579 11107073529102725916977,
  .shM 1370 1580 12424762158702316159509,
  .shM 1371 1581 51381541201915697943384,
  .shM 1372 1582 102763082403831395886768,
  .shM 1374 1584 51381541201915697943384,
  .shM 1375 1585 102763082403831395886768,
  .shM 1565 1586 33560006700766249119976,
  .shM 1377 1587 79667395229528750400858,
  .shM 1587 1588 28285854027613052457474,
  .shM 1383 1593 39074873473899446674889,
  .shM 1385 1595 51381541201915697943384,
  .shM 1386 1596 102763082403831395886768,
  .shM 1387 1597 29423268034807265008109,
  .shM 1593 1597 73339814369024130878659,
  .shM 1389 1599 51381541201915697943384,
  .shM 1390 1600 51381541201915697943384,
  .shM 1392 1602 51381541201915697943384,
  .shM 1393 1603 51381541201915697943384,
  .shM 1394 1604 85591004233098244318927,
  .shM 1395 1605 30575958484276377118289,
  .shM 1596 1606 51381541201915697943384,
  .shM 1597 1607 51381541201915697943384,
  .shM 1399 1609 154144623605747093830152,
  .shM 1400 1610 51381541201915697943384,
  .shM 1402 1612 221164025173463221582392,
  .shM 1612 1613 102763082403831395886768,
  .shM 1609 1615 102763082403831395886768,
  .shM 1615 1616 51381541201915697943384,
  .shM 1408 1618 138506763239946664021296,
  .shM 1612 1618 67019401567716127752240,
  .shM 1613 1619 51381541201915697943384,
  .shM 1618 1621 154144623605747093830152,
  .shM 1621 1622 102763082403831395886768,
  .shM 1622 1623 51381541201915697943384,
  .shM 1414 1624 101978482698115015871107,
  .shM 1624 1625 50596941496199317927723,
  .shM 1417 1627 51381541201915697943384,
  .shM 1418 1628 51381541201915697943384,
  .shM 1423 1633 22339800522572042584080,
  .shM 1425 1635 109465022560603008661992,
  .shM 1426 1636 15171148208613176996706,
  .shM 1632 1636 6659263222911793849529,
  .shM 1427 1637 51381541201915697943384,
  .shM 1582 1638 51381541201915697943384,
  .shM 1429 1639 38051092104576358646030,
  .shM 1585 1641 51381541201915697943384,
  .shM 1432 1642 51381541201915697943384,
  .shM 1635 1650 58083481358687310718608,
  .shM 1442 1652 74471110996423905034896,
  .shM 1651 1652 21590031250635878076648,
  .shM 1655 1657 51381541201915697943384,
  .shM 1658 1659 102763082403831395886768,
  .shM 1604 1660 34209463031182546375543,
  .shM 1652 1662 102763082403831395886768,
  .shM 1653 1663 102763082403831395886768,
  .shM 1665 1667 145233741798552837843712,
  .shM 1668 1669 328395067681809025985976,
  .shM 1461 1671 51381541201915697943384,
  .shM 1666 1672 51381541201915697943384,
  .shM 1667 1673 93852200596637139900328,
  .shM 1464 1674 24806572753280376544811,
  .shM 1674 1675 51381541201915697943384,
  .shM 1466 1676 61968960449930558038330,
  .shM 1674 1677 308289247211494187660304,
  .shM 1677 1678 102763082403831395886768,
  .shM 1678 1679 51381541201915697943384,
  .shM 1471 1681 3573035839688140779296
]

private def certR5Chunk4 : List DualEntry := [
  .shM 1650 1685 14156760110731221797127,
  .shM 1651 1686 51381541201915697943384,
  .shM 1477 1687 51381541201915697943384,
  .shM 1653 1688 139939047750215993271151,
  .shM 1655 1690 51381541201915697943384,
  .shM 1656 1691 259316274576689132900261,
  .shM 1482 1692 35743680836115268134528,
  .shM 1658 1693 203117596240552148590195,
  .shM 1691 1693 105171650970942039070109,
  .shM 1693 1694 51381541201915697943384,
  .shM 1685 1695 5946053505041009873394,
  .shM 1662 1697 51381541201915697943384,
  .shM 1688 1698 37175965346384597384383,
  .shM 1666 1701 127591684014275154197798,
  .shM 1700 1702 51381541201915697943384,
  .shM 1669 1704 71487361672230536269056,
  .shM 1700 1706 51381541201915697943384,
  .shM 1701 1707 205526164807662791773536,
  .shM 1673 1708 47424371155983377899072,
  .shM 1709 1710 51381541201915697943384,
  .shM 1676 1711 48562389104149289299792,
  .shM 1709 1712 51381541201915697943384,
  .shM 1503 1713 154144623605747093830152,
  .shM 1713 1714 102763082403831395886768,
  .shM 1505 1715 51381541201915697943384,
  .shM 1696 1716 45737922457474327017621,
  .shM 1507 1717 51381541201915697943384,
  .shM 1700 1720 181286208463204636293131,
  .shM 1511 1721 51381541201915697943384,
  .shM 1512 1722 82235350796943223931398,
  .shM 1703 1723 479320746568151940565250,
  .shM 1704 1724 20105820470314838325672,
  .shM 1723 1724 427939205366236242621866,
  .shM 1720 1726 102763082403831395886768,
  .shM 1707 1727 154144623605747093830152,
  .shM 1722 1728 30853809595027525988014,
  .shM 1729 1730 359670788413409885603688,
  .shM 1729 1732 525832296046405850981610,
  .shM 1730 1733 308289247211494187660304,
  .shM 1714 1734 51381541201915697943384,
  .shM 1726 1736 51381541201915697943384,
  .shM 1727 1737 102763082403831395886768,
  .shM 1729 1739 102763082403831395886768,
  .shM 1739 1740 51381541201915697943384,
  .shM 1732 1742 474450754844490153038226,
  .shM 1733 1743 256907706009578489716920,
  .shM 1743 1744 205526164807662791773536,
  .shM 1535 1745 51381541201915697943384,
  .shM 1742 1746 320306131238743059208074,
  .shM 1746 1747 51381541201915697943384,
  .shM 1744 1748 154144623605747093830152,
  .shM 1748 1749 102763082403831395886768,
  .shM 1750 1751 270311586323121715267368,
  .shM 1752 1753 58083481358687310718608,
  .shM 1754 1755 32197900322871102672316,
  .shM 1751 1756 218930045121206017323984,
  .shM 1752 1757 51381541201915697943384,
  .shM 1632 1758 44679601045144085168160,
  .shM 1753 1758 6701940156771612775224,
  .shM 1754 1759 77267122237731905989676,
  .shM 1761 1762 22339800522572042584080,
  .shM 1760 1764 22339800522572042584080,
  .shM 1763 1764 29041740679343655359304,
  .shM 1768 1769 40334063380058426520159,
  .shM 1756 1771 167548503919290319380600,
  .shM 1771 1772 21436125814957569607757,
  .shM 1648 1774 30286487717736120314852,
  .shM 1759 1774 25885581035816208046292,
  .shM 1761 1776 87125222038030966077912,
  .shM 1651 1777 498146527605651833055,
  .shM 1652 1778 102763082403831395886768,
  .shM 1653 1779 51381541201915697943384,
  .shM 1655 1781 127660875314924269803680,
  .shM 1656 1782 51381541201915697943384,
  .shM 1768 1783 33183228293513316696800,
  .shM 1781 1783 18195852754321261141688,
  .shM 1658 1784 51381541201915697943384,
  .shM 1659 1785 51381541201915697943384,
  .shM 1786 1787 109465022560603008661992,
  .shM 1663 1789 51381541201915697943384,
  .shM 1787 1790 51381541201915697943384,
  .shM 1665 1791 102763082403831395886768,
  .shM 1666 1792 102763082403831395886768,
  .shM 1668 1794 102763082403831395886768,
  .shM 1669 1795 205526164807662791773536,
  .shM 1791 1797 51381541201915697943384,
  .shM 1792 1798 51381541201915697943384,
  .shM 1673 1799 12595561209673476224192,
  .shM 1793 1799 29041740679343655359304,
  .shM 1794 1800 51381541201915697943384,
  .shM 1795 1801 154144623605747093830152,
  .shM 1677 1803 154144623605747093830152,
  .shM 1801 1804 102763082403831395886768,
  .shM 1804 1805 51381541201915697943384,
  .shM 1771 1806 94730836902417051829459,
  .shM 1681 1807 3573035839688140779296,
  .shM 1774 1809 4790527551636630417760,
  .shM 1684 1810 311463556123348321283,
  .shM 1776 1811 35743680836115268134528,
  .shM 1778 1813 51381541201915697943384,
  .shM 1688 1814 51381541201915697943384,
  .shM 1781 1816 58083481358687310718608,
  .shM 1691 1817 102763082403831395886768,
  .shM 1693 1819 205526164807662791773536,
  .shM 1819 1820 51381541201915697943384,
  .shM 1787 1822 6701940156771612775224,
  .shM 1788 1823 29041740679343655359304,
  .shM 1826 1828 51381541201915697943384,
  .shM 1829 1830 518579477520345789582874,
  .shM 1796 1831 32617871551822701279459,
  .shM 1826 1832 51381541201915697943384,
  .shM 1827 1833 359670788413409885603688,
  .shM 1835 1836 256907706009578489716920,
  .shM 1802 1837 51381541201915697943384,
  .shM 1803 1838 102763082403831395886768,
  .shM 1836 1839 205526164807662791773536,
  .shM 1839 1840 154144623605747093830152,
  .shM 1841 1842 51381541201915697943384,
  .shM 1720 1846 27141584857457542462979,
  .shM 1827 1847 205526164807662791773536,
  .shM 1829 1849 154144623605747093830152,
  .shM 1724 1850 396663484634635383004154,
  .shM 1830 1850 313053312712682997809338,
  .shM 1847 1853 51381541201915697943384,
  .shM 1835 1855 692567037359383732704156,
  .shM 1850 1856 555572173741571286983340,
  .shM 1855 1856 780347897508236859544644,
  .shM 1855 1858 51381541201915697943384,
  .shM 1856 1859 51381541201915697943384,
  .shM 1840 1860 51381541201915697943384,
  .shM 1737 1863 51381541201915697943384,
  .shM 1738 1864 26246986329378364255518,
  .shM 1855 1865 51381541201915697943384,
  .shM 1856 1866 1233156988845976750641216,
  .shM 1742 1868 102763082403831395886768,
  .shM 1866 1869 1181775447644061052697832,
  .shM 1869 1870 256907706009578489716920,
  .shM 1746 1872 217543048834911663321306,
  .shM 1869 1873 102763082403831395886768,
  .shM 1870 1874 51381541201915697943384,
  .shM 1749 1875 51381541201915697943384,
  .shM 1806 1876 43349295700501353886075,
  .shM 1816 1886 6701940156771612775224,
  .shM 1817 1887 51381541201915697943384,
  .shM 1819 1889 102763082403831395886768,
  .shM 1889 1890 51381541201915697943384,
  .shM 1826 1896 110589285549713105571489,
  .shM 1827 1897 51381541201915697943384,
  .shM 1888 1898 29753063299849517559931,
  .shM 1829 1899 51381541201915697943384,
  .shM 1830 1900 154144623605747093830152,
  .shM 1832 1902 51381541201915697943384,
  .shM 1833 1903 308289247211494187660304,
  .shM 1835 1905 51381541201915697943384,
  .shM 1900 1906 102763082403831395886768,
  .shM 1838 1908 51381541201915697943384,
  .shM 1906 1909 51381541201915697943384,
  .shM 1840 1910 51381541201915697943384,
  .shM 1841 1911 51381541201915697943384,
  .shM 1843 1913 51381541201915697943384,
  .shM 1896 1916 59207744347797407628105,
  .shM 1847 1917 102763082403831395886768,
  .shM 1848 1918 29041740679343655359304,
  .shM 1849 1919 102763082403831395886768,
  .shM 1850 1920 102763082403831395886768,
  .shM 1901 1921 2069583278074492663863,
  .shM 1903 1923 256907706009578489716920,
  .shM 1855 1925 401460771295474605750864,
  .shM 1925 1926 256907706009578489716920,
  .shM 1857 1927 29041740679343655359304,
  .shM 1924 1927 22339800522572042584080,
  .shM 1925 1928 205526164807662791773536,
  .shM 1926 1929 102763082403831395886768,
  .shM 1929 1930 51381541201915697943384,
  .shM 1923 1933 51381541201915697943384,
  .shM 1864 1934 51381541201915697943384,
  .shM 1925 1935 238380227480698694887080,
  .shM 1926 1936 51381541201915697943384,
  .shM 1868 1938 51381541201915697943384,
  .shM 1869 1939 770723118028735469150760,
  .shM 1870 1940 154144623605747093830152,
  .shM 1872 1942 166161507632995965377922,
  .shM 1873 1943 51381541201915697943384,
  .shM 1940 1944 102763082403831395886768,
  .shM 1944 1945 51381541201915697943384,
  .shM 1946 1947 64872239708388595482915,
  .shM 1948 1949 51381541201915697943384,
  .shM 1915 1950 37890842695442800403853,
  .shM 1947 1950 13490698506472897539531,
  .shM 1916 1951 21905591891504756981396,
  .shM 1917 1952 51381541201915697943384,
  .shM 1919 1954 51381541201915697943384,
  .shM 1920 1955 51381541201915697943384,
  .shM 1923 1958 154144623605747093830152,
  .shM 1953 1959 47931484426670732935580,
  .shM 1925 1960 51381541201915697943384,
  .shM 1926 1961 51381541201915697943384,
  .shM 1928 1963 154144623605747093830152,
  .shM 1963 1964 102763082403831395886768,
  .shM 1964 1965 51381541201915697943384,
  .shM 1957 1967 51347003310129411519427,
  .shM 1958 1968 102763082403831395886768,
  .shM 1935 1970 186998686278782996943696,
  .shM 1970 1971 51381541201915697943384,
  .shM 1962 1972 95720940939443414935560,
  .shM 1970 1973 7042141464387980951208,
  .shM 1972 1973 44339399737527716992176,
  .shM 1939 1974 719341576826819771207376,
  .shM 1974 1975 411052329615325583547072,
  .shM 1942 1977 114779966431080267434538,
  .shM 1974 1978 205526164807662791773536,
  .shM 1975 1979 308289247211494187660304,
  .shM 1979 1980 205526164807662791773536,
  .shM 1968 1983 51381541201915697943384,
  .shM 1970 1985 77193462410563620105720,
  .shM 1984 1985 25569619993267775781048,
  .shM 1985 1986 51381541201915697943384,
  .shM 1984 1987 102763082403831395886768,
  .shM 1987 1988 51381541201915697943384,
  .shM 1974 1989 51381541201915697943384,
  .shM 1975 1990 51381541201915697943384,
  .shM 1976 1991 51381541201915697943384,
  .shM 1977 1992 63398425229164569491154,
  .shM 1978 1993 154144623605747093830152,
  .shM 1979 1994 51381541201915697943384,
  .shM 1980 1995 154144623605747093830152,
  .shM 1992 1997 12016884027248871547770,
  .shM 1996 1997 39364657174666826395614,
  .shM 1993 1998 102763082403831395886768,
  .shM 1998 1999 51381541201915697943384,
  .shM 1995 2000 102763082403831395886768,
  .shM 2000 2001 51381541201915697943384,
  .xy12 0 1925 [0, 1, 2, 3] [4, 6, 8, 10, 12] [5, 7, 9, 11, 13] 402116409406296766513440,
  .xy12 2 1855 [0, 1, 2, 5] [3, 6, 8, 10, 12] [4, 7, 9, 11, 13] 643386255050074826421504,
  .xy12 4 1835 [0, 1, 2, 7] [3, 5, 8, 10, 12] [4, 6, 9, 11, 13] 1052237825772793618307844,
  .xy12 6 1829 [0, 1, 2, 9] [3, 5, 7, 10, 12] [4, 6, 8, 11, 13] 775487183529924279299794,
  .xy12 8 1827 [0, 1, 2, 11] [3, 5, 7, 9, 12] [4, 6, 8, 10, 13] 667960035624904073263992,
  .xy12 10 1826 [0, 1, 2, 13] [3, 5, 7, 9, 11] [4, 6, 8, 10, 12] 264733909155460199401641,
  .xy12 21 1729 [0, 1, 4, 5] [2, 6, 8, 10, 12] [3, 7, 9, 11, 13] 1039647708065562830415450,
  .xy12 23 1709 [0, 1, 4, 7] [2, 5, 8, 10, 12] [3, 6, 9, 11, 13] 154144623605747093830152,
  .xy12 25 1703 [0, 1, 4, 9] [2, 5, 7, 10, 12] [3, 6, 8, 11, 13] 530702287770067638508634,
  .xy12 27 1701 [0, 1, 4, 11] [2, 5, 7, 9, 12] [3, 6, 8, 10, 13] 129316021995303335519122,
  .xy12 29 1700 [0, 1, 4, 13] [2, 5, 7, 9, 11] [3, 6, 8, 10, 12] 335430832068951730123283,
  .xy12 38 1674 [0, 1, 6, 7] [2, 4, 8, 10, 12] [3, 5, 9, 11, 13] 386245756862045207002261,
  .xy12 40 1668 [0, 1, 6, 9] [2, 4, 7, 10, 12] [3, 5, 8, 11, 13] 482539691287556119816128,
  .xy12 42 1666 [0, 1, 6, 11] [2, 4, 7, 9, 12] [3, 5, 8, 10, 13] 333117848821937945971334,
  .xy12 44 1665 [0, 1, 6, 13] [2, 4, 7, 9, 11] [3, 5, 8, 10, 12] 299378365404299931673864,
  .xy12 51 1658 [0, 1, 8, 9] [2, 4, 6, 10, 12] [3, 5, 7, 11, 13] 408643761048214940363731,
  .xy12 53 1656 [0, 1, 8, 11] [2, 4, 6, 9, 12] [3, 5, 7, 10, 13] 362079356980520528787029,
  .xy12 55 1655 [0, 1, 8, 13] [2, 4, 6, 9, 11] [3, 5, 7, 10, 12] 281805498920671363633832
]

private def certR5Chunk5 : List DualEntry := [
  .xy12 60 1653 [0, 1, 10, 11] [2, 4, 6, 8, 12] [3, 5, 7, 9, 13] 345465212557878785044687,
  .xy12 62 1652 [0, 1, 10, 13] [2, 4, 6, 8, 11] [3, 5, 7, 9, 12] 160846563762518706605376,
  .xy12 65 1651 [0, 1, 12, 13] [2, 4, 6, 8, 10] [3, 5, 7, 9, 11] 120572096089705734578969,
  .xy12 121 1519 [0, 3, 4, 5] [1, 6, 8, 10, 12] [2, 7, 9, 11, 13] 561515591470724300029930,
  .xy12 123 1499 [0, 3, 4, 7] [1, 5, 8, 10, 12] [2, 6, 9, 11, 13] 411052329615325583547072,
  .xy12 125 1493 [0, 3, 4, 9] [1, 5, 7, 10, 12] [2, 6, 8, 11, 13] 363352150163758262950982,
  .xy12 127 1491 [0, 3, 4, 11] [1, 5, 7, 9, 12] [2, 6, 8, 10, 13] 225099963265848934825329,
  .xy12 129 1490 [0, 3, 4, 13] [1, 5, 7, 9, 11] [2, 6, 8, 10, 12] 262343833708322638798101,
  .xy12 138 1464 [0, 3, 6, 7] [1, 4, 8, 10, 12] [2, 5, 9, 11, 13] 127569655157111772431579,
  .xy12 140 1458 [0, 3, 6, 9] [1, 4, 7, 10, 12] [2, 5, 8, 11, 13] 256907706009578489716920,
  .xy12 142 1456 [0, 3, 6, 11] [1, 4, 7, 9, 12] [2, 5, 8, 10, 13] 185952366349476648721743,
  .xy12 144 1455 [0, 3, 6, 13] [1, 4, 7, 9, 11] [2, 5, 8, 10, 12] 256547958284797374902399,
  .xy12 151 1448 [0, 3, 8, 9] [1, 4, 6, 10, 12] [2, 5, 7, 11, 13] 205526164807662791773536,
  .xy12 153 1446 [0, 3, 8, 11] [1, 4, 6, 9, 12] [2, 5, 7, 10, 13] 102763082403831395886768,
  .xy12 155 1445 [0, 3, 8, 13] [1, 4, 6, 9, 11] [2, 5, 7, 10, 12] 102763082403831395886768,
  .xy12 160 1443 [0, 3, 10, 11] [1, 4, 6, 8, 12] [2, 5, 7, 9, 13] 205526164807662791773536,
  .xy12 162 1442 [0, 3, 10, 13] [1, 4, 6, 8, 11] [2, 5, 7, 9, 12] 244253594967971428673904,
  .xy12 165 1441 [0, 3, 12, 13] [1, 4, 6, 8, 10] [2, 5, 7, 9, 11] 154144623605747093830152,
  .xy12 202 1408 [0, 5, 6, 7] [1, 3, 8, 10, 12] [2, 4, 9, 11, 13] 241269845643778059908064,
  .xy12 204 1402 [0, 5, 6, 9] [1, 3, 7, 10, 12] [2, 4, 8, 11, 13] 478071731183041711299312,
  .xy12 206 1400 [0, 5, 6, 11] [1, 3, 7, 9, 12] [2, 4, 8, 10, 13] 154144623605747093830152,
  .xy12 208 1399 [0, 5, 6, 13] [1, 3, 7, 9, 11] [2, 4, 8, 10, 12] 205526164807662791773536,
  .xy12 215 1392 [0, 5, 8, 9] [1, 3, 6, 10, 12] [2, 4, 7, 11, 13] 205526164807662791773536,
  .xy12 217 1390 [0, 5, 8, 11] [1, 3, 6, 9, 12] [2, 4, 7, 10, 13] 102763082403831395886768,
  .xy12 219 1389 [0, 5, 8, 13] [1, 3, 6, 9, 11] [2, 4, 7, 10, 12] 154144623605747093830152,
  .xy12 224 1387 [0, 5, 10, 11] [1, 3, 6, 8, 12] [2, 4, 7, 9, 13] 114489256362857976491100,
  .xy12 226 1386 [0, 5, 10, 13] [1, 3, 6, 8, 11] [2, 4, 7, 9, 12] 154144623605747093830152,
  .xy12 229 1385 [0, 5, 12, 13] [1, 3, 6, 8, 10] [2, 4, 7, 9, 11] 102763082403831395886768,
  .xy12 251 1377 [0, 7, 8, 9] [1, 3, 5, 10, 12] [2, 4, 6, 11, 13] 193477955455217417710851,
  .xy12 253 1375 [0, 7, 8, 11] [1, 3, 5, 9, 12] [2, 4, 6, 10, 13] 163825633958087963710201,
  .xy12 255 1374 [0, 7, 8, 13] [1, 3, 5, 9, 11] [2, 4, 6, 10, 12] 160101473619206653758959,
  .xy12 260 1372 [0, 7, 10, 11] [1, 3, 5, 8, 12] [2, 4, 6, 9, 13] 241269845643778059908064,
  .xy12 262 1371 [0, 7, 10, 13] [1, 3, 5, 8, 11] [2, 4, 6, 9, 12] 125102882926403438470848,
  .xy12 265 1370 [0, 7, 12, 13] [1, 3, 5, 8, 10] [2, 4, 6, 9, 11] 63806303360618014102893,
  .xy12 276 1368 [0, 9, 10, 11] [1, 3, 5, 7, 12] [2, 4, 6, 8, 13] 51381541201915697943384,
  .xy12 278 1367 [0, 9, 10, 13] [1, 3, 5, 7, 11] [2, 4, 6, 8, 12] 80423281881259353302688,
  .xy12 281 1366 [0, 9, 12, 13] [1, 3, 5, 7, 10] [2, 4, 6, 8, 11] 147442683448975481054928,
  .xy12 285 1365 [0, 11, 12, 13] [1, 3, 5, 7, 9] [2, 4, 6, 8, 10] 80423281881259353302688,
  .xy21 351 1996 [0, 2, 4, 6] [1, 3, 5, 7] [8, 9, 10, 11, 12] 13 90746198376582524338998,
  .xy21 352 1976 [0, 2, 4, 7] [1, 3, 5, 8] [6, 9, 10, 11, 12] 13 80423281881259353302688,
  .xy21 353 1962 [0, 2, 4, 8] [1, 3, 5, 9] [6, 7, 10, 11, 12] 13 147102482141359112878944,
  .xy21 354 1953 [0, 2, 4, 9] [1, 3, 5, 10] [6, 7, 8, 11, 12] 13 87876004903909763021901,
  .xy21 355 1948 [0, 2, 4, 10] [1, 3, 5, 11] [6, 7, 8, 9, 12] 13 102763082403831395886768,
  .xy21 356 1946 [0, 2, 4, 11] [1, 3, 5, 12] [6, 7, 8, 9, 10] 13 116253780910304293426299,
  .xy21 359 1871 [0, 2, 5, 7] [1, 3, 6, 8] [4, 9, 10, 11, 12] 13 51381541201915697943384,
  .xy21 360 1857 [0, 2, 5, 8] [1, 3, 6, 9] [4, 7, 10, 11, 12] 13 80423281881259353302688,
  .xy21 361 1848 [0, 2, 5, 9] [1, 3, 6, 10] [4, 7, 8, 11, 12] 13 80423281881259353302688,
  .xy21 362 1843 [0, 2, 5, 10] [1, 3, 6, 11] [4, 7, 8, 9, 12] 13 80423281881259353302688,
  .xy21 363 1841 [0, 2, 5, 11] [1, 3, 6, 12] [4, 7, 8, 9, 10] 13 154144623605747093830152,
  .xy21 366 1802 [0, 2, 6, 8] [1, 3, 7, 9] [4, 5, 10, 11, 12] 13 102763082403831395886768,
  .xy21 367 1793 [0, 2, 6, 9] [1, 3, 7, 10] [4, 5, 8, 11, 12] 13 80423281881259353302688,
  .xy21 368 1788 [0, 2, 6, 10] [1, 3, 7, 11] [4, 5, 8, 9, 12] 13 80423281881259353302688,
  .xy21 369 1786 [0, 2, 6, 11] [1, 3, 7, 12] [4, 5, 8, 9, 10] 13 160846563762518706605376,
  .xy21 372 1768 [0, 2, 7, 9] [1, 3, 8, 10] [4, 5, 6, 11, 12] 13 124898832875487441160343,
  .xy21 373 1763 [0, 2, 7, 10] [1, 3, 8, 11] [4, 5, 6, 9, 12] 13 80423281881259353302688,
  .xy21 374 1761 [0, 2, 7, 11] [1, 3, 8, 12] [4, 5, 6, 9, 10] 13 160846563762518706605376,
  .xy21 377 1754 [0, 2, 8, 10] [1, 3, 9, 11] [4, 5, 6, 7, 12] 13 160846563762518706605376,
  .xy21 378 1752 [0, 2, 8, 11] [1, 3, 9, 12] [4, 5, 6, 7, 10] 13 160846563762518706605376,
  .xy21 381 1750 [0, 2, 9, 11] [1, 3, 10, 12] [4, 5, 6, 7, 8] 13 321693127525037413210752,
  .xy21 395 1535 [0, 3, 5, 7] [1, 4, 6, 8] [2, 9, 10, 11, 12] 13 102763082403831395886768,
  .xy21 396 1521 [0, 3, 5, 8] [1, 4, 6, 9] [2, 7, 10, 11, 12] 13 58083481358687310718608,
  .xy21 397 1512 [0, 3, 5, 9] [1, 4, 6, 10] [2, 7, 8, 11, 12] 13 146942387166362524137033,
  .xy21 398 1507 [0, 3, 5, 10] [1, 4, 6, 11] [2, 7, 8, 9, 12] 13 160846563762518706605376,
  .xy21 399 1505 [0, 3, 5, 11] [1, 4, 6, 12] [2, 7, 8, 9, 10] 13 189888304441862361964680,
  .xy21 402 1466 [0, 3, 6, 8] [1, 4, 7, 9] [2, 5, 10, 11, 12] 13 160846563762518706605376,
  .xy21 403 1457 [0, 3, 6, 9] [1, 4, 7, 10] [2, 5, 8, 11, 12] 13 80423281881259353302688,
  .xy21 404 1452 [0, 3, 6, 10] [1, 4, 7, 11] [2, 5, 8, 9, 12] 13 87125222038030966077912,
  .xy21 405 1450 [0, 3, 6, 11] [1, 4, 7, 12] [2, 5, 8, 9, 10] 13 154144623605747093830152,
  .xy21 408 1432 [0, 3, 7, 9] [1, 4, 8, 10] [2, 5, 6, 11, 12] 13 241269845643778059908064,
  .xy21 409 1427 [0, 3, 7, 10] [1, 4, 8, 11] [2, 5, 6, 9, 12] 13 80423281881259353302688,
  .xy21 410 1425 [0, 3, 7, 11] [1, 4, 8, 12] [2, 5, 6, 9, 10] 13 160846563762518706605376,
  .xy21 413 1418 [0, 3, 8, 10] [1, 4, 9, 11] [2, 5, 6, 7, 12] 13 160846563762518706605376,
  .xy21 414 1416 [0, 3, 8, 11] [1, 4, 9, 12] [2, 5, 6, 7, 10] 13 226416584983694010114869,
  .xy21 417 1414 [0, 3, 9, 11] [1, 4, 10, 12] [2, 5, 6, 7, 8] 13 256123106303862109701259,
  .xy21 430 1326 [0, 4, 6, 8] [1, 5, 7, 9] [2, 3, 10, 11, 12] 13 171339644283085970673728,
  .xy21 431 1317 [0, 4, 6, 9] [1, 5, 7, 10] [2, 3, 8, 11, 12] 13 160846563762518706605376,
  .xy21 432 1312 [0, 4, 6, 10] [1, 5, 7, 11] [2, 3, 8, 9, 12] 13 160846563762518706605376,
  .xy21 433 1310 [0, 4, 6, 11] [1, 5, 7, 12] [2, 3, 8, 9, 10] 13 321693127525037413210752,
  .xy21 436 1292 [0, 4, 7, 9] [1, 5, 8, 10] [2, 3, 6, 11, 12] 13 80423281881259353302688,
  .xy21 437 1287 [0, 4, 7, 10] [1, 5, 8, 11] [2, 3, 6, 9, 12] 13 80423281881259353302688,
  .xy21 438 1285 [0, 4, 7, 11] [1, 5, 8, 12] [2, 3, 6, 9, 10] 13 160846563762518706605376,
  .xy21 441 1278 [0, 4, 8, 10] [1, 5, 9, 11] [2, 3, 6, 7, 12] 13 192788054202193461090141,
  .xy21 442 1276 [0, 4, 8, 11] [1, 5, 9, 12] [2, 3, 6, 7, 10] 13 217378601738427599249780,
  .xy21 445 1274 [0, 4, 9, 11] [1, 5, 10, 12] [2, 3, 6, 7, 8] 13 345584371430387873869036,
  .xy21 457 1243 [0, 5, 7, 9] [1, 6, 8, 10] [2, 3, 4, 11, 12] 13 402116409406296766513440,
  .xy21 458 1238 [0, 5, 7, 10] [1, 6, 8, 11] [2, 3, 4, 9, 12] 13 160846563762518706605376,
  .xy21 459 1236 [0, 5, 7, 11] [1, 6, 8, 12] [2, 3, 4, 9, 10] 13 321693127525037413210752,
  .xy21 462 1229 [0, 5, 8, 10] [1, 6, 9, 11] [2, 3, 4, 7, 12] 13 209328355204103305423299,
  .xy21 463 1227 [0, 5, 8, 11] [1, 6, 9, 12] [2, 3, 4, 7, 10] 13 306055267159236983401896,
  .xy21 466 1225 [0, 5, 9, 11] [1, 6, 10, 12] [2, 3, 4, 7, 8] 13 256907706009578489716920,
  .xy21 477 1216 [0, 6, 8, 10] [1, 7, 9, 11] [2, 3, 4, 5, 12] 13 437757706878153909227419,
  .xy21 478 1214 [0, 6, 8, 11] [1, 7, 9, 12] [2, 3, 4, 5, 10] 13 379878992247982849349909,
  .xy21 481 1212 [0, 6, 9, 11] [1, 7, 10, 12] [2, 3, 4, 5, 8] 13 804232818812593533026880,
  .xy21 491 1210 [0, 7, 9, 11] [1, 8, 10, 12] [2, 3, 4, 5, 6] 13 308289247211494187660304,
  .xy12 506 1189 [2, 3, 4, 5] [0, 6, 8, 10, 12] [1, 7, 9, 11, 13] 321693127525037413210752,
  .xy12 508 1169 [2, 3, 4, 7] [0, 5, 8, 10, 12] [1, 6, 9, 11, 13] 328395067681809025985976,
  .xy12 510 1163 [2, 3, 4, 9] [0, 5, 7, 10, 12] [1, 6, 8, 11, 13] 269873260621529607136605,
  .xy12 512 1161 [2, 3, 4, 11] [0, 5, 7, 9, 12] [1, 6, 8, 10, 13] 219694327128706935971914,
  .xy12 514 1160 [2, 3, 4, 13] [0, 5, 7, 9, 11] [1, 6, 8, 10, 12] 143982778285039850151924,
  .xy12 523 1134 [2, 3, 6, 7] [0, 4, 8, 10, 12] [1, 5, 9, 11, 13] 294072376787162465330176,
  .xy12 525 1128 [2, 3, 6, 9] [0, 4, 7, 10, 12] [1, 5, 8, 11, 13] 102763082403831395886768,
  .xy12 527 1126 [2, 3, 6, 11] [0, 4, 7, 9, 12] [1, 5, 8, 10, 13] 69720443233219519600396,
  .xy12 529 1125 [2, 3, 6, 13] [0, 4, 7, 9, 11] [1, 5, 8, 10, 12] 174759833167109003893669,
  .xy12 536 1118 [2, 3, 8, 9] [0, 4, 6, 10, 12] [1, 5, 7, 11, 13] 193766001770708586251348,
  .xy12 538 1116 [2, 3, 8, 11] [0, 4, 6, 9, 12] [1, 5, 7, 10, 13] 99089435125901168910605,
  .xy12 540 1115 [2, 3, 8, 13] [0, 4, 6, 9, 11] [1, 5, 7, 10, 12] 80423281881259353302688,
  .xy12 545 1113 [2, 3, 10, 11] [0, 4, 6, 8, 12] [1, 5, 7, 9, 13] 80423281881259353302688,
  .xy12 547 1112 [2, 3, 10, 13] [0, 4, 6, 8, 11] [1, 5, 7, 9, 12] 51381541201915697943384,
  .xy21 560 710 [1, 3, 5, 7] [2, 4, 6, 8] [0, 9, 10, 11, 12] 13 224649321038101030751243,
  .xy21 561 696 [1, 3, 5, 8] [2, 4, 6, 9] [0, 7, 10, 11, 12] 13 121804344917509649748309,
  .xy21 562 687 [1, 3, 5, 9] [2, 4, 6, 10] [0, 7, 8, 11, 12] 13 196590244598633974739904,
  .xy21 563 682 [1, 3, 5, 10] [2, 4, 6, 11] [0, 7, 8, 9, 12] 13 206284144924368014372356,
  .xy21 564 680 [1, 3, 5, 11] [2, 4, 6, 12] [0, 7, 8, 9, 10] 13 286084012923179448119939,
  .xy21 567 641 [1, 3, 6, 8] [2, 4, 7, 9] [0, 5, 10, 11, 12] 13 159987562395301055562367,
  .xy21 568 632 [1, 3, 6, 9] [2, 4, 7, 10] [0, 5, 8, 11, 12] 13 102763082403831395886768,
  .xy21 569 627 [1, 3, 6, 10] [2, 4, 7, 11] [0, 5, 8, 9, 12] 13 160846563762518706605376,
  .xy21 570 625 [1, 3, 6, 11] [2, 4, 7, 12] [0, 5, 8, 9, 10] 13 321693127525037413210752,
  .xy21 573 607 [1, 3, 7, 9] [2, 4, 8, 10] [0, 5, 6, 11, 12] 13 321693127525037413210752,
  .xy21 574 602 [1, 3, 7, 10] [2, 4, 8, 11] [0, 5, 6, 9, 12] 13 160846563762518706605376,
  .xy21 575 600 [1, 3, 7, 11] [2, 4, 8, 12] [0, 5, 6, 9, 10] 13 368606708622438702637320,
  .xy21 578 593 [1, 3, 8, 10] [2, 4, 9, 11] [0, 5, 6, 7, 12] 13 321693127525037413210752,
  .xy21 579 591 [1, 3, 8, 11] [2, 4, 9, 12] [0, 5, 6, 7, 10] 13 435626110190154830389560,
  .xy21 582 589 [1, 3, 9, 11] [2, 4, 10, 12] [0, 5, 6, 7, 8] 13 643386255050074826421504,
  .xy12 587 1078 [2, 5, 6, 7] [0, 3, 8, 10, 12] [1, 4, 9, 11, 13] 227823288396375015431921,
  .xy12 589 1072 [2, 5, 6, 9] [0, 3, 7, 10, 12] [1, 4, 8, 11, 13] 102763082403831395886768,
  .xy12 591 1070 [2, 5, 6, 11] [0, 3, 7, 9, 12] [1, 4, 8, 10, 13] 73721341724487740527464,
  .xy12 593 1069 [2, 5, 6, 13] [0, 3, 7, 9, 11] [1, 4, 8, 10, 12] 96187662104377096132625,
  .xy21 595 501 [1, 4, 6, 8] [2, 5, 7, 9] [0, 3, 10, 11, 12] 13 291627707067960006558719,
  .xy21 596 492 [1, 4, 6, 9] [2, 5, 7, 10] [0, 3, 8, 11, 12] 13 160846563762518706605376,
  .xy21 597 487 [1, 4, 6, 10] [2, 5, 7, 11] [0, 3, 8, 9, 12] 13 160846563762518706605376,
  .xy21 598 485 [1, 4, 6, 11] [2, 5, 7, 12] [0, 3, 8, 9, 10] 13 359670788413409885603688,
  .xy12 600 1062 [2, 5, 8, 9] [0, 3, 6, 10, 12] [1, 4, 7, 11, 13] 51381541201915697943384,
  .xy21 601 467 [1, 4, 7, 9] [2, 5, 8, 10] [0, 3, 6, 11, 12] 13 229255984150691646664027,
  .xy21 622 418 [1, 5, 7, 9] [2, 6, 8, 10] [0, 3, 4, 11, 12] 13 353305451778769487106048,
  .xy12 636 1047 [2, 7, 8, 9] [0, 3, 5, 10, 12] [1, 4, 6, 11, 13] 102763082403831395886768,
  .xy21 715 216 [2, 4, 6, 8] [3, 5, 7, 9] [0, 1, 10, 11, 12] 13 411052329615325583547072,
  .xy21 716 207 [2, 4, 6, 9] [3, 5, 7, 10] [0, 1, 8, 11, 12] 13 411052329615325583547072,
  .xy21 717 202 [2, 4, 6, 10] [3, 5, 7, 11] [0, 1, 8, 9, 12] 13 537267289241443814684912,
  .xy21 718 200 [2, 4, 6, 11] [3, 5, 7, 12] [0, 1, 8, 9, 10] 13 631104278089074012462472,
  .xy21 721 182 [2, 4, 7, 9] [3, 5, 8, 10] [0, 1, 6, 11, 12] 13 462433870817241281490456,
  .xy21 742 133 [2, 5, 7, 9] [3, 6, 8, 10] [0, 1, 4, 11, 12] 13 793570276260976689409253,
  .xy12 791 994 [4, 5, 6, 7] [0, 2, 8, 10, 12] [1, 3, 9, 11, 13] 154144623605747093830152,
  .xy12 793 988 [4, 5, 6, 9] [0, 2, 7, 10, 12] [1, 3, 8, 11, 13] 102763082403831395886768,
  .xy12 795 986 [4, 5, 6, 11] [0, 2, 7, 9, 12] [1, 3, 8, 10, 13] 51381541201915697943384,
  .xy12 797 985 [4, 5, 6, 13] [0, 2, 7, 9, 11] [1, 3, 8, 10, 12] 80423281881259353302688,
  .xy12 804 978 [4, 5, 8, 9] [0, 2, 6, 10, 12] [1, 3, 7, 11, 13] 80423281881259353302688,
  .xy21 826 52 [3, 5, 7, 9] [4, 6, 8, 10] [0, 1, 2, 11, 12] 13 565196953221072677377224,
  .xy12 840 963 [4, 7, 8, 9] [0, 2, 5, 10, 12] [1, 3, 6, 11, 13] 51381541201915697943384,
  .xy12 931 942 [6, 7, 8, 9] [0, 2, 4, 10, 12] [1, 3, 5, 11, 13] 80423281881259353302688,
  .part 83 1195 1629 6488796730695208902469,
  .part 90 1076 1683 29041740679343655359304,
  .part 91 1195 1573 14737250869113784369548,
  .part 97 1177 1564 33140780783745782843320,
  .part 98 1179 1561 48482340472057381456540,
  .part 102 1168 1557 10162484200340851851547,
  .part 102 1157 1566 33140780783745782843320,
  .part 103 1157 1564 18240760418169915100064,
  .part 109 1185 1546 38738101159158815096652,
  .part 109 1149 1561 2899200729858316486844,
  .part 111 1144 1565 20054984664440187679942,
  .part 113 1144 1562 20725719568608513309803,
  .part 128 1178 1429 2056269139196193994824,
  .part 135 1196 1363 22339800522572042584080,
  .part 141 1198 1342 22339800522572042584080,
  .part 141 1188 1347 16864424357112464626771,
  .part 143 1185 1347 12643440042756882846732,
  .part 145 1166 1356 1724590961210132520563,
  .part 145 1104 1404 21009495177929311301995,
  .part 146 1162 1354 2313341098622203243396,
  .part 147 1168 1347 21873676802046350469881,
  .part 150 1171 1343 33562736033277106949581,
  .part 152 1148 1355 19795647894050740832471,
  .part 153 1148 1353 26072188708188621843231,
  .part 156 1182 1336 8935920209028817033632,
  .part 156 1143 1356 49656950240705565422821,
  .part 157 1160 1342 6831963045727451051038,
  .part 157 1151 1346 15433810314884432498351,
  .part 157 1144 1353 10600836968866996953639,
  .part 159 1179 1335 2899200729858316486844,
  .part 167 1201 1288 9691703393124025906663,
  .part 168 1191 1288 41689837808791672036721,
  .part 168 1188 1291 3652033246662515279767,
  .part 170 1177 1293 18240760418169915100064,
  .part 172 1178 1289 1141997441516008203474,
  .part 172 1176 1291 22205234288314739540365,
  .part 175 1191 1267 2989763236352413131439,
  .part 179 1178 1268 6505381768484555833475,
  .part 184 1166 1263 29041740679343655359304,
  .part 185 1156 1270 38639930898682574541264,
  .part 187 1150 1272 4920861896208863447791,
  .part 188 1152 1267 47588292527913077583989,
  .part 190 1149 1267 803485437650207227956,
  .part 193 1150 1263 17418938626363179136289,
  .part 197 1156 1258 5394999601509434963982,
  .part 199 1155 1258 8980920544697001773501,
  .part 213 1156 1242 7346610701723688438138,
  .part 216 1188 1224 16881651813607385953949,
  .part 216 1152 1239 3793248674002620359395,
  .part 220 1162 1230 1016541176357589383794,
  .part 220 1143 1244 1724590961210132520563,
  .part 233 1122 1242 44034930500192009505246,
  .part 239 1114 1239 47588292527913077583989,
  .part 243 1109 1240 51381541201915697943384,
  .part 248 1120 1230 1895994287448117099604,
  .part 258 1099 1235 51381541201915697943384,
  .part 268 1114 1224 3793248674002620359395,
  .part 299 695 1639 13330449097339339297354,
  .part 303 697 1630 15637860365800429808856,
  .part 307 698 1580 4856650081437329548838,
  .part 307 695 1583 2307411268461090511502,
  .part 308 699 1575 20089007396547575224981,
  .part 309 709 1569 10815260809413553509645,
  .part 310 708 1569 8538111602913966247081,
  .part 311 707 1569 15325750467151163913671,
  .part 312 706 1569 16702418322437014272987,
  .part 312 700 1572 51381541201915697943384,
  .part 313 705 1562 556524791921818281900,
  .part 315 707 1551 22609233487361489553570,
  .part 316 699 1553 3472120686075879578256,
  .part 317 702 1551 18874476849567732087994,
  .part 319 701 1550 37980121042453592497832,
  .part 320 679 1558 11107073529102725916977,
  .part 323 701 1546 12643440042756882846732,
  .part 324 677 1553 47909420515839818365128,
  .part 326 698 1544 758842220299805796163,
  .part 331 688 1545 51381541201915697943384,
  .part 359 698 1349 1086447855034477430223,
  .part 394 709 1264 6150776373380763455036,
  .part 401 675 1268 2583604408608377010719,
  .part 519 705 1031 42286904807079913414403,
  .part 530 676 1021 7630873784293058061012,
  .part 530 675 1022 13904176596156182468343,
  .part 531 709 1003 29007462056304717141472,
  .part 532 679 1013 11506832068962909014350,
  .part 541 689 1004 51381541201915697943384,
  .part 553 699 955 5480612596720200556067,
  .part 554 708 947 42843429599001731696303,
  .part 555 709 945 5408041962816663837231,
  .part 555 705 947 8538111602913966247081,
  .part 557 704 946 51381541201915697943384,
  .part 615 644 906 51381541201915697943384,
  .part 615 640 910 29041740679343655359304,
  .part 673 698 836 44679601045144085168160,
  .part 673 695 839 35743680836115268134528,
  .part 674 699 831 73721341724487740527464,
  .part 675 699 830 51381541201915697943384,
  .part 677 702 827 51381541201915697943384,
  .part 686 679 814 28767635603850063012057,
  .part 686 678 815 51381541201915697943384,
  .part 707 707 788 13446557247403044476143
]

private def certR5Chunk6 : List DualEntry := [
  .part 735 642 788 15595183431940610883161,
  .part 735 640 790 22339800522572042584080,
  .part 798 677 752 3472120686075879578256,
  .part 819 643 751 6729195483215588092308,
  .part 819 642 752 22312545196128067266996,
  .part 875 588 750 23530684971065203128490,
  .part 875 587 751 51381541201915697943384,
  .part 875 584 754 51381541201915697943384,
  .part 75 1066 1885 5577677167661515865727,
  .part 83 973 1895 51381541201915697943384,
  .part 91 983 1815 51381541201915697943384,
  .part 100 1027 1705 14341347156796199037376,
  .part 102 1027 1696 15675235071891897866278,
  .part 104 1045 1661 51381541201915697943384,
  .part 104 1042 1664 29041740679343655359304,
  .part 105 1075 1632 51381541201915697943384,
  .part 107 1063 1636 29551129770390727097149,
  .part 109 1089 1614 9744239312898566359888,
  .part 112 1141 1567 23095687174302645485910,
  .part 112 1069 1629 5790820593737919738482,
  .part 112 1053 1640 51381541201915697943384,
  .part 113 1089 1608 22620510920965013039257,
  .part 115 1066 1629 39101923877482569302433,
  .part 117 1097 1591 36991445462937261710907,
  .part 117 1088 1605 20307436190033668992040,
  .part 117 1071 1625 784599705716380015661,
  .part 118 1060 1630 35743680836115268134528,
  .part 120 1107 1579 40274467672812972026407,
  .part 128 866 1882 22339800522572042584080,
  .part 143 1057 1454 16450920476037937336185,
  .part 143 874 1772 29945415386958128335627,
  .part 145 823 1831 18763669650092996663925,
  .part 147 823 1822 19371854206211410283034,
  .part 147 795 1892 39177750873001592549773,
  .part 149 1067 1429 46977124440064472827268,
  .part 152 844 1777 50883394674310046110329,
  .part 154 1098 1388 11106356918622837891340,
  .part 156 1063 1422 21830411431524970846235,
  .part 157 1060 1423 15637860365800429808856,
  .part 158 1089 1398 19016790968052118544239,
  .part 158 1142 1354 26728399580721452115908,
  .part 159 1088 1398 10709904434396941539572,
  .part 169 869 1689 12741610303233123402120,
  .part 169 859 1699 3478731075838467603830,
  .part 170 859 1696 14260790986581735182524,
  .part 175 999 1440 27975466900099764649775,
  .part 177 999 1435 18501341838117377178007,
  .part 179 874 1646 21478802748817388533452,
  .part 179 872 1647 51381541201915697943384,
  .part 180 987 1440 2515654125784714952276,
  .part 181 998 1426 25156261588100408039582,
  .part 182 879 1631 29084417613203474284999,
  .part 182 878 1632 51338864268055879017689,
  .part 184 1094 1321 51381541201915697943384,
  .part 185 1098 1314 28377302142881336389936,
  .part 188 1098 1307 9673582363205028804045,
  .part 188 1096 1309 51381541201915697943384,
  .part 189 1110 1294 3227932078325282602173,
  .part 190 976 1426 41396427822428466900508,
  .part 191 1097 1304 36619914922537755977984,
  .part 193 1141 1273 33962602575552518807095,
  .part 194 961 1437 13135093691279696154860,
  .part 194 868 1626 22297123588712223658385,
  .part 195 1142 1269 24653141621194245827476,
  .part 195 1092 1305 51381541201915697943384,
  .part 197 1098 1297 2224299777206494858063,
  .part 198 1093 1301 6960320263941861861324,
  .part 209 1077 1291 5949696142212808989734,
  .part 209 1074 1294 40287065214469723213146,
  .part 211 869 1580 8992066173981168345295,
  .part 211 844 1605 498146527605651833055,
  .part 211 1077 1284 45431845059702888953650,
  .part 213 1067 1289 4404416761851225116116,
  .part 217 1057 1290 20071949899662474600543,
  .part 218 1033 1320 17223118395747367383347,
  .part 222 1033 1314 23004239059034361553448,
  .part 223 1068 1278 51381541201915697943384,
  .part 230 943 1404 29800582899643461155467,
  .part 234 1017 1320 9447730344352828750552,
  .part 237 1026 1302 22339800522572042584080,
  .part 238 1024 1302 29041740679343655359304,
  .part 240 1059 1265 6078151929928392284584,
  .part 241 869 1550 29647864724701406195969,
  .part 242 1017 1305 22008882303078601683596,
  .part 243 1017 1304 5838511571462255774584,
  .part 244 1107 1241 51381541201915697943384,
  .part 245 1057 1262 4155832178175452304364,
  .part 245 1021 1298 5870988658665200756640,
  .part 247 1065 1257 51381541201915697943384,
  .part 248 1024 1295 13517708736255296117820,
  .part 256 915 1422 29551129770390727097149,
  .part 258 1038 1268 11894300286168900217159,
  .part 258 1024 1282 7777893596957233583379,
  .part 262 1097 1233 29151722018356378197877,
  .part 266 1027 1277 21364958973227601039730,
  .part 266 943 1361 21580958302272236787917,
  .part 268 1033 1268 7685580852051415153151,
  .part 269 1059 1250 39217688914561598307579,
  .part 271 1033 1265 3468602895082553853438,
  .part 277 1038 1256 54048012689272604878754,
  .part 294 663 1780 37908645189039484145868,
  .part 300 494 1885 8726812642568355124029,
  .part 302 659 1660 17172078170733151567841,
  .part 303 663 1654 4549781304960527606700,
  .part 304 667 1650 2094530094133166048750,
  .part 306 500 1825 8514009072455483403934,
  .part 310 568 1695 45435487696874688069990,
  .part 312 667 1594 1831482033341733650145,
  .part 312 662 1598 1569459960454970297644,
  .part 313 494 1796 32617871551822701279459,
  .part 314 484 1796 51381541201915697943384,
  .part 315 624 1608 28761030280950684904127,
  .part 315 588 1646 23158121362466877709013,
  .part 317 634 1594 26273478414120814053642,
  .part 317 637 1592 22339800522572042584080,
  .part 322 634 1580 25108062787794883889742,
  .part 323 672 1556 32036161002387202321428,
  .part 324 666 1559 32513861365419534937560,
  .part 326 624 1583 14137492503630650936600,
  .part 329 656 1559 18867679836496163005824,
  .part 331 659 1555 4217616493500693788397,
  .part 333 649 1562 51381541201915697943384,
  .part 334 655 1555 43620843509180518940934,
  .part 334 648 1562 30099296841385366351681,
  .part 337 667 1548 36426217505594054318732,
  .part 337 652 1555 9593640700902822605165,
  .part 338 653 1554 51381541201915697943384,
  .part 339 671 1547 37295124218893686208732,
  .part 340 670 1547 14086416983022011734652,
  .part 340 664 1548 14955323696321643624652,
  .part 348 672 1437 36803512670825374465197,
  .part 359 380 1780 1569459960454970297644,
  .part 364 636 1381 6701940156771612775224,
  .part 365 674 1353 14708515524860079146514,
  .part 365 673 1354 22339800522572042584080,
  .part 365 672 1355 17517820224650448293146,
  .part 371 624 1373 8483018417334362102657,
  .part 376 658 1346 35947730887031265445033,
  .part 385 664 1338 36426217505594054318732,
  .part 385 654 1343 17818805168638590993803,
  .part 391 669 1300 7642856933420648045528,
  .part 392 663 1304 8923114707915686190816,
  .part 394 639 1315 25988343739857425774495,
  .part 394 636 1318 25080932660139764488437,
  .part 400 635 1298 51381541201915697943384,
  .part 401 609 1320 24710692461815501809485,
  .part 423 500 1388 30611200639798625656948,
  .part 423 380 1598 49812081241460727645740,
  .part 424 577 1305 19699076535632067455743,
  .part 424 494 1388 9663983643494234395096,
  .part 428 580 1297 28503039859059856151949,
  .part 428 579 1298 7499021084225661068679,
  .part 428 574 1301 44421220937973836082060,
  .part 429 500 1373 5603398565687649631995,
  .part 429 469 1404 38549124012715397878858,
  .part 430 577 1290 2267850622909567983537,
  .part 435 568 1289 5946053505041009873394,
  .part 456 567 1269 26728399580721452115908,
  .part 471 553 1268 22712673886602449728880,
  .part 471 532 1289 39889073493507454750400,
  .part 521 668 1054 18018053965154366259871,
  .part 524 639 1059 6085700357425707351221,
  .part 526 633 1056 51381541201915697943384,
  .part 527 630 1057 10702838648039833702292,
  .part 528 639 1050 19307497104632564817668,
  .part 528 637 1051 51381541201915697943384,
  .part 531 667 1024 1044198189359512882881,
  .part 532 668 1020 17534908610380746344954,
  .part 533 671 1017 14086416983022011734652,
  .part 533 669 1018 43738684268495049897856,
  .part 534 674 1014 33358981537744538791169,
  .part 534 666 1019 2605389850957829292405,
  .part 535 665 1019 16262289985538333713419,
  .part 538 656 1020 7500075075953448885149,
  .part 538 655 1021 7760697692735179002450,
  .part 539 670 1012 30593184062122073433508,
  .part 539 656 1019 2151242784730105640596,
  .part 541 659 1015 15774772252786684775853,
  .part 542 659 1014 3784987487035882079466,
  .part 543 656 1015 22862543504735980411815,
  .part 546 661 1012 17934667150240929442327,
  .part 548 666 1008 16262289985538333713419,
  .part 549 665 1008 35119251216377364229965,
  .part 549 662 1009 624429619737903904563,
  .part 550 654 1013 33562736033277106949581,
  .part 553 658 991 15433810314884432498351,
  .part 554 667 976 9985113379487231042876,
  .part 554 659 984 10432086797859285731827,
  .part 555 674 968 1112155329079693192095,
  .part 590 583 968 43557697692601673576744,
  .part 592 581 967 16395840482505652407676,
  .part 594 674 911 22339800522572042584080,
  .part 675 673 849 29041740679343655359304,
  .part 676 672 848 16405588505968370806997,
  .part 678 670 848 6701940156771612775224,
  .part 679 637 867 29041740679343655359304,
  .part 681 631 857 39042218845009056857067,
  .part 687 668 819 15828578626380585338559,
  .part 692 657 820 51381541201915697943384,
  .part 708 583 855 7823843509314024366640,
  .part 708 580 858 9601140886629929262068,
  .part 708 579 859 33642019139495495157030,
  .part 709 578 854 51008667837885290798584,
  .part 709 577 855 29414614043374062504104,
  .part 710 576 853 51338864268055879017689,
  .part 711 581 848 34985700719410045535708,
  .part 712 579 849 10240500978194541717675,
  .part 792 499 855 3741418141736393272072,
  .part 793 494 854 372873364030407144800,
  .part 794 500 847 6652932923973939250507,
  .part 794 498 849 12099299544377500866405,
  .part 796 497 847 51381541201915697943384,
  .part 798 674 755 14755848484810482693848,
  .part 876 578 754 372873364030407144800,
  .part 876 576 756 42676933859818925695,
  .part 881 566 756 16837950350429549965693,
  .part 896 553 754 28668867315313248214504,
  .part 896 552 755 372873364030407144800,
  .part 73 1012 1967 34537891786286423957,
  .part 74 1006 1981 51381541201915697943384,
  .part 90 954 1852 51381541201915697943384,
  .part 91 949 1861 14304489810229870989756,
  .part 93 909 1937 15870652544251559511179,
  .part 96 928 1864 66118792071029482312932,
  .part 97 940 1843 22339800522572042584080,
  .part 97 928 1862 22339800522572042584080,
  .part 100 912 1904 51381541201915697943384,
  .part 103 933 1832 51381541201915697943384,
  .part 106 1012 1711 2819152097766408643592,
  .part 109 940 1812 29041740679343655359304,
  .part 111 914 1879 21470663706743856031714,
  .part 116 971 1760 51381541201915697943384,
  .part 118 1039 1649 25912836362260183363376,
  .part 118 937 1807 18766764682883901804784,
  .part 130 794 1982 51381541201915697943384,
  .part 131 838 1867 51381541201915697943384,
  .part 136 780 1966 51381541201915697943384,
  .part 139 792 1924 39842475741926108093941,
  .part 141 873 1775 41219057001574846091837,
  .part 143 870 1775 10162484200340851851547,
  .part 149 822 1821 51381541201915697943384,
  .part 152 829 1799 9744239312898566359888,
  .part 154 767 1956 51381541201915697943384,
  .part 158 1058 1424 17128818361550370476221,
  .part 161 851 1760 22339800522572042584080,
  .part 163 1039 1439 12105901564768857366368,
  .part 169 834 1731 22339800522572042584080,
  .part 172 958 1509 15637860365800429808856,
  .part 174 758 1932 11375999084138876118520,
  .part 175 758 1922 26599493278081379453376
]

private def certR5Chunk7 : List DualEntry := [
  .part 176 813 1731 29041740679343655359304,
  .part 179 990 1439 1057556162041710992377,
  .part 181 937 1501 3885479091243247319722,
  .part 183 731 1969 4735080567905055081839,
  .part 185 758 1891 13406048839695442371488,
  .part 194 818 1684 44991064601267433489443,
  .part 196 957 1439 29834258687835164382081,
  .part 196 958 1438 12645900196838002951628,
  .part 197 958 1437 1442934839810627323327,
  .part 197 956 1439 34761016596238668786563,
  .part 207 900 1525 28178312094034298358664,
  .part 209 1040 1328 34186520524576821099808,
  .part 213 958 1398 21654845799466637859573,
  .part 215 1058 1294 7866543909120692128065,
  .part 218 990 1363 29041740679343655359304,
  .part 218 829 1614 41637301889017131583496,
  .part 220 914 1473 51381541201915697943384,
  .part 222 839 1593 52989016832979849109731,
  .part 225 851 1578 22388807755369716108797,
  .part 227 955 1383 29283950084554158187522,
  .part 227 750 1810 48860351408779806116889,
  .part 230 914 1461 359747724781114814521,
  .part 230 1022 1325 37477364605759515475041,
  .part 234 870 1557 41219057001574846091837,
  .part 237 977 1351 51381541201915697943384,
  .part 242 819 1593 7032858376265053675708,
  .part 245 908 1439 2787436275241288357832,
  .part 245 816 1593 25624606887795479361715,
  .part 245 937 1382 22339800522572042584080,
  .part 246 935 1383 44679601045144085168160,
  .part 246 787 1649 25468704839655514580008,
  .part 248 934 1383 21580958302272236787917,
  .part 248 906 1439 17128818361550370476221,
  .part 257 819 1578 22602256845897717380646,
  .part 258 818 1578 6390476600648264453941,
  .part 263 723 1891 15798513016907639194136,
  .part 263 906 1424 34252722840365327467163,
  .part 263 786 1634 30372046023986386641389,
  .part 267 911 1419 29041740679343655359304,
  .part 268 839 1552 14030384734736278642509,
  .part 268 910 1419 22339800522572042584080,
  .part 271 817 1571 57771038107132204178182,
  .part 271 751 1755 19183640879044595271068,
  .part 273 835 1552 37351156467179419300875,
  .part 273 814 1573 36644290332801913573836,
  .part 291 565 1898 21628477902066180383453,
  .part 291 550 1918 7413262777277474975851,
  .part 293 572 1886 44679601045144085168160,
  .part 294 565 1892 12203790328914105393611,
  .part 294 538 1931 4636930017242086281260,
  .part 301 427 1984 102763082403831395886768,
  .part 302 496 1880 49171814964903154438172,
  .part 303 454 1931 37637459580756104216952,
  .part 305 483 1862 29041740679343655359304,
  .part 309 410 1959 3450056775244965007804,
  .part 310 496 1810 2209726237012543505212,
  .part 311 478 1825 42867532129460214539450,
  .part 313 448 1861 37077051391685826953628,
  .part 314 565 1673 17549272970935412166320,
  .part 315 614 1620 5894896750480301135978,
  .part 316 392 1984 76951161195183473724432,
  .part 320 603 1620 45486644451435396807406,
  .part 320 547 1676 23829563900721230578305,
  .part 321 511 1741 51381541201915697943384,
  .part 322 448 1822 3933677891548771469562,
  .part 326 538 1676 14145405955413198626541,
  .part 327 420 1882 29041740679343655359304,
  .part 328 392 1957 51347003310129411519427,
  .part 329 445 1812 22339800522572042584080,
  .part 329 618 1583 34936637429823956495282,
  .part 329 550 1651 4279164092367191217502,
  .part 332 529 1683 22339800522572042584080,
  .part 333 527 1684 6701940156771612775224,
  .part 338 559 1634 21009495177929311301995,
  .part 342 363 1932 29204561856603081565624,
  .part 346 322 1953 11437020724676667857063,
  .part 346 313 1969 46646460634010642861545,
  .part 347 322 1951 29475949310410940961988,
  .part 347 318 1957 51381541201915697943384,
  .part 348 363 1891 22176979345312616377760,
  .part 348 375 1880 2209726237012543505212,
  .part 348 334 1931 9107151603917507445172,
  .part 351 547 1531 18718824184020484322994,
  .part 358 526 1531 3702686167508523714800,
  .part 386 478 1531 8514009072455483403934,
  .part 387 349 1735 51381541201915697943384,
  .part 388 650 1329 51381541201915697943384,
  .part 389 454 1531 13744081621159593726432,
  .part 394 448 1525 23203229107881399584720,
  .part 429 582 1291 19574577524725634133518,
  .part 543 614 1043 12123157214674065123893,
  .part 544 647 1023 7790953381463784452823,
  .part 544 619 1037 38114572775358727359933,
  .part 546 599 1055 51381541201915697943384,
  .part 547 652 1015 18594593867315119072267,
  .part 548 599 1054 33363487236761331683513,
  .part 549 617 1035 44679601045144085168160,
  .part 550 647 1018 7642856933420648045528,
  .part 558 648 990 21282244360530331591703,
  .part 558 652 984 23193306633697756265952,
  .part 558 647 991 35947730887031265445033,
  .part 590 562 987 14525783666085637141864,
  .part 591 572 975 6701940156771612775224,
  .part 592 572 974 51381541201915697943384,
  .part 593 580 967 13277360456225912529367,
  .part 594 550 993 31658481971966158338664,
  .part 600 552 975 29041740679343655359304,
  .part 682 618 867 16444903772091741448102,
  .part 685 619 862 13266968426556970583451,
  .part 688 603 867 5894896750480301135978,
  .part 712 562 864 36855757535830060801520,
  .part 713 560 865 51381541201915697943384,
  .part 714 552 871 21966927158541635439280,
  .part 714 377 1046 26649391045527654053542,
  .part 714 582 841 31806963677190063809866,
  .part 735 529 873 29041740679343655359304,
  .part 735 377 1025 13446557247403044476143,
  .part 736 371 1025 2472993258734134747918,
  .part 756 531 840 44837464013076019722183,
  .part 792 483 871 2960522015035219503152,
  .part 794 483 862 38114572775358727359933,
  .part 795 474 871 15640320519881549913752,
  .part 796 377 967 11285592908984999413699,
  .part 798 379 960 51381541201915697943384,
  .part 798 468 871 10813771508457293087200,
  .part 820 373 939 51381541201915697943384,
  .part 825 483 819 5917847353372341548471,
  .part 82 975 1894 15637860365800429808856,
  .part 83 969 1901 22552943948648446456835,
  .part 89 1083 1680 29084417613203474284999,
  .part 89 1046 1718 24732150156388043889842,
  .part 96 905 1924 14304489810229870989756,
  .part 98 938 1844 31940941409201971846148,
  .part 100 1101 1617 12645900196838002951628,
  .part 100 1074 1644 2054493325709453370300,
  .part 102 982 1769 11047477821857271423225,
  .part 102 922 1864 10397304003423549318318,
  .part 103 894 1932 10800980261173740259240,
  .part 108 894 1922 8006293842844961120591,
  .part 108 972 1767 23208937338400229136446,
  .part 112 1050 1644 155232911303090134912,
  .part 113 905 1885 37077051391685826953628,
  .part 114 1043 1648 39887628604366049576920,
  .part 117 936 1808 22339800522572042584080,
  .part 119 936 1807 29041740679343655359304,
  .part 119 904 1881 51381541201915697943384,
  .part 134 857 1824 12339322356906641086317,
  .part 135 1044 1508 13370009742890861825319,
  .part 135 856 1823 22339800522572042584080,
  .part 136 834 1851 29041740679343655359304,
  .part 137 1052 1495 15801896399000693968819,
  .part 140 866 1783 2460154081120104896,
  .part 143 789 1915 11221021775165552932597,
  .part 145 789 1907 29885543430290391456267,
  .part 145 1074 1434 9039982661736521359938,
  .part 148 863 1766 12741610303233123402120,
  .part 153 791 1884 28783360572173406273204,
  .part 155 1005 1515 13904176596156182468343,
  .part 157 1050 1434 31918811185980042990804,
  .part 158 802 1845 17549272970935412166320,
  .part 159 1011 1489 51381541201915697943384,
  .part 159 833 1780 11903436052421243499872,
  .part 163 1021 1471 37898009815268495554833,
  .part 167 749 1976 9598190219338919181960,
  .part 168 979 1495 22339800522572042584080,
  .part 168 744 1976 12741610303233123402120,
  .part 169 866 1692 15637860365800429808856,
  .part 169 998 1472 26225279613815289903802,
  .part 170 879 1680 22297123588712223658385,
  .part 170 875 1682 25624606887795479361715,
  .part 171 840 1718 16945742696330896021769,
  .part 172 863 1689 38639930898682574541264,
  .part 175 756 1924 19574376172331761443767,
  .part 176 756 1918 14926537745294567608229,
  .part 178 749 1922 3840227985990592792445,
  .part 178 992 1438 38735641005077694991756,
  .part 181 964 1460 51381541201915697943384,
  .part 183 802 1738 35354137933295871700690,
  .part 183 982 1433 40334063380058426520159,
  .part 190 738 1921 49311957923841205279521,
  .part 192 843 1648 41780400315285768681316,
  .part 192 967 1434 10422747354199133592642,
  .part 193 856 1633 29041740679343655359304,
  .part 195 833 1654 4388599058149409531828,
  .part 196 749 1883 37943122996586185968979,
  .part 198 816 1682 25756934314120218581669,
  .part 199 753 1877 51381541201915697943384,
  .part 199 813 1685 22339800522572042584080,
  .part 200 837 1646 6744617090631431700919,
  .part 200 932 1475 37977660888372472392936,
  .part 201 935 1471 6701940156771612775224,
  .part 206 1052 1322 35579644802915003974565,
  .part 212 755 1824 36252819353074808104736,
  .part 213 1040 1316 17195020677338876843576,
  .part 213 785 1705 16936833728885780685232,
  .part 218 909 1479 22339800522572042584080,
  .part 218 1031 1322 3016309747925432111160,
  .part 220 1032 1318 26300608541775933454947,
  .part 221 1044 1299 38011531459024836118065,
  .part 222 1031 1316 4430025989245142639509,
  .part 223 904 1479 29041740679343655359304,
  .part 225 909 1472 13171088135092095848125,
  .part 225 1036 1303 10797411509198918157354,
  .part 226 752 1808 25596875319711751098132,
  .part 228 837 1590 44679601045144085168160,
  .part 228 833 1594 16848745673175129811620,
  .part 229 952 1384 51381541201915697943384,
  .part 229 836 1590 6701940156771612775224,
  .part 230 1025 1322 12785586651075261857659,
  .part 232 1019 1319 606124045357750836665,
  .part 233 1023 1313 36388351381067343797442,
  .part 234 1019 1316 29756494535331678460299,
  .part 235 932 1404 13403880313543225550448,
  .part 235 788 1664 22339800522572042584080,
  .part 236 1023 1308 7202236439384569693119,
  .part 237 1020 1308 6701940156771612775224,
  .part 238 970 1357 51381541201915697943384,
  .part 240 908 1444 18807274104018701379831,
  .part 241 1010 1319 50775417156557947106719,
  .part 242 1016 1306 51381541201915697943384,
  .part 243 900 1454 23203229107881399584720,
  .part 244 899 1454 11727391617996361022479,
  .part 245 1016 1303 19644617358809889938057,
  .part 246 753 1773 10274975996459753554520,
  .part 247 972 1345 28172603863515468806938,
  .part 248 785 1650 5360289859826442973153,
  .part 248 1014 1303 20939512333906889847973,
  .part 255 908 1429 745090143312052846417,
  .part 256 833 1566 18240760418169915100064,
  .part 257 841 1556 57821025035361635922042,
  .part 262 957 1345 6591958817758889936651,
  .part 265 955 1345 16616978520641339199795,
  .part 266 1005 1308 37477364605759515475041,
  .part 267 1032 1270 12741610303233123402120,
  .part 267 744 1766 38639930898682574541264,
  .part 268 894 1444 32574267097896996563553,
  .part 269 948 1352 51381541201915697943384,
  .part 269 927 1373 37295124218893686208732,
  .part 269 899 1429 39654149583919336920905,
  .part 273 802 1594 6427835081278020427977,
  .part 274 837 1549 51381541201915697943384,
  .part 274 828 1558 51381541201915697943384,
  .part 275 934 1361 29800582899643461155467,
  .part 275 850 1544 50622698981615892147221,
  .part 276 802 1592 29041740679343655359304,
  .part 277 802 1591 14390095738978436232477,
  .part 277 887 1472 11985173453008312191457,
  .part 279 922 1380 40984237198492148625066,
  .part 279 887 1471 10354627069563730392623,
  .part 279 785 1626 29084417613203474284999
]

private def certR5Chunk8 : List DualEntry := [
  .part 280 812 1570 51381541201915697943384,
  .part 281 1030 1261 51381541201915697943384,
  .part 281 1009 1282 52405412239843003817133,
  .part 281 966 1334 51381541201915697943384,
  .part 282 887 1470 29041740679343655359304,
  .part 282 774 1645 51381541201915697943384,
  .part 283 953 1338 14955323696321643624652,
  .part 283 927 1364 14086416983022011734652,
  .part 283 921 1379 51381541201915697943384,
  .part 284 1049 1250 12163852287354099635805,
  .part 284 1013 1277 6311973099675681979453,
  .part 284 1010 1280 606124045357750836665,
  .part 285 1034 1255 29041740679343655359304,
  .part 285 1029 1260 51381541201915697943384,
  .part 291 575 1888 51381541201915697943384,
  .part 293 549 1914 28783360572173406273204,
  .part 293 574 1884 6960320263941861861324,
  .part 294 558 1901 20929087473284476404451,
  .part 295 563 1893 51381541201915697943384,
  .part 302 463 1916 14079388745623047296675,
  .part 303 464 1914 22598180629742291670180,
  .part 304 465 1912 51381541201915697943384,
  .part 304 473 1901 9969093058057267745961,
  .part 304 462 1915 16978117527153221564593,
  .part 305 714 1589 51381541201915697943384,
  .part 307 504 1811 15637860365800429808856,
  .part 307 466 1854 29041740679343655359304,
  .part 308 503 1808 3444865359631904261172,
  .part 309 474 1834 14776423094685136841855,
  .part 309 488 1818 51381541201915697943384,
  .part 310 463 1846 24239956344458155480405,
  .part 311 479 1824 2789399491934248752331,
  .part 311 464 1844 19440599792713726097236,
  .part 312 546 1719 8938380363109937138528,
  .part 313 410 1941 10171834145829006787701,
  .part 314 532 1725 11492467708408243192984,
  .part 317 410 1922 12935526094998764576972,
  .part 318 522 1725 24251213127707024941544,
  .part 318 442 1845 33832268230980285777064,
  .part 318 438 1851 22339800522572042584080,
  .part 319 525 1719 42443160838805760804856,
  .part 321 606 1611 51381541201915697943384,
  .part 322 438 1834 29041740679343655359304,
  .part 323 416 1894 35743680836115268134528,
  .part 325 525 1699 8938380363109937138528,
  .part 325 542 1670 51381541201915697943384,
  .part 325 521 1705 20103360316233718220776,
  .part 326 564 1643 51381541201915697943384,
  .part 327 476 1770 51381541201915697943384,
  .part 328 417 1883 13438418205329511974405,
  .part 328 416 1884 15637860365800429808856,
  .part 330 477 1765 37980121042453592497832,
  .part 330 546 1654 42443160838805760804856,
  .part 331 410 1888 24824124185842961570907,
  .part 332 417 1879 29910877495171841911670,
  .part 332 473 1767 28172603863515468806938,
  .part 333 474 1765 13401420159462105445552,
  .part 333 517 1699 8938380363109937138528,
  .part 334 465 1773 6703141530693468010073,
  .part 335 442 1809 46591013650279067525624,
  .part 336 414 1878 51381541201915697943384,
  .part 336 474 1762 29041740679343655359304,
  .part 337 462 1773 34403423674762476378791,
  .part 338 417 1876 8032245501414344057309,
  .part 339 561 1631 22297123588712223658385,
  .part 339 521 1685 20831034073653443435571,
  .part 340 524 1681 51381541201915697943384,
  .part 345 371 1888 4928939114006555989024,
  .part 345 354 1907 21495997771625306487117,
  .part 348 343 1915 9691703393124025906663,
  .part 349 342 1915 51381541201915697943384,
  .part 354 339 1854 22339800522572042584080,
  .part 357 542 1515 37477364605759515475041,
  .part 357 360 1822 21374068947383903415564,
  .part 358 294 1937 35510888657664138432205,
  .part 358 290 1941 41209707056086691155683,
  .part 359 621 1407 44679601045144085168160,
  .part 365 325 1834 7563377427886905742225,
  .part 385 527 1470 22339800522572042584080,
  .part 385 545 1436 51381541201915697943384,
  .part 385 548 1435 32880199363798320765377,
  .part 386 481 1528 51381541201915697943384,
  .part 386 371 1728 20527731606888171955370,
  .part 388 349 1725 15637860365800429808856,
  .part 388 504 1475 13403880313543225550448,
  .part 390 459 1518 8356368738038710501183,
  .part 390 334 1738 42274389597998190498212,
  .part 391 465 1508 26531400220538804082306,
  .part 391 360 1698 14205575855531100559001,
  .part 391 345 1718 9703648349196758031773,
  .part 392 358 1699 30026049399857356062498,
  .part 392 346 1716 5643618744441370925763,
  .part 393 360 1696 67183437600916391912203,
  .part 393 473 1495 13239844280342961390485,
  .part 401 325 1708 3957170045932320044312,
  .part 401 375 1644 49171814964903154438172,
  .part 425 557 1324 13904176596156182468343,
  .part 429 346 1617 16696181778130671658317,
  .part 430 384 1575 12648097129448016677417,
  .part 435 346 1601 51381541201915697943384,
  .part 435 359 1588 23095687174302645485910,
  .part 450 325 1617 22039459226947023333439,
  .part 450 528 1324 51381541201915697943384,
  .part 450 503 1349 7002281452396632025865,
  .part 456 359 1567 28285854027613052457474,
  .part 471 325 1586 17821534501149448823408,
  .part 516 714 1034 22339800522572042584080,
  .part 519 558 1168 19345380199528495621956,
  .part 520 538 1196 29041740679343655359304,
  .part 520 686 1041 51381541201915697943384,
  .part 521 538 1195 3557464549916757676279,
  .part 522 537 1195 16863785477478856453452,
  .part 526 517 1198 29041740679343655359304,
  .part 528 517 1195 9734243574711090541636,
  .part 531 643 1036 28031821113023080694255,
  .part 532 543 1133 51381541201915697943384,
  .part 533 549 1123 22598180629742291670180,
  .part 534 547 1124 16863785477478856453452,
  .part 534 548 1123 5255324492506086181582,
  .part 534 527 1158 22339800522572042584080,
  .part 538 559 1104 30372046023986386641389,
  .part 539 526 1149 47678855034407174228584,
  .part 541 623 1037 13266968426556970583451,
  .part 542 631 1032 12339322356906641086317,
  .part 543 621 1036 6701940156771612775224,
  .part 543 556 1101 38735641005077694991756,
  .part 544 537 1124 34517755724436841489932,
  .part 546 543 1111 11107073529102725916977,
  .part 547 521 1146 10447146812028536287037,
  .part 548 522 1145 27130328074208673001840,
  .part 548 517 1155 3667176584751014903916,
  .part 550 604 1049 39217688914561598307579,
  .part 552 713 951 51381541201915697943384,
  .part 553 504 1145 18574464579767558591923,
  .part 553 503 1146 40934394389887161656347,
  .part 554 474 1171 7350234001810501869470,
  .part 555 459 1188 13983431784533332082897,
  .part 555 694 953 51381541201915697943384,
  .part 556 459 1186 29041740679343655359304,
  .part 556 491 1147 51381541201915697943384,
  .part 557 479 1158 29041740679343655359304,
  .part 565 479 1122 7346610701723688438138,
  .part 565 480 1121 18146999450683425851005,
  .part 566 643 956 16620524605677029156821,
  .part 572 466 1117 22339800522572042584080,
  .part 592 556 992 12645900196838002951628,
  .part 594 463 1080 13062196111834495166304,
  .part 594 504 1039 13362803274886657213640,
  .part 671 714 845 29041740679343655359304,
  .part 671 713 846 51381541201915697943384,
  .part 672 343 1201 41689837808791672036721,
  .part 672 384 1155 38733444072467681265967,
  .part 674 339 1191 6701940156771612775224,
  .part 676 345 1178 41677892852718939911611,
  .part 676 339 1186 22339800522572042584080,
  .part 677 354 1165 29041740679343655359304,
  .part 678 357 1159 51381541201915697943384,
  .part 678 353 1165 22339800522572042584080,
  .part 679 374 1130 51381541201915697943384,
  .part 686 322 1171 10468571166828089124333,
  .part 692 346 1117 29041740679343655359304,
  .part 708 358 1080 3599344031699685935281,
  .part 708 563 875 25756934314120218581669,
  .part 710 561 868 29084417613203474284999,
  .part 756 548 823 13246017345611290996425,
  .part 794 354 993 843802750946736096963,
  .part 795 477 866 13401420159462105445552,
  .part 796 358 984 17756147770358655945605,
  .part 819 441 877 51381541201915697943384,
  .part 825 444 858 41780400315285768681316,
  .part 840 444 843 9601140886629929262068,
  .part 840 349 938 19440599792713726097236,
  .part 876 493 791 34137246089731881519623,
  .part 881 261 1061 51381541201915697943384,
  .part 881 479 795 12203790328914105393611,
  .part 896 297 962 51381541201915697943384
]

def certR5Entries : List DualEntry :=
  certR5Chunk0 ++ certR5Chunk1 ++ certR5Chunk2 ++ certR5Chunk3 ++ certR5Chunk4 ++ certR5Chunk5 ++ certR5Chunk6 ++ certR5Chunk7 ++ certR5Chunk8

set_option maxRecDepth 20000 in
theorem certR5_ok : checkDualCert 5 10 11 certR5D certR5Num certR5Den certR5Entries = true := by
  decide +kernel

end Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1.H1 := by
  have hks : KS52Support.KSHyp 5 2 :=
    Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.ks_s2_of_dual_cert
      (r := 5) (dL := 10) (dM := 11)
      (D := Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5D)
      (num_c := Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5Num)
      (den_c := Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5Den)
      (by decide) (by decide) (by decide)
      (by
        unfold KS52Support.starCard
          Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5Num
          Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5Den
        decide)
      Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5Entries
      Erdos1020.Neon.Track93_CausalJuntaKernelAndLeanKS45.Lean.certR5_ok
  intro F hFr hFsh hFM
  have hres := hks (by omega) F hFr hFsh hFM
  simpa [KS52Support.starCard] using hres
