import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

/- References:
- Certificate checker adapted from the sibling H2 proof (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2.lean
- Parent reduction and exact H1 statement (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.lean
- Fermat little theorem (Pierre de Fermat, 1640), via Mathlib ZMod.pow_card_sub_one_eq_one, https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/Basic.html#ZMod.pow_card_sub_one_eq_one
- Kernel-friendly Nat.gcd primorial and 8-bit modular exponentiation pattern adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H4.lean
-/

/-! Fast pruned verified certificate checker with greedy cost reconstruction for the 17 → 19 branch. -/

namespace Erdos1052Cert

open Finset

private def primList : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

private def PRIM : ℕ :=
  62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445

private def P100 : ℕ :=
  1267650600228229401496703205376

private def BOUND72 : ℕ :=
  4722366482869645213696

private def MGREEDY : ℕ :=
  18446744073709551616

private def M2GREEDY : ℕ :=
  36893488147419103232

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 m
  | Nat.succ f, b, e =>
    cond (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (powMod m f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m)

private def isComp (q : ℕ) : Bool :=
  cond (Nat.blt 1 q)
    (or (and (Nat.blt 499 q) (not (Nat.beq (Nat.gcd q PRIM) 1)))
      (and (Nat.blt q BOUND72)
        (or (and (Nat.blt 2 q) (not (Nat.beq (powMod q 9 2 (Nat.sub q 1)) 1)))
          (and (Nat.blt 3 q) (not (Nat.beq (powMod q 9 3 (Nat.sub q 1)) 1))))))
    true

private def eFor (z : ℕ) : ℕ :=
  cond (Nat.ble z 127) 7
    (cond (Nat.ble z 8191) 13
      (cond (Nat.ble z 131071) 17
        (cond (Nat.ble z 524287) 19
          (cond (Nat.ble z 2147483647) 31 61))))

private def eDen (z : ℕ) : ℕ :=
  cond (Nat.ble z 127) 378
    (cond (Nat.ble z 8191) 24570
      (cond (Nat.ble z 131071) 393210
        (cond (Nat.ble z 524287) 1572858
          (cond (Nat.ble z 2147483647) 6442450938 6917529027641081850))))

private def isExcluded (y : ℕ) : Bool :=
  or (Nat.beq y 23) (or (Nat.beq y 137) (Nat.beq y 547))

private def checkChargeLoop (z H M2 s : ℕ) : ℕ → ℕ → Bool
  | 0, v => Nat.blt H (Nat.sub v 1)
  | Nat.succ fuel, v =>
    let q := Nat.sub v 1
    cond (Nat.blt H q) true
      (cond (Nat.blt q z)
        (cond (Nat.blt (Nat.sub (Nat.mul 256 v) 1) z)
          (checkChargeLoop z H M2 s fuel (Nat.mul 256 v))
          (checkChargeLoop z H M2 s fuel (Nat.mul 2 v)))
        (cond (Nat.ble M2 (Nat.mul s (Nat.sub q 1)))
          true
          (and (isComp q) (checkChargeLoop z H M2 s fuel (Nat.mul 2 v)))))

private def checkChargesRec (z H M2 : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], [], p, s =>
    cond (Nat.blt 1 p) (checkChargeLoop z H M2 s 72 (Nat.mul 2 p)) true
  | f :: xs, cf :: a, p, s =>
    and (checkChargesRec z H M2 xs a p s)
      (let fp := Nat.mul f p
       cond (Nat.blt H (Nat.sub (Nat.mul 2 fp) 1)) true
         (checkChargesRec z H M2 xs a fp (Nat.add cf s)))
  | _, _, _, _ => false

private def checkCongRec (lo hi : ℕ) : List ℕ → ℕ → Bool
  | [], p =>
    let q := Nat.sub (Nat.mul 6 p) 1
    or (Nat.blt q lo) (or (Nat.blt hi q) (or (not (Nat.beq (Nat.mod q 2097152) 1)) (isComp q)))
  | f :: xs, p =>
    and (checkCongRec lo hi xs p)
      (let fp := Nat.mul f p
       cond (Nat.blt hi (Nat.sub (Nat.mul 6 fp) 1)) true
         (checkCongRec lo hi xs fp))

private def checkCong (b z H : ℕ) (xs : List ℕ) : Bool :=
  let hi := max (Nat.sub z 1) H
  let lo := min (Nat.add b 1) z
  cond (and (Nat.blt hi 2097152) (Nat.blt 1 lo)) true
    (checkCongRec lo hi xs 1)

private def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => Nat.mul x (listProd xs)

private def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (listSum xs)

private def checkFloor (M2 H1 : ℕ) : List ℕ → Bool
  | [] => true
  | cf :: a => and (Nat.ble M2 (Nat.mul cf H1)) (checkFloor M2 H1 a)

private def checkNode (b D : ℕ) (xs : List ℕ) (z H M : ℕ) (a : List ℕ) : Bool :=
  let K2 := Nat.mul 6 (listProd xs)
  let M2 := Nat.mul 2 M
  let H1 := Nat.sub H 1
  let E := eDen z
  let cap := max 2097153 (min H (Nat.sub (Nat.mul 6 z) 1))
  let sx := listSum a
  let A := Nat.sub K2 D
  let lhs := Nat.add
    (Nat.mul (Nat.add (Nat.mul (Nat.mul E M) K2)
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 8 cap) M) K2)
        (Nat.mul (Nat.mul (Nat.mul sx cap) E) K2))) P100)
    (Nat.mul (Nat.mul (Nat.mul cap E) M) K2)
  let rhs := Nat.mul (Nat.mul (Nat.mul (Nat.mul A cap) E) M) P100
  and (Nat.ble 44 z)
  (and (Nat.blt z BOUND72)
  (and (Nat.ble 2 H)
  (and (Nat.blt 0 M)
  (and (Nat.beq xs.length a.length)
  (and (Nat.blt D K2)
  (and (checkFloor M2 H1 a)
  (and (Nat.blt lhs rhs)
  (and (checkCong b z H xs)
    (checkChargesRec z H M2 xs a 1 0)))))))))

private def genChildrenLoop (b z : ℕ) (vs : List ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | 0, _, _, acc => acc
  | Nat.succ fuel, D2, v, acc =>
    let y := Nat.sub v 1
    cond (Nat.ble z y) acc
      (cond (Nat.ble (Nat.sub (Nat.mul 256 v) 1) b)
        (genChildrenLoop b z vs fuel (Nat.mul 256 D2) (Nat.mul 256 v) acc)
        (let acc' :=
          cond (and (Nat.blt b y) (and (not (isExcluded y)) (not (isComp y))))
            ((y, D2, y :: vs) :: acc)
            acc
         genChildrenLoop b z vs fuel (Nat.mul 2 D2) (Nat.mul 2 v) acc'))

private def genChildrenRec (b D z : ℕ) : List ℕ → ℕ → List ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | [], p, vs, acc =>
    genChildrenLoop b z vs 72 (Nat.mul 2 D) (Nat.mul 2 p) acc
  | f :: xs, p, vs, acc =>
    let acc1 := genChildrenRec b D z xs p (f :: vs) acc
    let fp := Nat.mul f p
    cond (Nat.ble z (Nat.sub (Nat.mul 2 fp) 1)) acc1
      (genChildrenRec b D z xs fp vs acc1)

private def genChildren (b D : ℕ) (xs : List ℕ) (z : ℕ) : List (ℕ × ℕ × List ℕ) :=
  genChildrenRec b D z xs 1 [] []

-- Unverified greedy cost reconstructor (checked by checkNode!)
private def sumMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, m =>
    cond (Nat.beq (Nat.mod m 2) 1)
      (Nat.add x (sumMask xs (Nat.div m 2)))
      (sumMask xs (Nat.div m 2))

private def addAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, d, x :: xs => Nat.add x d :: xs
  | Nat.succ i, d, x :: xs => x :: addAt i d xs

private def greedyLoop (z H mask lastIdx : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | Nat.succ fuel, v, a =>
    let q := Nat.sub v 1
    cond (Nat.blt H q) a
      (cond (Nat.blt q z)
        (cond (Nat.blt (Nat.sub (Nat.mul 256 v) 1) z)
          (greedyLoop z H mask lastIdx fuel (Nat.mul 256 v) a)
          (greedyLoop z H mask lastIdx fuel (Nat.mul 2 v) a))
        (let s := sumMask a mask
         let q1 := Nat.sub q 1
         cond (Nat.ble M2GREEDY (Nat.mul s q1)) a
           (cond (isComp q)
             (greedyLoop z H mask lastIdx fuel (Nat.mul 2 v) a)
             (let need := Nat.div (Nat.sub (Nat.add M2GREEDY q1) 1) q1
              addAt lastIdx (Nat.sub need s) a))))

private def greedyRec (z H : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], _, _, p, mask, lastIdx, a =>
    cond (Nat.blt 1 p) (greedyLoop z H mask lastIdx 72 (Nat.mul 2 p) a) a
  | f :: xs, idx, bit, p, mask, lastIdx, a =>
    let a1 := greedyRec z H xs (Nat.add idx 1) (Nat.mul 2 bit) p mask lastIdx a
    let fp := Nat.mul f p
    cond (Nat.blt H (Nat.sub (Nat.mul 2 fp) 1)) a1
      (greedyRec z H xs (Nat.add idx 1) (Nat.mul 2 bit) fp (Nat.add mask bit) idx a1)

private def constList (val : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: xs => val :: constList val xs

private def greedyA (xs : List ℕ) (z H : ℕ) : List ℕ :=
  let H1 := Nat.sub H 1
  let lo := Nat.div (Nat.sub (Nat.add M2GREEDY H1) 1) H1
  greedyRec z H xs 0 1 1 0 0 (constList lo xs)

private inductive Valid : ℕ → ℕ → ℕ → List ℕ → Prop
  | base {l b D xs} : 6 * xs.prod ≤ D → Valid (l + 1) b D xs
  | step {l b D xs z H M a}
      (hok : checkNode b D xs z H M a = true)
      (hch : ∀ s ∈ genChildren b D xs z, Valid l s.1 s.2.1 s.2.2) :
      Valid (l + 1) b D xs

private abbrev State := ℕ × ℕ × ℕ × List ℕ

private inductive Cert : Type
  | base : Cert
  | cut (idx : ℕ) : Cert
  | uleaf (z m : ℕ) : Cert
  | gleaf (z m : ℕ) : Cert
  | leaf (z H bits : ℕ) (ds : List ℕ) : Cert
  | unode (z m : ℕ) (ch : List Cert) : Cert
  | gnode (z m : ℕ) (ch : List Cert) : Cert
  | node (z H bits : ℕ) (ds : List ℕ) (ch : List Cert) : Cert

private def addFloor (lo : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => Nat.add lo d :: addFloor lo ds

private def mkCosts (H bits : ℕ) (ds : List ℕ) : ℕ × List ℕ :=
  let M := Nat.pow 2 bits
  let lo := Nat.div (Nat.sub (Nat.add (Nat.mul 2 M) H) 2) (Nat.sub H 1)
  (M, addFloor lo ds)

private def eqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => and (Nat.beq x y) (eqList xs ys)
  | _, _ => false

private def eqState (l b D : ℕ) (xs : List ℕ) (s : State) : Bool :=
  and (Nat.beq l s.1) (and (Nat.beq b s.2.1) (and (Nat.beq D s.2.2.1) (eqList xs s.2.2.2)))

private def getState : List State → ℕ → Option State
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: ss, Nat.succ i => getState ss i

mutual
private def checkTree (cuts : List State) (l b D : ℕ) (xs : List ℕ) : Cert → Bool
  | Cert.cut idx =>
    match getState cuts idx with
    | none => false
    | some s => eqState l b D xs s
  | Cert.base =>
    match l with
    | 0 => false
    | Nat.succ _ => Nat.ble (Nat.mul 6 (listProd xs)) D
  | Cert.uleaf z m =>
    match l with
    | 0 => false
    | Nat.succ _ =>
      let H := Nat.mul z m
      and (checkNode b D xs z H (Nat.sub H 1) (constList 2 xs))
        (match genChildren b D xs z with | [] => true | _ => false)
  | Cert.gleaf z m =>
    match l with
    | 0 => false
    | Nat.succ _ =>
      let H := Nat.mul z m
      and (checkNode b D xs z H MGREEDY (greedyA xs z H))
        (match genChildren b D xs z with | [] => true | _ => false)
  | Cert.leaf z H bits ds =>
    match l with
    | 0 => false
    | Nat.succ _ =>
      let p := mkCosts H bits ds
      and (checkNode b D xs z H p.1 p.2)
        (match genChildren b D xs z with | [] => true | _ => false)
  | Cert.unode z m ch =>
    match l with
    | 0 => false
    | Nat.succ l' =>
      let H := Nat.mul z m
      and (checkNode b D xs z H (Nat.sub H 1) (constList 2 xs))
        (checkList cuts l' (genChildren b D xs z) ch)
  | Cert.gnode z m ch =>
    match l with
    | 0 => false
    | Nat.succ l' =>
      let H := Nat.mul z m
      and (checkNode b D xs z H MGREEDY (greedyA xs z H))
        (checkList cuts l' (genChildren b D xs z) ch)
  | Cert.node z H bits ds ch =>
    match l with
    | 0 => false
    | Nat.succ l' =>
      let p := mkCosts H bits ds
      and (checkNode b D xs z H p.1 p.2)
        (checkList cuts l' (genChildren b D xs z) ch)

private def checkList (cuts : List State) (l : ℕ) : List (ℕ × ℕ × List ℕ) → List Cert → Bool
  | [], [] => true
  | (b, D, xs) :: ss, c :: cs => and (checkTree cuts l b D xs c) (checkList cuts l ss cs)
  | _, _ => false
end

-- ==================== BRIDGE LEMMAS ====================

@[local simp] private lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
@[local simp] private lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
@[local simp] private lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
@[local simp] private lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
@[local simp] private lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
@[local simp] private lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
@[local simp] private lemma nbeq_t (a b : ℕ) : (Nat.beq a b = true) ↔ a = b := Iff.of_eq Nat.beq_eq
@[local simp] private lemma nbeq_f (a b : ℕ) : (Nat.beq a b = false) ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
@[local simp] private lemma nble_t (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Iff.of_eq Nat.ble_eq
@[local simp] private lemma nble_f (a b : ℕ) : (Nat.ble a b = false) ↔ ¬ a ≤ b := by
  rw [← Bool.not_eq_true, Nat.ble_eq]
@[local simp] private lemma nblt_t (a b : ℕ) : (Nat.blt a b = true) ↔ a < b := Iff.of_eq Nat.blt_eq
@[local simp] private lemma nblt_f (a b : ℕ) : (Nat.blt a b = false) ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

private lemma listProd_eq (xs : List ℕ) : listProd xs = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listProd, ih]

private lemma listSum_eq (xs : List ℕ) : listSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private lemma checkFloor_sound {M2 H1 : ℕ} {a : List ℕ} (h : checkFloor M2 H1 a = true) :
    ∀ cf ∈ a, M2 ≤ cf * H1 := by
  induction a with
  | nil => intro _ hc; cases hc
  | cons c cs ih =>
    simp only [checkFloor, Bool.and_eq_true, nble_t, nmul] at h
    intro cf hcf
    rcases List.mem_cons.mp hcf with rfl | hcf'
    · exact h.1
    · exact ih h.2 cf hcf'

private lemma eqList_sound {xs ys : List ℕ} (h : eqList xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqList] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqList] at h
    | cons y ys =>
      simp only [eqList, Bool.and_eq_true, nbeq_t] at h
      rw [h.1, ih h.2]

private lemma getState_mem {cuts : List State} {idx : ℕ} {s : State}
    (h : getState cuts idx = some s) : s ∈ cuts := by
  induction cuts generalizing idx with
  | nil => simp [getState] at h
  | cons c cs ih =>
    cases idx with
    | zero => simp [getState] at h; subst h; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih h)

private theorem checkTree_sound {cuts : List State}
    (hcuts : ∀ s ∈ cuts, Valid s.1 s.2.1 s.2.2.1 s.2.2.2) :
    ∀ (c : Cert) (l b D : ℕ) (xs : List ℕ),
      checkTree cuts l b D xs c = true → Valid l b D xs := by
  intro c
  refine Cert.rec
    (motive_1 := fun c => ∀ l b D xs, checkTree cuts l b D xs c = true → Valid l b D xs)
    (motive_2 := fun cs => ∀ l ss, checkList cuts l ss cs = true → ∀ s ∈ ss, Valid l s.1 s.2.1 s.2.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, nble_t, nmul, listProd_eq] at h
      exact Valid.base h
  · intro idx l b D xs h
    simp only [checkTree] at h
    cases hg : getState cuts idx with
    | none => simp [hg] at h
    | some s =>
      rcases s with ⟨sl, sb, sD, sxs⟩
      simp only [hg, eqState, Bool.and_eq_true, nbeq_t] at h
      obtain ⟨rfl, rfl, rfl, hxs⟩ := h
      have hxs' := eqList_sound hxs
      subst hxs'
      exact hcuts _ (getState_mem hg)
  · intro z m l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      refine Valid.step h.1 ?_
      cases hgc : genChildren b D xs z with
      | nil => intro s hs; simp at hs
      | cons _ _ => simp [hgc] at h
  · intro z m l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      refine Valid.step h.1 ?_
      cases hgc : genChildren b D xs z with
      | nil => intro s hs; simp at hs
      | cons _ _ => simp [hgc] at h
  · intro z H bits ds l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      refine Valid.step h.1 ?_
      cases hgc : genChildren b D xs z with
      | nil => intro s hs; simp at hs
      | cons _ _ => simp [hgc] at h
  · intro z m ch ih l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      exact Valid.step h.1 (ih l' _ h.2)
  · intro z m ch ih l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      exact Valid.step h.1 (ih l' _ h.2)
  · intro z H bits ds ch ih l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      exact Valid.step h.1 (ih l' _ h.2)
  · intro l ss h s hs
    cases ss with
    | nil => simp at hs
    | cons _ _ => simp [checkList] at h
  · intro c cs ihc ihcs l ss h s hs
    cases ss with
    | nil => simp [checkList] at h
    | cons s0 ss' =>
      rcases s0 with ⟨b0, D0, xs0⟩
      simp only [checkList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ihc l b0 D0 xs0 h.1
      · exact ihcs l ss' h.2 s hs'

private lemma prim_eq : PRIM = primList.prod := by decide +kernel

private lemma primList_bounds : ∀ p ∈ primList, 0 < p ∧ p ≤ 499 := by decide

private lemma dvd_list_prod_prime {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ p ∈ L, q ∣ p
  | [], h => by simp at h; exact absurd h hq.ne_one
  | a :: L, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hL
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨p, hp, hqp⟩ := dvd_list_prod_prime hq hL
      exact ⟨p, List.mem_cons_of_mem _ hp, hqp⟩

private lemma not_prime_of_gcd_prim {q : ℕ} (hq : 499 < q) (hg : Nat.gcd q PRIM ≠ 1) :
    ¬ q.Prime := by
  intro hp
  have hdvd : Nat.gcd q PRIM ∣ q := Nat.gcd_dvd_left q PRIM
  have heq : Nat.gcd q PRIM = q := ((Nat.dvd_prime hp).mp hdvd).resolve_left hg
  have hqp : q ∣ primList.prod := by
    rw [← prim_eq, ← heq]
    exact Nat.gcd_dvd_right q PRIM
  obtain ⟨p, hpL, hqdiv⟩ := dvd_list_prod_prime hp hqp
  obtain ⟨hppos, hple⟩ := primList_bounds p hpL
  have hqle : q ≤ p := Nat.le_of_dvd hppos hqdiv
  omega

private lemma powMod_eq (m f b e : ℕ) (he : e < 256 ^ f) :
    powMod m f b e = b ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powMod]
  | succ f ih =>
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : Nat.beq e 0 = false := (nbeq_f e 0).mpr he0
      rw [hbeq, cond_false]
      simp only [ndiv, nmod, nmul, npow]
      have hdiv : e / 256 < 256 ^ f := by
        rw [pow_succ'] at he
        exact Nat.div_lt_of_lt_mul he
      rw [ih (e / 256) hdiv]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
      congr 2
      omega

private lemma pow_mod_prime {q a : ℕ} (hq : q.Prime) (ha : a < q) (ha0 : a ≠ 0) :
    a ^ (q - 1) % q = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (a : ZMod q) ≠ 0 := by
    intro e
    have he : (a : ZMod q) = (↑(0 : ℕ) : ZMod q) := by simpa using e
    have hmod := (ZMod.natCast_eq_natCast_iff a 0 q).mp he
    change a % q = 0 % q at hmod
    exact ha0 (by simpa [Nat.mod_eq_of_lt ha] using hmod)
  have h := ZMod.pow_card_sub_one_eq_one hn
  have he : ((↑(a ^ (q - 1)) : ZMod q)) = (↑(1 : ℕ) : ZMod q) := by simpa using h
  have hh := (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 q).mp he
  change a ^ (q - 1) % q = 1 % q at hh
  simpa [Nat.mod_eq_of_lt hq.one_lt] using hh

private lemma bound72_eq : BOUND72 = 256 ^ 9 := by decide +kernel
private lemma bound72_pow2 : BOUND72 = 2 ^ 72 := by decide +kernel
private lemma p100_eq : P100 = 2 ^ 100 := by decide +kernel

private lemma not_prime_of_isComp {q : ℕ} (h : isComp q = true) : ¬ q.Prime := by
  unfold isComp at h
  by_cases h1 : 1 < q
  · rw [(nblt_t 1 q).mpr h1, cond_true] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      nblt_t, nbeq_f, nsub] at h
    rcases h with ⟨h499, hgcd⟩ | ⟨hqb, hpow⟩
    · exact not_prime_of_gcd_prim h499 hgcd
    · intro hp
      have hq1 : q - 1 < 256 ^ 9 := by rw [← bound72_eq]; omega
      rcases hpow with ⟨h2, hne⟩ | ⟨h3, hne⟩
      · rw [powMod_eq q 9 2 (q - 1) hq1] at hne
        exact hne (pow_mod_prime hp h2 (by decide))
      · rw [powMod_eq q 9 3 (q - 1) hq1] at hne
        exact hne (pow_mod_prime hp h3 (by decide))
  · intro hp
    exact h1 hp.one_lt

private def factor (k : ℕ) : ℕ :=
  if k % 2 == 0 then 3 else if k % 3 == 0 then 7 else if k % 5 == 0 then 31
  else if k % 7 == 0 then 127 else if k % 11 == 0 && 11 < k then 2047
  else if k == 11 then 23 else if k == 23 then 47 else if k == 29 then 233
  else if k == 37 then 223 else if k == 41 then 13367 else if k == 43 then 431
  else if k == 47 then 2351 else if k == 53 then 6361 else if k == 59 then 179951
  else 1

private lemma mersenne_table (k : Fin 61) :
    let q := 2 ^ k.val - 1
    q < 44 ∨ k.val ∈ ([7, 13, 17, 19, 31] : List ℕ) ∨
      (1 < factor k.val ∧ factor k.val < q ∧ factor k.val ∣ q) := by
  revert k
  decide +kernel

private lemma eFor_le_61 (z : ℕ) : eFor z ≤ 61 := by
  unfold eFor
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp

private lemma two_le_eFor (z : ℕ) : 2 ≤ eFor z := by
  unfold eFor
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp

private lemma eDen_eq (z : ℕ) : (eDen z : ℚ) = 3 * ((2 : ℚ) ^ (eFor z) - 2) := by
  unfold eDen eFor
  cases Nat.ble z 127 <;> simp <;> try norm_num
  cases Nat.ble z 8191 <;> simp <;> try norm_num
  cases Nat.ble z 131071 <;> simp <;> try norm_num
  cases Nat.ble z 524287 <;> simp <;> try norm_num
  cases Nat.ble z 2147483647 <;> simp <;> norm_num

private lemma eDen_pos (z : ℕ) : 0 < eDen z := by
  unfold eDen
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp

private lemma eFor_sound {z : ℕ} (hz : 44 ≤ z) (k : Fin (eFor z)) :
    let q := 2 ^ k.val - 1
    q < z ∨ ¬ q.Prime := by
  have h61 := eFor_le_61 z
  have hk := k.isLt
  change 2 ^ k.val - 1 < z ∨ ¬ Nat.Prime (2 ^ k.val - 1)
  rcases mersenne_table ⟨k.val, by omega⟩ with h | h | ⟨ha, hb, hd⟩
  · exact Or.inl (lt_of_lt_of_le h hz)
  · change k.val ∈ ([7, 13, 17, 19, 31] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk ⊢
      have := (nble_f z 127).mp c1; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      have := (nble_f z 8191).mp c2; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      have := (nble_f z 131071).mp c3; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      have := (nble_f z 524287).mp c4; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      cases c5 : Nat.ble z 2147483647 <;> simp [c5] at hk
      have := (nble_f z 2147483647).mp c5; omega
  · right
    intro hp
    have ht := (Nat.dvd_prime hp).mp hd
    change 1 < factor k.val at ha
    change factor k.val < 2 ^ k.val - 1 at hb
    change factor k.val = 1 ∨ factor k.val = 2 ^ k.val - 1 at ht
    omega

private def lookupNat (xs a : List ℕ) (f : ℕ) : ℕ :=
  ((xs.zip a).lookup f).getD 0

private lemma lookupNat_cons_eq (f cf : ℕ) (xs a : List ℕ) :
    lookupNat (f :: xs) (cf :: a) f = cf := by
  simp [lookupNat]

private lemma lookupNat_cons_ne {f g : ℕ} (hne : g ≠ f) (cf : ℕ) (xs a : List ℕ) :
    lookupNat (f :: xs) (cf :: a) g = lookupNat xs a g := by
  have hb : (g == f) = false := beq_false_of_ne hne
  simp [lookupNat, List.lookup, hb]

private lemma lookupNat_mem {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length)
    {f : ℕ} (hf : f ∈ xs) : lookupNat xs a f ∈ a := by
  induction xs generalizing a with
  | nil => simp at hf
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.nodup_cons] at hn
      rcases List.mem_cons.mp hf with rfl | hf'
      · rw [lookupNat_cons_eq]; exact List.mem_cons_self
      · have hne : f ≠ x := fun e => hn.1 (e ▸ hf')
        rw [lookupNat_cons_ne hne]
        exact List.mem_cons_of_mem _ (ih hn.2 (by simpa using hlen) hf')

private lemma sum_lookupNat_eq {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length) :
    (∑ f ∈ xs.toFinset, lookupNat xs a f) = a.sum := by
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.nodup_cons] at hn
      have hxnot : x ∉ xs.toFinset := by simpa using hn.1
      rw [List.toFinset_cons, Finset.sum_insert hxnot, lookupNat_cons_eq, List.sum_cons]
      congr 1
      have hcongr : ∑ f ∈ xs.toFinset, lookupNat (x :: xs) (c :: cs) f =
          ∑ f ∈ xs.toFinset, lookupNat xs cs f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : f ≠ x := fun e => hxnot (e ▸ hf)
        exact lookupNat_cons_ne hne c xs cs
      rw [hcongr]
      exact ih hn.2 (by simpa using hlen)

private lemma checkChargeLoop_sound {z H M2 s : ℕ} :
    ∀ {fuel v : ℕ}, 2 ≤ v → checkChargeLoop z H M2 s fuel v = true →
      ∀ j : ℕ, let q := 2 ^ j * v - 1
        z ≤ q → q ≤ H → q.Prime → M2 ≤ s * (q - 1)
  | 0, v, hv, hok, j => by
    intro q _ hqH _
    simp only [checkChargeLoop, nblt_t, nsub] at hok
    have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
    dsimp only [q] at hqH
    omega
  | Nat.succ fuel, v, hv, hok, j => by
    unfold checkChargeLoop at hok
    simp only [nsub, nmul] at hok
    by_cases hH : H < v - 1
    · intro q _ hqH _
      have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
      dsimp only [q] at hqH
      omega
    · rw [(nblt_f H (v - 1)).mpr hH, cond_false] at hok
      by_cases hz : v - 1 < z
      · rw [(nblt_t (v - 1) z).mpr hz, cond_true] at hok
        by_cases h256 : 256 * v - 1 < z
        · rw [(nblt_t (256 * v - 1) z).mpr h256, cond_true] at hok
          intro q hqz hqH hqp
          by_cases hj8 : j < 8
          · have hp8 : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
            have hle : 2 ^ j * v ≤ 128 * v := by
              have : 2 ^ 7 = 128 := by decide
              rw [this] at hp8
              exact Nat.mul_le_mul_right v hp8
            dsimp only [q] at hqz
            omega
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 256 * v) (by omega) hok j'
            have heq : 2 ^ (j' + 8) * v = 2 ^ j' * (256 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp
        · rw [(nblt_f (256 * v - 1) z).mpr h256, cond_false] at hok
          cases j with
          | zero =>
            intro q hqz _ _
            simp only [q, pow_zero, one_mul] at hqz
            omega
          | succ j' =>
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 2 * v) (by omega) hok j'
            intro q hqz hqH hqp
            have heq : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp
      · rw [(nblt_f (v - 1) z).mpr hz, cond_false] at hok
        by_cases hcut : M2 ≤ s * (v - 1 - 1)
        · intro q _ _ _
          have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
          have hsub : v - 1 - 1 ≤ q - 1 := by dsimp only [q]; omega
          exact hcut.trans (Nat.mul_le_mul_left s hsub)
        · rw [(nble_f M2 _).mpr hcut, cond_false, Bool.and_eq_true] at hok
          cases j with
          | zero =>
            intro q _ _ hqp
            simp only [q, pow_zero, one_mul] at hqp
            exact absurd hqp (not_prime_of_isComp hok.1)
          | succ j' =>
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 2 * v) (by omega) hok.2 j'
            intro q hqz hqH hqp
            have heq : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp

private lemma checkChargesRec_sound {z H M2 : ℕ} :
    ∀ {xs a : List ℕ} {p s : ℕ},
      xs.Nodup → xs.length = a.length → (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      checkChargesRec z H M2 xs a p s = true →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        let P := p * (∏ f ∈ U, f)
        let S := s + (∑ f ∈ U, lookupNat xs a f)
        1 < P →
        ∀ j : ℕ, let q := 2 ^ j * (2 * P) - 1
          z ≤ q → q ≤ H → q.Prime → M2 ≤ S * (q - 1)
  | [], [], p, s, _, _, _, hp, hok, U, hU => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro P S hP1 j q hqz hqH hqp
    have hP0 : P = p := by simp [P]
    have hS0 : S = s := by simp [S]
    have hq0 : q = 2 ^ j * (2 * p) - 1 := by simp [q, hP0]
    rw [hP0] at hP1
    rw [hq0] at hqz hqH hqp ⊢
    rw [hS0]
    unfold checkChargesRec at hok
    simp only [nmul] at hok
    rw [(nblt_t 1 p).mpr hP1, cond_true] at hok
    exact checkChargeLoop_sound (by omega) hok j hqz hqH hqp
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | f :: xs, cf :: a, p, s, hn, hlen, hgt, hp, hok, U, hU => by
    rw [List.nodup_cons] at hn
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hlen' : xs.length = a.length := by simpa using hlen
    unfold checkChargesRec at hok
    simp only [Bool.and_eq_true, nmul, nsub, nadd] at hok
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    have hsum_congr : ∑ g ∈ U.erase f, lookupNat (f :: xs) (cf :: a) g =
        ∑ g ∈ U.erase f, lookupNat xs a g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      exact lookupNat_cons_ne (Finset.mem_erase.mp hg).1 cf xs a
    by_cases hf : f ∈ U
    · intro P S hP1 j q hqz hqH hqp
      have hPeq : P = (f * p) * ∏ g ∈ U.erase f, g := by
        dsimp only [P]
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hSeq : S = (cf + s) + ∑ g ∈ U.erase f, lookupNat xs a g := by
        dsimp only [S]
        conv_lhs => rw [← Finset.insert_erase hf, Finset.sum_insert (by simp), lookupNat_cons_eq, hsum_congr]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      by_cases hprune : H < 2 * (f * p) - 1
      · have hle1 : f * p ≤ P := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        have hle2 : 2 * P ≤ 2 ^ j * (2 * P) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
        dsimp only [q] at hqH
        omega
      · have hok2 := hok.2
        rw [(nblt_f H (2 * (f * p) - 1)).mpr hprune, cond_false] at hok2
        have hfp_ge : 1 ≤ f * p := by nlinarith
        have hP1' : 1 < (f * p) * ∏ g ∈ U.erase f, g := hPeq ▸ hP1
        have hres := checkChargesRec_sound hn.2 hlen' hgt_xs hfp_ge hok2 hsub hP1' j
        simp only [← hPeq, ← hSeq] at hres
        exact hres hqz hqH hqp
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub hsum_congr
      intro P S hP1 j q hqz hqH hqp
      have hSeq : S = s + ∑ g ∈ U, lookupNat xs a g := by dsimp only [S]; rw [hsum_congr]
      have hres := checkChargesRec_sound hn.2 hlen' hgt_xs hp hok.1 hsub hP1 j
      rw [← hSeq] at hres
      exact hres hqz hqH hqp

private lemma checkCongRec_sound {lo hi : ℕ} :
    ∀ {xs : List ℕ} {p : ℕ},
      (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      checkCongRec lo hi xs p = true →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        let q := 6 * (p * (∏ f ∈ U, f)) - 1
        lo ≤ q → q ≤ hi → q % 2097152 = 1 → ¬ q.Prime
  | [], p, _, _, hok, U, hU => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro q hlo hhi hmod hqp
    dsimp only [q] at hlo hhi hmod hqp
    simp only [Finset.prod_empty, mul_one] at hlo hhi hmod hqp
    unfold checkCongRec at hok
    simp only [Bool.or_eq_true, nblt_t, Bool.not_eq_true', nbeq_f, nsub, nmul, nmod] at hok
    rcases hok with h1 | h2 | h3 | h4
    · omega
    · omega
    · exact h3 hmod
    · exact not_prime_of_isComp h4 hqp
  | f :: xs, p, hgt, hp, hok, U, hU => by
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    unfold checkCongRec at hok
    simp only [Bool.and_eq_true, nmul, nsub] at hok
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    by_cases hf : f ∈ U
    · intro q hlo hhi hmod hqp
      have hPeq : p * (∏ g ∈ U, g) = (f * p) * (∏ g ∈ U.erase f, g) := by
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      by_cases hprune : hi < 6 * (f * p) - 1
      · have hle : f * p ≤ p * (∏ g ∈ U, g) := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        dsimp only [q] at hhi
        omega
      · have hok2 := hok.2
        rw [(nblt_f hi (6 * (f * p) - 1)).mpr hprune, cond_false] at hok2
        have hfp_ge : 1 ≤ f * p := by nlinarith
        have hres := checkCongRec_sound hgt_xs hfp_ge hok2 hsub
        rw [← hPeq] at hres
        exact hres hlo hhi hmod hqp
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub
      exact checkCongRec_sound hgt_xs hp hok.1 hsub

private lemma mem_genChildrenLoop_of_mem {b z : ℕ} {vs : List ℕ} :
    ∀ {fuel D2 v : ℕ} {acc : List (ℕ × ℕ × List ℕ)} {x},
      x ∈ acc → x ∈ genChildrenLoop b z vs fuel D2 v acc
  | 0, _, _, _, _, hx => hx
  | Nat.succ fuel, D2, v, acc, x, hx => by
    unfold genChildrenLoop
    simp only [nsub, nmul]
    by_cases hzy : z ≤ v - 1
    · rw [(nble_t z (v - 1)).mpr hzy, cond_true]; exact hx
    · rw [(nble_f z (v - 1)).mpr hzy, cond_false]
      by_cases h256 : 256 * v - 1 ≤ b
      · rw [(nble_t (256 * v - 1) b).mpr h256, cond_true]
        exact mem_genChildrenLoop_of_mem hx
      · rw [(nble_f (256 * v - 1) b).mpr h256, cond_false]
        apply mem_genChildrenLoop_of_mem
        cases (Nat.blt b (v - 1) && (!isExcluded (v - 1) && !isComp (v - 1)))
        · simpa using hx
        · simpa using List.mem_cons_of_mem _ hx

private lemma genChildrenLoop_complete {b z : ℕ} {vs : List ℕ} :
    ∀ {fuel D2 v : ℕ} {acc : List (ℕ × ℕ × List ℕ)} {j : ℕ},
      j < fuel →
      let y := 2 ^ j * v - 1
      b < y → y < z → y.Prime → y ∉ ({23, 137, 547} : Finset ℕ) →
      (y, 2 ^ j * D2, y :: vs) ∈ genChildrenLoop b z vs fuel D2 v acc
  | 0, _, _, _, _, hj => by omega
  | Nat.succ fuel, D2, v, acc, j, hj => by
    intro y hby hyz hyp hyex
    have hnotz : ¬ z ≤ v - 1 := by
      have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
      dsimp only [y] at hyz
      omega
    unfold genChildrenLoop
    simp only [nsub, nmul]
    rw [(nble_f z (v - 1)).mpr hnotz, cond_false]
    by_cases h256 : 256 * v - 1 ≤ b
    · rw [(nble_t (256 * v - 1) b).mpr h256, cond_true]
      by_cases hj8 : j < 8
      · have hp8 : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hle : 2 ^ j * v ≤ 128 * v := by
          have : 2 ^ 7 = 128 := by decide
          rw [this] at hp8
          exact Nat.mul_le_mul_right v hp8
        dsimp only [y] at hby
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
        have heq1 : 2 ^ (j' + 8) * v = 2 ^ j' * (256 * v) := by ring
        have heq2 : 2 ^ (j' + 8) * D2 = 2 ^ j' * (256 * D2) := by ring
        rw [heq2]
        have hy' : y = 2 ^ j' * (256 * v) - 1 := by simp [y, heq1]
        rw [hy'] at hby hyz hyp hyex ⊢
        exact genChildrenLoop_complete (fuel := fuel) (by omega) hby hyz hyp hyex
    · rw [(nble_f (256 * v - 1) b).mpr h256, cond_false]
      cases j with
      | zero =>
        have hy_eq : y = v - 1 := by simp [y]
        have hcond1 : Nat.blt b (v - 1) = true := (nblt_t b (v - 1)).mpr (hy_eq ▸ hby)
        have hcond2 : isExcluded (v - 1) = false := by
          rw [← hy_eq]
          have hne : y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 := by
            simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hyex
          unfold isExcluded
          simp [hne.1, hne.2.1, hne.2.2]
        have hcond3 : isComp (v - 1) = false := by
          cases hc : isComp (v - 1) with
          | false => rfl
          | true => exact absurd (hy_eq ▸ hyp) (not_prime_of_isComp hc)
        apply mem_genChildrenLoop_of_mem
        rw [hcond1, hcond2, hcond3]
        simp only [Bool.not_false, Bool.and_self, cond_true, pow_zero, one_mul, ← hy_eq]
        exact List.mem_cons_self
      | succ j' =>
        have heq1 : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
        have heq2 : 2 ^ (j' + 1) * D2 = 2 ^ j' * (2 * D2) := by ring
        rw [heq2]
        have hy' : y = 2 ^ j' * (2 * v) - 1 := by simp [y, heq1]
        rw [hy'] at hby hyz hyp hyex ⊢
        exact genChildrenLoop_complete (fuel := fuel) (Nat.lt_of_succ_lt_succ hj) hby hyz hyp hyex

private lemma mem_genChildrenRec_of_mem {b D z : ℕ} :
    ∀ {xs : List ℕ} {p : ℕ} {vs : List ℕ} {acc : List (ℕ × ℕ × List ℕ)} {x},
      x ∈ acc → x ∈ genChildrenRec b D z xs p vs acc
  | [], _, _, _, _, hx => mem_genChildrenLoop_of_mem hx
  | f :: xs, p, vs, acc, x, hx => by
    unfold genChildrenRec
    simp only [nmul, nsub]
    have h1 := mem_genChildrenRec_of_mem (b := b) (D := D) (z := z) (xs := xs) (p := p) (vs := f :: vs) hx
    by_cases hpr : z ≤ 2 * (f * p) - 1
    · rw [(nble_t z (2 * (f * p) - 1)).mpr hpr, cond_true]; exact h1
    · rw [(nble_f z (2 * (f * p) - 1)).mpr hpr, cond_false]
      exact mem_genChildrenRec_of_mem (b := b) (D := D) (z := z) h1

private lemma genChildrenRec_complete {b D z : ℕ} (hz : z < BOUND72) :
    ∀ {xs : List ℕ} {p : ℕ} {vs : List ℕ} {acc : List (ℕ × ℕ × List ℕ)},
      xs.Nodup → vs.Nodup → (∀ x ∈ xs, x ∉ vs) → (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        ∀ {k : ℕ}, 1 ≤ k →
          let y := 2 ^ k * (p * (∏ f ∈ U, f)) - 1
          b < y → y < z → y.Prime → y ∉ ({23, 137, 547} : Finset ℕ) →
          ∃ vs', (y, D * 2 ^ k, y :: vs') ∈ genChildrenRec b D z xs p vs acc ∧
            vs'.toFinset = vs.toFinset ∪ (xs.toFinset \ U) ∧ vs'.Nodup
  | [], p, vs, acc, _, hnv, _, _, hp, U, hU, k, hk => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro y hby hyz hyp hyex
    have hy0 : y = 2 ^ k * p - 1 := by simp [y]
    rw [hy0] at hby hyz hyp hyex ⊢
    refine ⟨vs, ?_, by simp, hnv⟩
    unfold genChildrenRec
    simp only [nmul]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj72 : j < 72 := by
      by_contra hge
      have h72 : 72 ≤ j := by omega
      have hpow : 2 ^ 72 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h72
      have hbig : 2 ^ 72 ≤ 2 ^ (j + 1) * p - 1 := by
        have h1 : 2 ^ (j + 1) * p = 2 * (2 ^ j * p) := by ring
        rw [h1]
        have h2 : 2 ^ 72 ≤ 2 ^ j * p := hpow.trans (Nat.le_mul_of_pos_right _ hp)
        omega
      change 2 ^ (j + 1) * p - 1 < z at hyz
      rw [bound72_pow2] at hz
      omega
    have heq1 : 2 ^ (j + 1) * p = 2 ^ j * (2 * p) := by ring
    have heq2 : D * 2 ^ (j + 1) = 2 ^ j * (2 * D) := by ring
    rw [heq2, heq1]
    rw [heq1] at hby hyz hyp hyex
    exact genChildrenLoop_complete hj72 hby hyz hyp hyex
  | f :: xs, p, vs, acc, hnx, hnv, hdisj, hgt, hp, U, hU, k, hk => by
    rw [List.nodup_cons] at hnx
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hf_not_vs : f ∉ vs := hdisj f List.mem_cons_self
    have hdisj_xs : ∀ x ∈ xs, x ∉ vs := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    intro y hby hyz hyp hyex
    unfold genChildrenRec
    simp only [nmul, nsub]
    by_cases hf : f ∈ U
    · have hPeq : p * (∏ g ∈ U, g) = (f * p) * (∏ g ∈ U.erase f, g) := by
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      have hnotpr : ¬ z ≤ 2 * (f * p) - 1 := by
        have hle1 : f * p ≤ p * (∏ g ∈ U, g) := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        have hle2 : 2 ≤ 2 ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have hle3 : 2 * (f * p) ≤ 2 ^ k * (p * (∏ g ∈ U, g)) := Nat.mul_le_mul hle2 hle1
        dsimp only [y] at hyz
        omega
      rw [(nble_f z (2 * (f * p) - 1)).mpr hnotpr, cond_false]
      have hfp_ge : 1 ≤ f * p := by nlinarith
      have hy' : y = 2 ^ k * ((f * p) * (∏ g ∈ U.erase f, g)) - 1 := by simp [y, hPeq]
      rw [hy'] at hby hyz hyp hyex ⊢
      obtain ⟨vs', hmem, hset, hnodup⟩ :=
        genChildrenRec_complete hz hnx.2 hnv hdisj_xs hgt_xs hfp_ge hsub hk hby hyz hyp hyex
      refine ⟨vs', hmem, ?_, hnodup⟩
      rw [hset]
      ext x
      by_cases e : x = f
      · subst x; simp [hf, hf_not_vs, hnx.1]
      · simp [e]
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub
      have hnv' : (f :: vs).Nodup := List.nodup_cons.mpr ⟨hf_not_vs, hnv⟩
      have hdisj' : ∀ x ∈ xs, x ∉ f :: vs := by
        intro x hx hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hnx.1 hx
        · exact hdisj_xs x hx hmem'
      obtain ⟨vs', hmem, hset, hnodup⟩ :=
        genChildrenRec_complete hz hnx.2 hnv' hdisj' hgt_xs hp hsub hk hby hyz hyp hyex
      refine ⟨vs', ?_, ?_, hnodup⟩
      · by_cases hpr : z ≤ 2 * (f * p) - 1
        · rw [(nble_t z (2 * (f * p) - 1)).mpr hpr, cond_true]; exact hmem
        · rw [(nble_f z (2 * (f * p) - 1)).mpr hpr, cond_false]
          exact mem_genChildrenRec_of_mem hmem
      · rw [hset]
        ext x
        by_cases e : x = f
        · subst x; simp [hf]
        · simp [e]

private lemma budget_rat_of_nat {K D z H M sx : ℕ}
    (hK : 0 < K) (hD : D < 2 * K) (hM : 0 < M)
    (hlt :
      ((eDen z * M * (2 * K) + (8 * max 2097153 (min H (6 * z - 1)) * M * (2 * K) +
        sx * max 2097153 (min H (6 * z - 1)) * eDen z * (2 * K))) * P100 +
        max 2097153 (min H (6 * z - 1)) * eDen z * M * (2 * K)) <
      (2 * K - D) * max 2097153 (min H (6 * z - 1)) * eDen z * M * P100) :
    (1 : ℚ) / (max 2097153 (min H (6 * z - 1)) : ℕ) +
      8 / (3 * ((2 : ℚ) ^ (eFor z) - 2)) + ((sx : ℚ) / (M : ℚ)) <
      1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (2 : ℚ) ^ 100 := by
  set cap : ℕ := max 2097153 (min H (6 * z - 1))
  set E : ℕ := eDen z
  have hcap_pos : (0 : ℚ) < (cap : ℚ) := by
    have : 0 < cap := lt_of_lt_of_le (by decide : 0 < 2097153) (le_max_left _ _)
    exact_mod_cast this
  have hE_pos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast eDen_pos z
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hP_pos : (0 : ℚ) < (P100 : ℚ) := by
    have : 0 < P100 := by decide
    exact_mod_cast this
  rw [← eDen_eq z]
  have hP100 : (P100 : ℚ) = (2 : ℚ) ^ 100 := by
    rw [p100_eq]; push_cast; rfl
  rw [← hP100]
  have hltQ :
      (((E * M * (2 * K) + (8 * cap * M * (2 * K) + sx * cap * E * (2 * K))) * P100 +
        cap * E * M * (2 * K) : ℕ) : ℚ) <
      (((2 * K - D) * cap * E * M * P100 : ℕ) : ℚ) := by
    exact_mod_cast hlt
  have hsubQ : ((2 * K - D : ℕ) : ℚ) = 2 * (K : ℚ) - (D : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hD)]; push_cast; rfl
  push_cast at hltQ
  rw [hsubQ] at hltQ
  have hden : (0 : ℚ) < (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) * (P100 : ℚ) := by
    positivity
  have hdiff :
      (1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (P100 : ℚ)) -
        ((1 : ℚ) / (cap : ℚ) + 8 / (E : ℚ) + (sx : ℚ) / (M : ℚ)) =
      (((2 * (K : ℚ) - (D : ℚ)) * (cap : ℚ) * (E : ℚ) * (M : ℚ) * (P100 : ℚ)) -
        (((E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
          (8 * (cap : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
            (sx : ℚ) * (cap : ℚ) * (E : ℚ) * (2 * (K : ℚ)))) * (P100 : ℚ) +
          (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)))) /
      ((cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) * (P100 : ℚ)) := by
    field_simp [hcap_pos.ne', hE_pos.ne', hM_pos.ne', hK_pos.ne', hP_pos.ne']
    ring
  have hnum : (0 : ℚ) <
      ((2 * (K : ℚ) - (D : ℚ)) * (cap : ℚ) * (E : ℚ) * (M : ℚ) * (P100 : ℚ)) -
        (((E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
          (8 * (cap : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
            (sx : ℚ) * (cap : ℚ) * (E : ℚ) * (2 * (K : ℚ)))) * (P100 : ℚ) +
          (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ))) := by linarith
  have hpos : (0 : ℚ) <
      (1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (P100 : ℚ)) -
        ((1 : ℚ) / (cap : ℚ) + 8 / (E : ℚ) + (sx : ℚ) / (M : ℚ)) := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

private abbrev W (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  c = 0 ∧ ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = X ∧
    (∀ x ∈ xs, 1 < x ∧ x ≤ b) ∧ Valid l b D xs

private theorem valid_implies_H1
    (hroot : Valid 47 19 262144 [11, 13, 17, 19]) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨W, ⟨rfl, [11, 13, 17, 19], by decide, by decide, by decide, hroot⟩, ?_, ?_⟩
  · rintro b c D X ⟨_, xs, _, _, _, hv⟩
    cases hv
  rintro l b c D X ⟨rfl, xs, hn, rfl, hb, hv⟩
  dsimp only
  have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]
  have hgt : ∀ x ∈ xs, 1 < x := fun x hx => (hb x hx).1
  have hprod_pos : 0 < xs.prod := by
    rw [← hp]
    exact Finset.prod_pos fun f hf => by
      have := hgt f (List.mem_toFinset.mp hf)
      omega
  cases hv with
  | base hbase =>
    left
    rw [hp]
    omega
  | @step _ _ _ _ z H M a hok hch =>
    unfold checkNode at hok
    simp only [Bool.and_eq_true, nble_t, nblt_t, nbeq_t, nadd, nsub, nmul,
      listProd_eq, listSum_eq] at hok
    obtain ⟨hz44, hz72, hH2, hMpos, hlen, hDK, hfloor, hbud, hcong, hcharge⟩ := hok
    let cost : ℕ → ℚ := fun f => (lookupNat xs a f : ℚ) / (M : ℚ)
    right
    refine ⟨z, H, eFor z, cost, 2 / ((H : ℚ) - 1),
      two_le_eFor z, hH2, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]
      have hKpos : (0 : ℚ) < ((3 * xs.prod : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 3 * xs.prod)
      have hDKQ : (D : ℚ) ≤ 2 * ((3 * xs.prod : ℕ) : ℚ) := by
        have : D ≤ 2 * (3 * xs.prod) := by omega
        exact_mod_cast this
      have hdiv : (D : ℚ) / ((3 * xs.prod : ℕ) : ℚ) ≤ 2 := (div_le_iff₀ hKpos).mpr hDKQ
      linarith
    · intro f hf
      have hmem := lookupNat_mem hn hlen (List.mem_toFinset.mp hf)
      have hle : 2 * M ≤ lookupNat xs a f * (H - 1) := checkFloor_sound hfloor _ hmem
      have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hH1posQ : (0 : ℚ) < ((H : ℚ) - 1) := by
        have : (1 : ℚ) < (H : ℚ) := by exact_mod_cast (by omega : 1 < H)
        linarith
      have hleQ : (2 : ℚ) * (M : ℚ) ≤ (lookupNat xs a f : ℚ) * ((H : ℚ) - 1) := by
        have h1 : ((2 * M : ℕ) : ℚ) ≤ ((lookupNat xs a f * (H - 1) : ℕ) : ℚ) := by exact_mod_cast hle
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ H)] at h1
        simpa using h1
      change 2 / ((H : ℚ) - 1) ≤ (lookupNat xs a f : ℚ) / (M : ℚ)
      rw [div_le_div_iff₀ hH1posQ hMposQ]
      exact hleQ
    · intro k
      exact (eFor_sound hz44 k).imp_right Or.inl
    · intro j U hU hj hlo hhi hm hq
      have hj1 : j.val = 1 := by have := j.isLt; omega
      rw [hj1] at hlo hhi hm hq
      simp only [show (2 : ℕ) ^ 1 * 3 ^ 1 = 6 by decide] at hlo hhi hm hq
      unfold checkCong at hcong
      simp only [nadd, nsub] at hcong
      by_cases hfast : max (z - 1) H < 2097152 ∧ 1 < min (b + 1) z
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hhi hfast.1)] at hm
        omega
      · have hbf : (Nat.blt (max (z - 1) H) 2097152 && Nat.blt 1 (min (b + 1) z)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h1 : max (z - 1) H < 2097152
          · right; exact (nblt_f 1 (min (b + 1) z)).mpr (fun h2 => hfast ⟨h1, h2⟩)
          · left; exact (nblt_f (max (z - 1) H) 2097152).mpr h1
        rw [hbf, cond_false] at hcong
        have hres := checkCongRec_sound hgt le_rfl hcong (Finset.mem_powerset.mp hU)
        simp only [one_mul] at hres
        exact hres hlo hhi hm hq
    · intro k j U hU hk hlo hhi hq hnon
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hne : U.Nonempty := hnon.resolve_left (by simp)
      simp only [hj0, pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add] at hlo hhi hq ⊢
      have hp1 : 1 < ∏ f ∈ U, f := by
        obtain ⟨u0, hu0⟩ := hne
        have hu0gt : 1 < u0 := hgt u0 (List.mem_toFinset.mp (Finset.mem_powerset.mp hU hu0))
        have hrest : 1 ≤ ∏ f ∈ U.erase u0, f :=
          Finset.one_le_prod' fun f hf => by
            have := hgt f (List.mem_toFinset.mp (Finset.mem_powerset.mp hU (Finset.mem_of_mem_erase hf)))
            omega
        rw [← Finset.mul_prod_erase U _ hu0]
        nlinarith
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.val ≠ 0)
      rw [hj'] at hlo hhi hq ⊢
      have heq : 2 ^ (j' + 1) * (∏ f ∈ U, f) = 2 ^ j' * (2 * (1 * (∏ f ∈ U, f))) := by ring
      have hnat := checkChargesRec_sound hn hlen hgt le_rfl hcharge (Finset.mem_powerset.mp hU) (by simpa using hp1) j'
      simp only [heq] at hlo hhi hq
      have hMle := hnat hlo hhi hq
      simp only [zero_add, ← heq] at hMle hq
      set q := 2 ^ (j' + 1) * (∏ f ∈ U, f) - 1
      have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hq1 : 1 < q := hq.one_lt
      have hq1posQ : (0 : ℚ) < ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
        linarith
      have hsumQ : (∑ f ∈ U, cost f) = ((∑ f ∈ U, lookupNat xs a f : ℕ) : ℚ) / (M : ℚ) := by
        simp only [cost, ← Finset.sum_div, Nat.cast_sum]
      rw [hsumQ, div_le_div_iff₀ hq1posQ hMposQ]
      have hMleQ : ((2 * M : ℕ) : ℚ) ≤ (((∑ f ∈ U, lookupNat xs a f) * (q - 1) : ℕ) : ℚ) := by
        exact_mod_cast hMle
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at hMleQ
      simpa using hMleQ
    · rw [hp]
      have hsumQ : (∑ f ∈ xs.toFinset, cost f) = (a.sum : ℚ) / (M : ℚ) := by
        simp only [cost, ← Finset.sum_div, ← Nat.cast_sum, sum_lookupNat_eq hn hlen]
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_one, hsumQ]
      have hKpos : 0 < 3 * xs.prod := by omega
      have hDK' : D < 2 * (3 * xs.prod) := by omega
      have hbud' :
          ((eDen z * M * (2 * (3 * xs.prod)) +
            (8 * max 2097153 (min H (6 * z - 1)) * M * (2 * (3 * xs.prod)) +
              a.sum * max 2097153 (min H (6 * z - 1)) * eDen z * (2 * (3 * xs.prod)))) * P100 +
            max 2097153 (min H (6 * z - 1)) * eDen z * M * (2 * (3 * xs.prod))) <
          (2 * (3 * xs.prod) - D) * max 2097153 (min H (6 * z - 1)) * eDen z * M * P100 := by
        have h6 : 2 * (3 * xs.prod) = 6 * xs.prod := by ring
        rw [h6]
        exact hbud
      exact budget_rat_of_nat hKpos hDK' hMpos hbud'
    · intro k j U hU hk hlo hhi hq hex
      have hj0 : j.val = 0 := by have := j.isLt; omega
      simp only [hj0, Nat.sub_zero, pow_zero, mul_one] at hlo hhi hq hex ⊢
      set y := 2 ^ k.val * (∏ f ∈ U, f) - 1
      have hdisj : ∀ x ∈ xs, x ∉ ([] : List ℕ) := by simp
      have hy1 : y = 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := by simp [y]
      have hlo1 : b < 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := hy1 ▸ hlo
      have hhi1 : 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 < z := hy1 ▸ hhi
      have hq1 : (2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1).Prime := hy1 ▸ hq
      have hex1 : 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 ∉ ({23, 137, 547} : Finset ℕ) := hy1 ▸ hex
      obtain ⟨vs', hmem, hset, hnv⟩ :=
        genChildrenRec_complete hz72 hn List.nodup_nil hdisj hgt le_rfl
          (Finset.mem_powerset.mp hU) hk hlo1 hhi1 hq1 hex1
      rw [← hy1] at hmem
      have hset' : vs'.toFinset = xs.toFinset \ U := by simpa using hset
      have hvb : ∀ f ∈ vs', 1 < f ∧ f ≤ b := by
        intro f hf
        have hf' := List.mem_toFinset.mpr hf
        rw [hset'] at hf'
        exact hb f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf').1)
      refine ⟨rfl, y :: vs', ?_, ?_, ?_, hch _ hmem⟩
      · refine List.nodup_cons.mpr ⟨fun hy => ?_, hnv⟩
        exact (not_le_of_gt hlo) (hvb y hy).2
      · ext x
        simp [hset']
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨hq.one_lt, le_rfl⟩
        · obtain ⟨hgt', hle'⟩ := hvb f hf'
          exact ⟨hgt', hle'.trans hlo.le⟩


private abbrev B := Cert.base
private abbrev C := Cert.cut
private abbrev U := Cert.uleaf
private abbrev G := Cert.gleaf
private abbrev L := Cert.leaf
private abbrev N := Cert.unode
private abbrev P := Cert.gnode
private abbrev M := Cert.node

private def cert0 : Cert := P 26161 16 [P 34303 24 [P 52321 32 [P 131071 16 [P 274423 12 [L 131072 8388608 24 [4,118,0,72,0,16]]]]],P 34303 24 [P 131071 6 [P 418303 8 [G 131072 64],P 622477 3 [P 699007 24 [P 1244953 32 [P 2195383 16 [G 1244954 64]],P 2195383 12 [P 3348481 8 [P 13393927 4 [G 3348482 64,P 2147477503 24 [N 7077548983807 1 [P 70368542818303 8 [U 2147483648 64],U 2147483648 64],B,B,B,B]],G 2195384 64]],P 2195383 12 [G 699008 64,P 4007623 8 [M 4007623 64121968 30 [0,502,0,125,31,0] [P 11184127 12 [P 33548287 6 [P 2147477503 4 [P 2147477503 8 [B],U 33548288 64]]]],G 2195384 64,P 22368223 2 [P 33548287 6 [N 2147483647 6 [P 2147483647 8 [B],U 33548288 64],G 22368224 64],B,G 16777184 64,B]]],P 2195383 12 [G 1048574 64,P 2195383 16 [G 1048574 64],P 2195383 16 [P 3348481 16 [P 4534951 24 [G 3348482 64]],P 16777183 2 [B,G 16777183 8,B],P 3348481 16 [P 4534951 24 [U 3348482 64],P 11184127 6 [B,G 4534952 64,G 23600377 8]]]]],P 699007 32 [P 1048573 32 [G 699008 64]],P 33548287 6 [P 33548287 8 [G 2195384 64,B],G 524288 64],G 418304 64,P 699007 32 [P 1048573 32 [G 699008 64]],P 3348481 32 [M 33292033 1065345056 30 [0,0,3,60,0,30] [B,P 428605663 2 [G 67108352 64],B,B,N 2147483647 4 [B,G 67108352 64],B,B],B,B,P 20856223 32 [P 159354367 24 [P 159354367 12 [P 14470926367 16 [B,G 14470926367 8]],P 2147483647 12 [P 14470926367 16 [G 14470926367 8],B],N 2147483647 8 [B,B,B],U 39845888 64,P 2147483647 8 [G 159354368 64,B,B,B]]],B,B,B]]]]]
private theorem valid0 : Valid 42 8191 35184372088832 [8191,103,43,19,67,127] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert0 42 8191 35184372088832 [8191,103,43,19,67,127] (by decide +kernel)

private def cert1 : Cert := P 141819871 32 [P 738197503 2 [B,B,G 195002324 64,P 985525663 8 [P 2147477503 16 [G 985525664 64]]],P 612366631 3 [P 2269117951 24 [P 2449165183 12 [B,P 5420391181 24 [N 86726258911 1 [U 5420391182 64,B],U 2449165184 64,P 41411402623 3 [U 5420391182 64,B,B]],P 5420391181 24 [U 2449165184 64],P 5420391181 24 [N 86726258911 1 [U 5420391182 64,B],U 2449165184 64]],B,P 2269117951 16 [P 549686607871 4 [U 2269117952 64]],P 2269117951 32 [G 2147483648 64],G 2147483648 64],B,G 141819872 64],B,P 141819871 16 [P 536866807 8 [P 2147477503 4 [N 2147483647 12 [U 2147477504 64]]]],P 195002323 12 [B,P 2147477503 24 [P 2269117951 12 [P 2269117951 32 [G 2147483648 64],N 549686607871 1 [U 2269117952 64,P 549686607871 4 [B,B],P 549686607871 4 [B]],G 2147483648 64],B,B,P 2147483647 16 [P 2269117951 32 [G 2147483648 64]]],G 141819872 64],P 141819871 16 [P 492762847 8 [P 1971051391 4 [N 2147483647 12 [U 985525694 64]]],P 536866807 8 [P 2449165183 32 [P 3942102781 32 [N 94489008127 1 [G 94489008127 2]],B,B,N 94489008127 1 [G 2449165184 64]],P 985525693 32 [P 2147483647 12 [G 985525694 64]],B]],L 67108352 4294934528 36 [224,32,0,154,214,0,937]]
private theorem valid1 : Valid 35 4431871 162259276829213363391578010288128 [4431871,210943,73,11,131071,262111,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert1 35 4431871 162259276829213363391578010288128 [4431871,210943,73,11,131071,262111,1048573] (by decide +kernel)

private def cert2 : Cert := P 1048447 8 [P 4194271 32 [B,G 2451812 64,B,B],P 4194271 4 [B,P 4431871 64 [P 67108351 24 [B,B],P 33554167 8 [G 33554167 8]],B],P 37125967 16 [G 9281492 64,P 738197503 8 [B,B,B,B,B],P 141819871 32 [B,N 2269117951 1 [G 2147205122 64,B,B,G 2147483648 64],B,P 536866807 8 [G 195002324 64,G 141819872 64]],G 5766464 64,B,B,B],P 2451811 12 [G 1048574 64,P 2451811 24 [G 2096894 64,P 4194271 16 [G 2451812 64,P 4431871 24 [P 19614487 8 [P 313831807 12 [G 33554168 64,P 2147477503 8 [B]]],P 9807247 24 [P 30797617 8 [G 18563072 64]]]]]]]
private theorem valid2 : Valid 39 149503 590295810358705651712 [149503,8191,11,103,541,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert2 39 149503 590295810358705651712 [149503,8191,11,103,541,131071] (by decide +kernel)

private def cert3 : Cert := P 962431 16 [P 962431 32 [P 1048573 12 [P 1924861 32 [P 4194271 16 [G 1924862 64]]]],P 4194271 4 [G 580094 64,P 4194271 6 [P 4431871 8 [P 33554167 8 [G 4431872 64]],P 16777183 2 [B,B,P 16777183 12 [P 38273023 6 [P 42346861 24 [P 141819871 12 [G 42346862 64,P 148504063 16 [G 141819872 64]],G 38273024 64],G 33554168 64]],G 4431872 64]],P 4194271 8 [G 1048574 64,P 16777183 2 [P 16777183 12 [G 4431872 64],G 4431872 64,B]]],G 524288 64]
private theorem valid3 : Valid 39 262111 9223372036854775808 [262111,73,11,103,541,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert3 39 262111 9223372036854775808 [262111,73,11,103,541,131071] (by decide +kernel)

private def cert4 : Cert := P 524287 16 [P 580093 32 [P 1048447 32 [P 1048573 32 [P 2096893 32 [G 1048574 64]]]],P 1048447 12 [P 4194271 3 [P 4194271 6 [B],P 4194271 8 [P 7699423 8 [P 7699423 32 [P 10586707 24 [G 7699424 64]],G 4431872 64]]],G 524288 64],P 1048447 12 [P 1737691 8 [P 4431871 6 [G 1737692 64,P 4431871 32 [G 4194272 64],G 4194272 64,B],P 4431871 6 [P 30797677 2 [P 111212287 32 [P 2449165183 24 [P 2449165183 24 [P 4537665631 24 [G 3942102782 64,P 18152947711 6 [G 4537665632 64,P 18152947711 12 [B],B],P 18152947711 6 [G 4537665632 64,P 18152947711 12 [B]]],P 4537665631 24 [G 2449165184 64,P 18152947711 6 [U 5021287172 64,P 321362379007 6 [B,U 18152947712 64],U 4537665632 64]],P 4537665631 24 [G 2449165184 64]],B,M 4537665631 36301325048 36 [0,0,0,23,0,0] [B,B,B,P 18152947711 6 [G 94488534271 32,G 549686607871 8]],P 2449165183 32 [L 2147483648 137438953472 42 [0,0,0,1810,0,3463,0,0]],B,M 2449165183 39186642928 36 [0,49,0,0,0,0] [P 4898908381 24 [G 2449165184 64,P 40170297331 3 [B,G 4898908382 64]],N 40170297331 1 [B,B,B],P 4898908381 24 [G 2449165184 64]],B,B,P 4898908381 8 [P 18152947711 6 [P 18152947711 12 [G 2323284803071 3],P 252294578047 16 [B,B,B,B],G 4537665632 64,P 252294578047 16 [B,B,B]],B,G 2449165184 64,G 4537665632 64,P 18152947711 6 [G 4898908382 64,P 2323284803071 2 [G 4898908382 64],G 18152947711 64,P 313532612461 6 [B,B,B,P 549686607871 2 [G 313532612462 64]]],P 549686607871 4 [B,B,B,G 549686607871 2,B,B],P 18152947711 6 [G 4898908382 64,P 313532612461 12 [G 4898908382 64],G 18152947711 64]],P 3942102781 32 [P 3942102781 32 [P 4537665631 24 [G 3942102782 64]],G 2147483648 64],P 18152947711 24 [B,B,G 4537665632 64,B,B,B],B,G 2147483648 64],B,P 2147477503 16 [G 612366632 64,B],B,B,G 52625408 64,P 912961303 32 [B,P 2147477503 16 [G 912961304 64]],P 492762847 4 [B],B],G 27803072 64,B,C 0,B,G 9281492 64],P 16777183 6 [G 4194272 64],P 4431871 32 [P 16777183 12 [G 4431872 64]],G 4194272 64]],P 1048573 32 [P 1737691 32 [G 1048574 64]]],C 1,C 2]
private def cuts4 : List State := [(35,4431871,162259276829213363391578010288128,[4431871,210943,73,11,131071,262111,1048573]),(39,149503,590295810358705651712,[149503,8191,11,103,541,131071]),(39,262111,9223372036854775808,[262111,73,11,103,541,131071])]
private theorem valid4 : Valid 40 131071 288230376151711744 [131071,541,103,11,73,8191] := by
  refine checkTree_sound (cuts := cuts4) ?_ cert4 40 131071 288230376151711744 [131071,541,103,11,73,8191] (by decide +kernel)
  intro s hs
  simp only [cuts4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid1
  · exact valid2
  · exact valid3

private def cert5 : Cert := P 823 8 [P 8191 2 [G 824 64],P 8191 2 [N 69247 1 [B,G 18128 64,P 131071 6 [G 69248 64],B,P 210943 2 [B,B,P 210943 16 [P 524287 16 [G 290048 64,G 210944 64],P 524287 16 [P 580093 32 [P 1048573 32 [G 580094 64]],P 1644367 8 [G 524288 64],P 1644367 4 [P 4194271 4 [B,B],M 9281491 297007712 30 [0,25,0,217,0] [P 37125967 6 [P 105239551 16 [G 37125968 64],P 306151423 4 [G 33554168 64],B],B,B],P 1644367 16 [G 1048574 64]]]],G 131072 64],P 290047 24 [P 524221 32 [P 524287 32 [G 524222 64]],B,G 240608 64,P 524287 16 [P 580093 32 [P 1048447 32 [G 580094 64]],P 1048447 12 [P 4431871 3 [P 4431871 6 [M 16777183 536869856 30 [124,0,0,85,0,0] [B,P 141819871 32 [B,P 2147483647 16 [B],B,B],G 16777183 32]],P 4431871 6 [G 1048574 64]],G 524288 64],P 524287 24 [G 524222 64,P 580093 32 [P 4431871 6 [G 580094 64,P 4431871 6 [G 4431871 64,B]],P 1048573 32 [P 4431871 8 [G 1048574 64]]]]],B,B,G 210944 64,B,P 1048447 4 [B,P 2215903 8 [B,N 38273023 1 [B,P 148504063 32 [B,B]],B],P 1924861 32 [P 2096893 32 [G 1924862 64]],P 7699423 2 [G 5766464 64,B,B,P 10586707 12 [N 2147483647 2 [B],G 7699424 64],B],P 30797677 32 [N 2147483647 4 [P 9076342783 12 [G 2147483648 64]],B,B,B,B,B,B],B,N 14264881 1 [B,G 3289088 64,P 677551423 8 [B,B],B,P 18563071 6 [G 3289088 64],B],P 2215903 12 [G 2215903 24,P 2215903 24 [P 3289087 32 [G 2215904 64],P 3289087 16 [P 18563071 6 [G 3289088 64],P 14264881 8 [P 46137211 3 [B,G 38273024 64,G 38273023 24],G 3289088 64]]],P 2215903 24 [P 5766463 16 [G 2215904 64],P 16777183 3 [P 16777183 6 [P 92263291 32 [B]],P 677551423 8 [P 9076342783 32 [B,P 94489008127 4 [G 9076342784 64],B],B,B,P 9076342783 32 [B,B],B],G 2215904 64,P 16777183 6 [P 1476392191 16 [B,B,G 738197504 64,B],B]],P 5766463 8 [G 2215904 64,P 5766463 16 [P 2147477503 12 [B,B,G 738197504 64,B]]]]],B],C 0]],G 824 64],B]
private def cuts5 : List State := [(40,131071,288230376151711744,[131071,541,103,11,73,8191])]
private theorem valid5 : Valid 44 103 8388608 [103,17,11,73] := by
  refine checkTree_sound (cuts := cuts5) ?_ cert5 44 103 8388608 [103,17,11,73] (by decide +kernel)
  intro s hs
  simp only [cuts5, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid4

private def cert6 : Cert := P 262111 4 [P 292351 12 [P 524287 16 [G 292352 64,P 524287 24 [G 524222 64,P 2373247 6 [P 2373247 12 [P 2373247 12 [P 9355231 6 [P 9355231 64 [P 607551103 8 [B]]]]],G 524288 64]]],P 524221 32 [G 292352 64],P 524287 16 [P 1048447 16 [G 524288 64],P 524287 24 [P 2215903 12 [G 524288 64],P 2215903 8 [P 2215903 12 [P 4194271 8 [N 67108351 1 [B,G 9492992 64,B,P 151887871 32 [B,B,B],P 67108351 8 [P 299367391 2 [G 67108352 64]]],P 9355231 16 [G 4746494 64,P 9355231 24 [P 16777183 16 [G 9355232 64]]],P 9355231 12 [P 16777183 8 [P 67108351 4 [P 299367391 32 [B,P 607551103 6 [G 536866808 64,P 607551103 24 [P 2147483647 12 [G 607551104 64]]]],G 16777184 64],G 9355232 64,P 33554167 8 [B,P 2147483647 6 [G 33554168 64],B]],P 9492991 24 [P 16777183 32 [G 9492992 64]]]]],P 2215903 12 [P 2373247 24 [G 2215904 64]]]],P 1048447 8 [N 9492991 1 [B,G 4194272 64,P 4746493 32 [G 4194272 64],B,B],P 4194271 4 [G 4194271 32,P 9355231 6 [N 67108351 1 [P 67108351 8 [B],B,G 9492992 64,B],P 67108351 2 [P 607551103 8 [G 67108352 64,B],G 9355232 64,P 2147483647 6 [B,B,B]],P 9492991 24 [G 9355232 64]],B],P 2373247 12 [G 1048574 64,P 2373247 24 [G 2096894 64,P 4194271 16 [P 4746493 32 [G 4194272 64],P 9492991 12 [P 67108351 2 [G 4746494 64,P 33554167 64 [B]],G 4194272 64]]]]]]],G 131072 64]
private theorem valid6 : Valid 39 18541 281474976710656 [18541,571,541,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert6 39 18541 281474976710656 [18541,571,541,8191] (by decide +kernel)

private def cert7 : Cert := P 271 24 [P 373 16 [P 823 16 [G 542 64]]]
private theorem valid7 : Valid 45 103 4194304 [103,11,17,37] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert7 45 103 4194304 [103,11,17,37] (by decide +kernel)

private def cert8 : Cert := P 883 8 [B,P 3181 4 [P 15391 2 [P 15391 16 [P 572311 32 [P 35446783 8 [G 1048573 32],P 7880671 2 [P 7880671 4 [B]],B,B,M 1048573 33554336 30 [1984,1548,0,810,0] [P 1280791 24 [G 1144622 64,P 1280791 32 [P 20492671 3 [G 1280792 64]]]],B,B],M 71551 429306 24 [50,0,312,0,0] [P 1280791 24 [B,P 3940351 6 [P 15761407 2 [B,G 3940352 64]],B,P 5953951 2 [B,B],B,P 1280791 24 [L 1048574 67108736 30 [0,32,28,1612,14,404]],B],P 5953951 16 [B,B,B,B,P 23815807 2 [B,G 5953952 64],B,B,B,B]]],B,P 56263 3 [P 56263 24 [N 131071 24 [G 56264 64,P 138493 32 [G 131072 64]]],B,B,B],P 15391 16 [P 56263 8 [P 131071 6 [G 56264 64,P 138493 32 [L 131072 8388608 24 [4,0,50,128,0,238]]],P 123127 8 [P 262111 6 [G 246248 64,P 4431871 16 [B,B,B,P 4431871 12 [G 4431871 64],B,P 504307711 6 [B,B,B,B],B],P 2215903 2 [B,G 1048448 64,B,B,P 2215903 12 [N 1008631807 1 [U 2215904 64],P 16777183 3 [P 16777183 6 [B],G 2215904 64,B]],B],P 524287 16 [P 4194271 3 [P 4194271 6 [P 4194271 8 [G 1048574 64]],G 524288 64],P 1048447 12 [P 4194271 3 [P 4431871 64 [P 33554167 8 [G 4431872 64],B],P 16777183 2 [B,G 4431872 64,P 16777183 12 [G 4431872 64]]],P 1048573 32 [P 2096893 32 [G 1048574 64]]]]],P 138493 32 [P 262111 24 [G 138494 64,P 262111 32 [P 524287 16 [P 524287 24 [G 524222 64]]]],P 262111 32 [G 138494 64]],B]]],P 69247 3 [B,B,P 186103 2 [B,P 262111 16 [G 138494 64,P 524287 16 [P 524287 24 [G 524222 64],P 1048447 8 [P 1323367 12 [P 1323367 24 [P 16777183 2 [B,G 4194272 64,B]],P 1323367 24 [P 4194271 16 [P 4194271 16 [P 67108351 2 [G 33554167 8]]]]],G 524288 64]]],G 131072 64]],B,P 16381 32 [P 30781 32 [G 16382 64]]],G 1118 64,G 1664 64],B,B,B]
private theorem valid8 : Valid 45 43 2097152 [43,13,17,37] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert8 45 43 2097152 [43,13,17,37] (by decide +kernel)

private def cert9 : Cert := P 271 24 [P 271 24 [C 0,P 571 12 [G 374 64,P 1663 8 [M 2287 27444 20 [408,0,764,0,148] [P 18541 32 [B,G 9344 64,B,P 74167 6 [P 292351 3 [P 292351 16 [P 4194271 2 [P 4194271 4 [P 9355231 3 [B,P 9355231 24 [P 16777183 16 [P 33548287 16 [G 33548287 32]]],G 4431872 64]],G 524288 64]],B,G 149504 64,P 292351 24 [G 149504 64],P 524287 8 [P 2320543 3 [P 9355231 2 [P 33548287 16 [G 16777184 64,B,P 38273023 12 [G 33548288 64,P 66572383 16 [P 299367391 6 [N 2147483647 1 [G 299367392 64]],P 299367391 8 [G 66572384 64]]]]],B,G 524288 64],B,P 2215903 4 [P 2215903 8 [P 9355231 3 [B,P 16777183 8 [P 33548287 16 [G 16777184 64]]]],G 524288 64],G 292352 64,P 2215903 3 [P 4194271 4 [G 2215904 64,B],B,B,P 2215903 12 [P 2320543 24 [G 2215904 64]]]],P 292351 24 [P 524287 16 [G 292352 64,P 4194271 2 [P 4194271 4 [P 16777183 32 [B,P 281421823 12 [G 33554168 64,B,P 281421823 6 [P 2147483647 24 [G 1073733344 64,B]],P 2147483647 24 [B,B,B]],P 33548287 16 [G 16777184 64]]],G 524288 64]],P 524287 16 [G 292352 64]]],P 131071 32 [G 74168 64],C 1,B]],G 1664 64],G 572 64]]],P 571 12 [P 1627 4 [G 824 64,B],P 9781 2 [P 34303 12 [G 8192 64],G 9344 64,G 9152 64,N 131071 1 [B,G 34304 64,B,B],B,P 13933 32 [G 9344 64,P 16381 32 [P 131071 4 [P 131071 6 [N 720763 1 [G 524288 64,M 720763 5766104 24 [3,13,35,0,0] [P 1644367 16 [P 1783423 32 [P 4194271 24 [G 1783424 64]],P 4194271 8 [G 1783424 64,P 4194271 16 [N 67108351 1 [P 306151423 12 [G 33554168 64]]]]]]]],U 16382 64],G 13934 64]],B,B,B,P 131071 24 [G 94292 64,P 149503 16 [G 131072 64],P 149503 12 [P 524287 16 [G 149504 64]],B,B,N 524287 3 [P 1508671 3 [B,P 16777183 2 [B,G 6034688 64,B],B],N 524287 8 [P 67108351 4 [G 4194272 64,B]],G 131072 64],B,B,B],P 16381 32 [G 9782 64,P 18301 32 [P 18301 32 [N 131071 6 [G 18302 64]],P 34303 16 [P 34303 24 [P 131071 8 [P 146407 12 [P 274423 24 [G 146408 64]]]],G 18302 64],G 16382 64],G 9344 64],B],G 128 64],C 2,C 3,G 128 64]
private def cuts9 : List State := [(44,103,8388608,[103,17,11,73]),(39,18541,281474976710656,[18541,571,541,8191]),(45,103,4194304,[103,11,17,37]),(45,43,2097152,[43,13,17,37])]
private theorem valid9 : Valid 46 37 524288 [37,17,13,11] := by
  refine checkTree_sound (cuts := cuts9) ?_ cert9 46 37 524288 [37,17,13,11] (by decide +kernel)
  intro s hs
  simp only [cuts9, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8

private def cert10 : Cert := P 109051903 16 [P 2545923103 16 [B,B,G 1422147584 64,P 3489634303 16 [G 2147483648 64],B,B,P 3489634303 12 [G 2545923104 64,P 4537188223 16 [P 4537188223 32 [P 76121386866704383 3 [U 4537188224 64]],G 4092891008 64,P 19193135077 6 [P 19193135077 12 [P 580760092543 16 [B,B,B]],P 16764481568767 3 [B,B],G 4537188224 64]],M 4092891007 130972512224 42 [0,1871,61,476,324,2082,0] [P 4537188223 32 [G 4092891008 64],P 4537188223 32 [G 4092891008 64]]],G 2147483648 64],P 1272971263 24 [P 4092891007 4 [G 2545923104 64,N 68718952447 1 [G 4092891008 64,P 1099503239167 4 [B,G 68718952448 64]],P 4092891007 32 [N 2456721219583 1 [U 4092891008 64]]],B,B],P 460808191 8 [P 1272971263 4 [G 738197504 64,P 1272971263 24 [G 738197504 64]]]]
private theorem valid10 : Valid 37 31975711 9444732965739290427392 [31975711,4327,11,13,607,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert10 37 31975711 9444732965739290427392 [31975711,4327,11,13,607,131071] (by decide +kernel)

private def cert11 : Cert := P 299890447 6 [P 3489634303 32 [G 2545923104 64,B,B,N 68718952447 1 [G 2147483648 64],P 5904498511 12 [N 81102241747 1 [B,G 68718952448 64,B],G 5904498511 32,P 19192988671 6 [P 55834148863 6 [G 47235988088 64],B,G 9596567552 64]],B,P 5904498511 16 [G 2545923104 64,P 20367540223 6 [G 5904498512 64,P 81102241747 2 [B]]],B,B,P 55834148863 16 [P 68718952447 16 [N 1099503239167 1 [G 68718952448 64]],G 17481910784 64,B,G 1161307502791 8,B,B,G 20367540224 64,B,B],B,P 5904498511 16 [G 3489634304 64,G 2545923104 64]],P 2545923103 16 [B,B,G 1422147584 64,B,P 2952249343 24 [L 2147483648 137438953472 42 [0,1874,2392,0,2851,0,0,0]],P 4537188223 8 [G 2545923104 64,P 4537188223 16 [P 68718952447 2 [B]],P 4537188223 24 [G 2545923104 64]],B,B,P 3489634303 12 [G 2545923104 64,P 4537188223 16 [G 3489634304 64,G 4294148102 64,P 19193135077 6 [P 19193135077 12 [P 137412739231 32 [B]],P 76121386866704383 3 [B],G 4537188224 64]],P 4537188223 24 [G 2545923104 64,G 3489634304 64,G 4294148102 64]],G 2147483648 64],P 1272971263 24 [P 4294148101 4 [B,U 2545923104 64,N 68718952447 1 [G 4294148102 64,P 68718952447 32 [B]],P 4294148101 32 [U 2545923104 64]],B,B,P 2545476343 8 [G 2147483648 64]],G 109051904 64,P 460808191 8 [P 536866807 32 [G 460808192 64],P 1272971263 4 [P 2147483647 8 [P 2545476343 12 [P 3573412757503 3 [U 2545476344 64,P 3573412757503 8 [G 3573412757503 4]],G 2147483648 64],G 738197504 64],G 738197504 64,P 1272971263 24 [G 738197504 64]]]]
private theorem valid11 : Valid 37 31981567 154742504910672534362390528 [31981567,16381,4327,11,13,607,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert11 37 31981567 154742504910672534362390528 [31981567,16381,4327,11,13,607,131071] (by decide +kernel)

private def cert12 : Cert := P 175898623 12 [P 1143131677 2 [B,P 2545923103 2 [P 4537188223 16 [G 2147483648 64],G 2147483648 64]],N 2046820351 1 [P 2046820351 8 [P 2545923103 12 [P 4537188223 16 [G 2147483648 64],G 2147483648 64],P 4537188223 4 [G 2545476344 64,P 4537188223 24 [P 68718952447 2 [G 4537188224 64],P 68718952447 2 [B,P 580760092543 8 [G 68718952448 64]]],P 4537188223 24 [P 68718952447 2 [G 4537188224 64]]],G 1272971264 64],B,P 2147483647 6 [P 4537188223 6 [P 4537188223 16 [G 4537188223 64],G 2147483648 64],P 8187218911 32 [P 19653769822207 2 [U 8187218912 64,N 580760092543 1 [B]],G 4537188224 64,B,N 19653769822207 1 [U 8187218912 64,B,B]],G 1272971264 64,P 8187218911 32 [P 2456721219583 2 [U 8187218912 64],B,B,P 20367540223 12 [P 81455243263 6 [G 20367540224 64],P 580760092543 12 [B]],B,B]],B,G 318184544 64,G 1272971264 64,G 511611392 64],G 109051904 64,P 415760383 8 [G 318184544 64,P 738197503 8 [P 738197503 32 [G 536866808 64],P 738197503 24 [P 2046820351 16 [G 738197504 64]],P 1272971263 8 [P 2147483647 12 [G 1272971264 64],P 4537188223 4 [G 2545476344 64,B,P 4537188223 24 [G 2545476344 64]]],G 536866808 64],G 175898624 64]]
private theorem valid12 : Valid 37 35446783 2417851639229258349412352 [35446783,16381,61,11,13,607,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert12 37 35446783 2417851639229258349412352 [35446783,16381,61,11,13,607,131071] (by decide +kernel)

private def cert13 : Cert := P 175898623 12 [P 1668288511 16 [P 4537188223 4 [P 4537188223 24 [P 20367540223 6 [P 364067002657 12 [B]]],P 33535104647167 8 [U 4537188224 64,B,B],G 2147483648 64],M 8187218911 261991005152 36 [16,0,13,0,6,0] [B,G 5904498512 64,B,B,B,P 9596567551 24 [P 20367540223 16 [P 47235988087 8 [G 20367540224 64]],P 20367540223 24 [G 9596567552 64]],P 24954535231 64 [B,G 20367540224 64,P 76772540407 8 [P 33534848663551 8 [U 76772540408 64]],P 33534848663551 8 [B,B,B],P 614180323327 12 [B,U 13623532267903 1,P 614180323327 32 [B]]]],B,G 1422147584 64,G 985806848 64,L 1272971264 81470160896 42 [0,1274,4190,0,2305,21,1831],P 2147483647 16 [P 2545923103 24 [P 4537188223 16 [G 2147483648 64],G 2147483648 64],G 1272971264 64],B,P 2545923103 8 [P 20367540223 2 [G 4537188224 64,P 5214050514943 8 [U 4537188224 64],P 1099503239167 24 [B,B,B],P 20367540223 6 [B,P 68718952447 4 [G 20367540224 64]]],P 4537188223 16 [P 5904498511 16 [G 4537188224 64]],G 2147483648 64],B,B,P 2147483647 16 [G 985806848 64,P 2545923103 32 [G 2147483648 64],P 3489634303 16 [P 3489634303 32 [G 2147483648 64],G 2147483648 64]]],P 1272971263 24 [P 2147483647 8 [G 1281726632 64,G 2046820352 64,P 2147483647 32 [G 2046820352 64]],B,P 8187218911 2 [P 20367540223 32 [B,B],P 8187218911 8 [G 2147483648 64],B,G 2147483648 64],B],G 109051904 64,M 415760383 3326083064 36 [215,66,248,145,26,0,0] [P 738197503 8 [N 2147483647 4 [N 20367540223 1 [N 1161307502791 1 [B],G 2147483648 64],U 1272971264 64],P 1272971263 24 [G 738197504 64]],G 460808191 24]]
private theorem valid13 : Valid 37 33548287 604462909807314587353088 [33548287,4327,61,11,13,607,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert13 37 33548287 604462909807314587353088 [33548287,4327,61,11,13,607,131071] (by decide +kernel)

private def cert14 : Cert := P 109051903 24 [B,G 67108352 64,B,P 460808191 3 [B,B,B,U 109051904 64,P 536866807 8 [G 460808192 64,P 213540921343 4 [B,B]]],M 218791927 1750335416 36 [550,0,141,380,0,0] [B,B,B,B,P 255850591 24 [L 218791928 14002683392 36 [0,13,0,518,0,0]],P 511611391 8 [G 415760384 64,P 536866807 32 [G 511611392 64],P 2147483647 32 [B,B,U 2046820352 64,P 53217328663 32 [B,B]],P 1756831231 6 [P 1843232767 16 [G 1843232767 16],P 2046820351 12 [P 2147483647 12 [G 2046820352 64],P 2147483647 12 [P 14745862111 2 [P 70368206127103 12 [G 7372931054 64],P 15099762802687 2 [P 70368206127103 3 [B],B]]]],N 2147483647 12 [U 536866808 64],G 536866808 64]]],B,P 460808191 32 [B,B,B,U 299890448 64,B,M 4294148101 137412739232 42 [330,1920,0,0,0,0] [G 2952249344 64,P 68718952447 3 [G 4294148102 64],B,P 24954345547 4 [B,B,B,G 19193134928 64]],B],B,P 415760383 32 [B,P 1843232767 6 [G 460808192 64,G 517049858 64],B,P 738197503 16 [P 738197503 32 [P 1034099713 32 [N 2147483647 16 [U 1034099714 64]]],P 738197503 32 [P 2147483647 12 [G 875007452 64,G 738197504 64]],G 738197503 32],B,G 299890448 64,B,P 2545476223 2 [B,B,N 2147483647 24 [G 2046820352 64],P 2545476223 16 [P 2545476223 32 [P 68718952447 2 [G 2545476224 64]],G 2147483648 64],G 2046820352 64,G 2147483648 64],B],B,P 255850591 8 [G 74973182 64,P 318184543 12 [G 299892728 64,P 1272971263 3 [P 1272971263 24 [P 2147483647 12 [G 1272971264 64]],P 2046820351 8 [P 2399141791 12 [P 2399141791 32 [P 2545476343 32 [G 2399141792 64]],G 2147483648 64]],G 536866808 64]]],B,P 318184543 4 [B,B,B,P 738197503 4 [G 536866808 64,P 738197503 24 [P 2147483647 12 [G 738197504 64]]]],P 175898623 8 [B,B,B,P 738197503 4 [G 536866808 64,P 1272971263 8 [G 536866808 64]]],P 109051903 24 [P 460808191 8 [G 109051904 64]],B,B,B,C 0,C 1,B,B,C 2,C 3,B]
private def cuts14 : List State := [(37,31975711,9444732965739290427392,[31975711,4327,11,13,607,131071]),(37,31981567,154742504910672534362390528,[31981567,16381,4327,11,13,607,131071]),(37,35446783,2417851639229258349412352,[35446783,16381,61,11,13,607,131071]),(37,33548287,604462909807314587353088,[33548287,4327,61,11,13,607,131071])]
private theorem valid14 : Valid 38 131071 295147905179352825856 [131071,607,13,11,61,4327,16381] := by
  refine checkTree_sound (cuts := cuts14) ?_ cert14 38 131071 295147905179352825856 [131071,607,13,11,61,4327,16381] (by decide +kernel)
  intro s hs
  simp only [cuts14, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13

private def cert15 : Cert := P 64639327 4 [P 64639327 32 [P 109051903 24 [P 246437437 16 [G 109051904 64],P 1073733343 3 [G 92274422 64]],P 175898623 12 [P 2147483647 24 [B,B,P 4093140991 16 [P 4537188223 24 [P 4537188223 24 [P 5091590143 24 [G 4537188224 64]],G 2147483648 64],P 4093140991 32 [P 4537188223 24 [G 4093140992 64]],G 2147483648 64],P 4537188223 6 [P 19653769822207 12 [U 5091590144 64,P 580760092543 8 [B],B],P 5091590143 24 [G 4537188224 64]],G 2147477504 64,P 2147483647 32 [G 2147477504 64]],P 511703623 8 [G 175898624 64],G 109051904 64,P 1073733343 32 [B,P 2147483647 6 [P 2147483647 12 [P 4537188223 12 [G 2147483648 64]],G 1073733344 64],P 2046820351 8 [G 1073733344 64],B,G 415760384 64,B]],P 299892727 8 [G 74973182 64]],P 511703623 2 [P 2046820351 16 [G 511703624 64],P 2147477503 24 [B,B],P 2046820351 16 [G 2046820351 32,P 2147483647 12 [P 5091590143 12 [G 2147483648 64]],B]],B,G 37486592 64,P 738197503 2 [N 2147483647 1 [G 92274422 64],P 738197503 3 [B],P 738197503 2 [B,B]],P 511703623 2 [G 129278648 64,P 1971499381 16 [B,B],B,G 175898624 64,B,B],G 46137212 64,B,P 64639327 24 [P 109051903 24 [G 92274422 64,N 2147483647 1 [U 92274422 64]],P 258557311 8 [P 4537188223 16 [B,B,P 4537188223 24 [P 5091590143 24 [G 4537188224 64]],G 2147483648 64],G 64639328 64,G 109051904 64,P 2147483647 16 [B,G 2147483647 6,B,G 436204184 64,B]],P 299892727 8 [G 74973182 64],P 258557311 8 [P 344239227391 3 [B,B,B,B,B,B,B],G 64639328 64,G 109051904 64,P 1073733343 32 [B,P 94489008127 2 [P 94489008127 8 [B],G 2147483648 64],B,P 2147483647 12 [P 3686465527 16 [G 2147483648 64]],B],B]],B,P 64639327 32 [P 109051903 24 [G 92274422 64,P 2046820351 2 [G 92274422 64]],P 299892727 8 [G 74973182 64]]]
private theorem valid15 : Valid 34 4194271 1267650600228229401496703205376 [4194271,8191,13,11,61,4327,155383,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert15 34 4194271 1267650600228229401496703205376 [4194271,8191,13,11,61,4327,155383,1048573] (by decide +kernel)

private def cert16 : Cert := P 67108351 16 [B,G 35446784 64,P 67108351 24 [G 35446784 64],B,B,P 175898623 6 [G 67108352 64,P 738196051 2 [B,P 145189741681 3 [B,B,B,U 5378737928 64,G 5091590144 64,B,B]],P 255850591 8 [G 175898624 64,P 2046820351 32 [P 4537188223 6 [P 5091590143 16 [P 24954535231 4 [N 199636281811 1 [G 199636281811 32],G 5091590144 64,B],G 4537188224 64,P 6672767551 16 [P 26691070207 8 [U 6672767552 64,G 199636281811 24],G 5091590144 64]],P 4537188223 24 [P 24954535231 4 [N 199636281811 1 [U 5091590144 64],G 5091590144 64]],P 264730057057 4 [B,B,B,B,B],P 264730057057 4 [B,B,B,B,B],G 2147483648 64],P 4537188223 8 [P 4537188223 24 [P 5091590143 24 [G 4537188224 64,P 5091590143 64 [P 580760092543 8 [G 580760092543 8]]],P 5091590143 24 [G 4537188224 64]],P 4537188223 24 [G 2147483648 64],G 2147483648 64],P 4537188223 4 [P 2199006445567 12 [U 4537188224 64,B],B,N 2199006445567 1 [U 4537188224 64]],B,P 4537188223 8 [P 4537188223 24 [P 5091590143 24 [G 4537188224 64,P 5091590143 64 [P 580760092543 8 [G 580760092543 8]]],P 5091590143 24 [G 4537188224 64]],P 4537188223 24 [G 2147483648 64],G 2147483648 64],P 2147483647 32 [G 2046820352 64]]]],B]
private theorem valid16 : Valid 35 851863 158456325028528675187087900672 [851863,155383,4327,61,11,131071,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert16 35 851863 158456325028528675187087900672 [851863,155383,4327,61,11,131071,524287] (by decide +kernel)

private def cert17 : Cert := P 31981567 24 [G 16777184 64]
private theorem valid17 : Valid 34 13631383 20282409603651670423947251286016 [13631383,524287,11,61,4327,155383,1048447] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert17 34 13631383 20282409603651670423947251286016 [13631383,524287,11,61,4327,155383,1048447] (by decide +kernel)

private def cert18 : Cert := P 64639327 4 [P 64639327 32 [P 109051903 24 [G 64639328 64],P 175898623 12 [P 2147483647 24 [B,B,P 4537188223 12 [P 4537188223 24 [P 5091590143 24 [G 4537188224 64]],G 2147483648 64],P 4537188223 12 [P 5091590143 12 [G 4537188224 64,P 8187265783 16 [P 8588877823 32 [P 137422045183 2 [P 137422045183 3 [G 580760092543 12],U 8588877824 64],G 8187265784 64],P 8588877823 32 [G 8187265784 64]]],G 2147483648 64],G 2046820352 64],P 738197503 4 [G 175898624 64],G 109038488 64,G 109051904 64,P 872413567 32 [P 2147483647 6 [P 4537188223 6 [P 4537188223 12 [G 4537188223 24],G 2147483648 64],G 1073733344 64],P 2046820351 8 [P 2147483647 24 [G 1073733344 64],G 1073733344 64],B,G 415760384 64,B]],P 299892727 8 [G 74973182 64]],P 246437437 4 [P 1744827031 24 [G 436204184 64,P 2147483647 6 [P 137437872127 3 [B]],G 415760384 64,G 460808192 64,N 2147483647 6 [U 2046820352 64],B,B],G 109038488 64,P 738196051 4 [G 175898624 64],B,G 175898624 64,B,B,P 5091590143 16 [B,B,P 5091590143 24 [P 8588877823 16 [G 5378737928 64,G 5091590144 64]],G 2147483648 64],G 109051904 64,B],G 37486592 64,P 738197503 2 [U 46131668 64,P 738197503 3 [B],P 738197503 2 [B,B]],N 738197503 1 [G 129278648 64,P 1971499381 16 [G 1023408224 64,B],B,G 175898624 64,B,B,B],G 46131668 64,B,P 64639327 24 [P 109051903 24 [U 64639328 64],P 258557311 8 [P 4537188223 16 [B,B,P 5091590143 24 [G 4537188224 64]],G 64639328 64,G 109038488 64,G 109051904 64,P 872413567 32 [G 2147483647 6,B,G 436204184 64,B]],P 299892727 8 [G 74973182 64],P 258557311 8 [P 344239227391 32 [B,B,B,P 1099376361463 8 [G 344239227392 64],B,B,B,B,B,B],G 64639328 64,G 109038488 64,G 109051904 64,P 1843232767 24 [P 4537179697 3 [P 2237554969393 6 [B,B],G 2147483648 64],B,P 2147483647 12 [P 3686465527 16 [G 2147483648 64]],G 872413568 64,B,G 1073733344 64],B]],B,P 64639327 32 [P 109051903 24 [G 64639328 64],P 299892727 8 [G 74973182 64]]]
private theorem valid18 : Valid 34 4194271 81129638414606681695789005144064 [4194271,524287,13,11,61,4327,155383,1048447] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert18 34 4194271 81129638414606681695789005144064 [4194271,524287,13,11,61,4327,155383,1048447] (by decide +kernel)

private def cert19 : Cert := P 31981567 2 [B,P 31981567 32 [P 35446783 24 [G 31981568 64]],N 255850591 1 [G 177758108 64,P 255850591 64 [B,B,G 175898624 64,B,G 177758108 64,P 2046820351 32 [P 2147483647 12 [P 8588877823 4 [P 8588877823 12 [B],G 2147483648 64],G 2046820352 64,P 8588877823 4 [P 8588877823 12 [B],G 2147483648 64],P 8588877823 4 [P 8588877823 12 [B],G 2147483648 64]],P 2147483647 16 [G 2046820352 64],B,B,G 2046820351 16,P 2147483647 16 [G 2046820352 64]]],G 67108352 64,B,G 175898624 64,G 46131668 64,B,P 177758107 8 [N 2147483647 1 [G 67108352 64],P 177758107 12 [P 1476392191 32 [P 2147483647 12 [P 4537188223 8 [P 8588877823 16 [G 4537188224 64]],P 4537188223 16 [G 2147483648 64],P 4537188223 8 [P 8588877823 16 [G 4537188224 64]]],G 711032432 64,B,G 738197504 64],B],G 67108352 64],B,M 67108351 2147467232 36 [0,0,3,653,1984,6,0] [P 255850591 8 [G 67108352 64]]],P 37486591 12 [G 16777184 64,P 46131667 16 [G 16777184 64],P 46131667 16 [P 67108351 16 [G 46131668 64]]],G 25985024 64,P 37486591 12 [P 37486591 24 [P 67108351 12 [P 738196051 16 [B,B,P 2147483647 32 [P 8588877823 64 [B,B,B,B],P 4136916733 32 [G 2147483648 64],B,P 8588877823 4 [P 9073260337 12 [N 137422045183 1 [B,B],U 8588877824 64,B],G 8588877823 16],P 8588877823 4 [P 9073260337 12 [N 145189741681 1 [B,G 137422045184 64,B],G 8588877824 64,B],G 8588877823 16]],G 129278648 64],G 46131668 64,P 129278647 16 [P 129278647 16 [P 536866807 8 [P 2147483647 3 [G 536866808 64]]],G 67108352 64]],P 64639327 32 [G 37486592 64,G 46131668 64],P 64639327 16 [P 74973181 32 [G 67108352 64],P 67108351 32 [G 64639328 64],P 109038487 16 [P 109051903 24 [P 536866807 8 [G 258557312 64,P 2147483647 3 [G 536866808 64]],N 2147483647 1 [B]],P 738196051 4 [G 67108352 64],P 299892727 8 [G 74973182 64,P 536866807 8 [P 2147483647 8 [G 536866808 64],B]],G 67108352 64]]],P 46131667 16 [P 64639327 32 [G 37486592 64,G 46131668 64],G 37486592 64],P 35446783 24 [P 46131667 16 [P 255852511 8 [G 46131668 64]],P 46131667 16 [P 1744817023 16 [G 738196052 64,B,B,G 738197504 64],P 738197503 3 [G 46131668 64]]],P 46131667 16 [G 35446784 64,P 67108351 16 [P 129278647 16 [G 67108352 64],P 129278647 16 [P 129278647 16 [P 536866807 8 [P 536866807 12 [P 2147483647 6 [P 4537188223 6 [P 32749121311 2 [P 130996485247 32 [G 580760092543 32],B],B,G 2147483648 64],P 4537188223 6 [G 2147483648 64]]],G 511705021 32]],G 67108352 64]]],G 35446784 64],C 0,C 1,L 16777184 1073739776 30 [0,30,52,42,65,58,0,0],B]
private def cuts19 : List State := [(34,13631383,20282409603651670423947251286016,[13631383,524287,11,61,4327,155383,1048447]),(34,4194271,81129638414606681695789005144064,[4194271,524287,13,11,61,4327,155383,1048447])]
private theorem valid19 : Valid 35 1048447 2535301200456458802993406410752 [1048447,155383,4327,61,11,13,131071,524287] := by
  refine checkTree_sound (cuts := cuts19) ?_ cert19 35 1048447 2535301200456458802993406410752 [1048447,155383,4327,61,11,13,131071,524287] (by decide +kernel)
  intro s hs
  simp only [cuts19, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid17
  · exact valid18

private def cert20 : Cert := P 5766463 32 [P 7995391 32 [G 5766464 64]]
private theorem valid20 : Valid 35 4039957 39614081257132168796771975168 [4039957,4327,61,11,8191,131071,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert20 35 4039957 39614081257132168796771975168 [4039957,4327,61,11,8191,131071,524287] (by decide +kernel)

private def cert21 : Cert := P 5766463 4 [P 31981567 2 [G 16159832 64,N 255850591 1 [G 177758108 64,G 67108352 64,B,B,G 175898624 64,P 92274421 32 [G 67108352 64],B,P 177758107 8 [N 2147205121 1 [G 92274422 64,P 536866807 8 [P 2199006445567 12 [B,B]]],P 177758107 12 [P 2147477503 24 [P 2147483647 12 [P 4537188223 8 [P 4537188223 24 [N 1456194418687 1 [B]],G 2147483648 64],P 4537188223 8 [P 4537188223 24 [P 70368206127103 8 [G 580760092543 12]],G 2147483648 64],G 2147477504 64],G 2147477503 16,B,G 2147477503 16],B],G 67108352 64],B,P 175898623 12 [P 255850591 8 [G 92274422 64,P 536866807 8 [N 4537188223 1 [G 4093140992 64,G 2046820352 64,P 4093140991 8 [P 4537188223 24 [P 16767552315391 2 [U 4537188224 64]],P 4537188223 24 [G 4093140992 64]],G 2147483648 64]]],G 67108352 64]],P 18741007 24 [G 13631384 64,G 16159832 64],G 25985024 64,P 37486591 12 [P 37486591 24 [P 67108351 12 [P 92274421 32 [P 129278647 32 [G 92274422 64]],P 129278647 16 [P 129278647 16 [P 2068458367 2 [G 129278648 64],P 536866807 8 [P 2147483647 3 [G 536866808 64],P 4537188223 24 [P 4537188223 24 [P 1047843897367 4 [U 4537188224 64],P 1047843897367 2 [G 580760092543 16,B]],B,B,G 2147483648 64]]],G 67108352 64]],P 64639327 32 [G 37486592 64,P 67108351 32 [G 64639328 64]],P 67108351 16 [G 35446784 64]],P 35446783 24 [P 46137211 16 [P 738197503 3 [N 1744817023 1 [G 1744817023 3]]]],G 18741008 64,P 46137211 16 [G 35446784 64],G 35446784 64],G 18741008 64,P 35446783 8 [P 35446783 24 [N 1744817023 1 [G 35446784 64]],G 25985024 64,P 67108351 12 [G 35446784 64,P 67108351 24 [P 129278647 16 [P 536866807 8 [G 129278648 64]]]],P 258557311 2 [N 2147477503 1 [P 2147477503 24 [N 2147483647 12 [U 2147477504 64]]],B,B,G 109051904 64,P 258557311 16 [G 109051904 64]],P 64639327 24 [G 35446784 64],P 255852511 32 [B,N 2147477503 1 [B,G 255852512 64],B,B,B,G 109051904 64,M 436206367 3489650936 36 [217,0,236,0,0,25,0] [G 258557312 64,P 2147483647 3 [B,G 2147477504 64,P 5091590143 6 [P 5091590143 24 [G 2147483648 64],G 2147483648 64]],P 536866807 24 [P 1023410041 32 [P 1843232767 16 [G 1023410042 64]],P 536866807 32 [P 1023410041 32 [P 2147483647 12 [P 5091590143 12 [G 2147483648 64]]]],P 2147477503 6 [G 536866808 64,P 2147477503 12 [P 2147483647 24 [G 2147477504 64],P 261992970751 2 [P 261992970751 8 [U 2147483648 64],P 32749121311 2 [B,B],U 2147483648 64]]],P 2147477503 12 [G 536866808 64,P 2147477503 12 [G 1023410042 64,P 2147483647 12 [G 2147477504 64,P 3686465527 16 [P 3686465527 32 [P 5091590143 24 [G 3686465528 64]],G 2147483648 64]]]]]]]],G 13631384 64,C 0],G 4194272 64,C 1,C 2,B,C 3]
private def cuts21 : List State := [(34,4194271,1267650600228229401496703205376,[4194271,8191,13,11,61,4327,155383,1048573]),(35,851863,158456325028528675187087900672,[851863,155383,4327,61,11,131071,524287]),(35,1048447,2535301200456458802993406410752,[1048447,155383,4327,61,11,13,131071,524287]),(35,4039957,39614081257132168796771975168,[4039957,4327,61,11,8191,131071,524287])]
private theorem valid21 : Valid 36 524287 19807040628566084398385987584 [524287,131071,8191,13,11,61,4327,155383] := by
  refine checkTree_sound (cuts := cuts21) ?_ cert21 36 524287 19807040628566084398385987584 [524287,131071,8191,13,11,61,4327,155383] (by decide +kernel)
  intro s hs
  simp only [cuts21, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact valid15
  · exact valid16
  · exact valid19
  · exact valid20

private def cert22 : Cert := P 4039957 2 [B,P 4194271 6 [P 738197503 16 [B,B,B,B],P 35446783 24 [B,P 46131667 16 [G 35446784 64],B,G 13631384 64,B],B,P 5766463 32 [G 4194272 64],B],P 4194271 8 [P 7995391 8 [P 71458693 32 [P 536866807 8 [G 71458694 64],B,B,P 2147483647 12 [B,P 2147483647 24 [P 4798275583 6 [P 5091590143 24 [G 4798275584 64]]]],B,P 255850591 8 [G 71458694 64,P 2046820351 2 [G 536866808 64,B]]],P 31981567 8 [G 8446304 64,P 33554167 12 [P 35446783 24 [G 33554168 64]]]]],G 851864 64,P 4039957 16 [G 2096894 64],B,C 0]
private def cuts22 : List State := [(36,524287,19807040628566084398385987584,[524287,131071,8191,13,11,61,4327,155383])]
private theorem valid22 : Valid 37 155383 37778931862957161709568 [155383,4327,61,11,13,8191,131071] := by
  refine checkTree_sound (cuts := cuts22) ?_ cert22 37 155383 37778931862957161709568 [155383,4327,61,11,13,8191,131071] (by decide +kernel)
  intro s hs
  simp only [cuts22, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid21

private def cert23 : Cert := P 585727 12 [P 585727 24 [P 4194271 6 [G 585728 64,P 4194271 8 [G 4194271 16,P 31981567 16 [P 71458693 32 [P 636452863 3 [N 4537179697 1 [P 4537179697 8 [P 4537179697 12 [P 274842779647 8 [G 4537179698 64]],G 2147483648 64],G 1073733344 64,G 2147483648 64],B],B,B,P 636452863 3 [N 2147483647 2 [G 636452864 64]],P 636452863 3 [B,B],B],P 67108351 8 [G 16777184 64],P 35446783 12 [P 67108351 12 [G 35446784 64,N 636452863 1 [N 2147483647 1 [B,G 636452864 64],G 67108352 64]],P 67108351 16 [G 35446784 64]],G 16777184 64,B]]],P 4194271 6 [G 585728 64,P 4194271 6 [P 35446783 24 [B],B],P 4194271 8 [G 1048574 64,P 35446783 24 [B,P 63963007 16 [G 35446784 64],B]]],P 1048573 32 [P 4194271 8 [G 1048574 64]]],P 851863 12 [P 4194271 6 [G 851864 64,P 4194271 12 [G 2096894 64],P 13631383 32 [B,B,B,P 32319871 8 [G 19800248 64,P 33554167 32 [P 39600493 32 [P 63963007 32 [G 39600494 64]],G 32319872 64]]]],P 7995391 32 [B,P 19800247 12 [M 19800247 475205928 30 [4,0,99,0,0,60] [P 33554167 24 [P 39600493 32 [P 636452863 3 [G 39600494 64]],G 32319872 64]]],B,B],P 4194271 8 [G 1048574 64,P 4194271 12 [P 31981567 2 [P 33554167 64 [P 636452863 3 [G 33554168 64],B],G 7995392 64]],P 4194271 12 [L 4194271 100662504 36 [0,6827,31403,4210,15824,0,0],M 7995391 63963128 30 [0,0,90,235,0,0,0] [P 19800247 12 [M 19800247 475205928 36 [248,0,6363,0,0,0,3807] [P 33554167 24 [P 39600493 32 [P 636452863 3 [G 39600494 64]],G 32319872 64]]],P 67108351 32 [P 255850591 4 [P 2147477503 24 [B,P 16372540543 2 [P 16372540543 8 [G 2147483648 64],N 68718952447 1 [P 68718952447 2 [G 68718952447 32],G 2147483648 64],G 2147483648 64],B,P 68718952447 6 [B,G 2147483648 64],G 2046820352 64,B],G 511703623 8,B],G 30804878 64,G 32319872 64,P 636452863 2 [G 67108352 64],P 109051903 16 [G 67108352 64,P 2147477503 12 [N 2147483647 32 [B,N 2199006445567 1 [U 2147483648 64]]]],B,P 1744817023 16 [P 1744817023 16 [N 2147483647 16 [U 2147483647 64]],B,P 2046820351 16 [G 1744817024 64]],B]]]]],P 585727 32 [P 851863 32 [P 1048573 32 [P 2096893 32 [G 1048574 64]]]],C 0,P 851863 32 [G 585728 64]]
private def cuts23 : List State := [(37,155383,37778931862957161709568,[155383,4327,61,11,13,8191,131071])]
private theorem valid23 : Valid 38 131071 4722366482869645213696 [131071,8191,13,11,61,4327,19423] := by
  refine checkTree_sound (cuts := cuts23) ?_ cert23 38 131071 4722366482869645213696 [131071,8191,13,11,61,4327,19423] (by decide +kernel)
  intro s hs
  simp only [cuts23, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid22

private def cert24 : Cert := P 524287 2 [P 585727 16 [P 585727 24 [P 585727 32 [P 1048573 32 [P 7995391 4 [G 7995391 8]]],P 585727 32 [P 4039957 8 [G 585728 64,P 4039957 8 [P 35446783 24 [G 23065724 64,P 35446783 24 [G 23065724 64],B],B]],P 1048573 32 [P 16777183 2 [G 1048574 64]]],P 1048573 32 [G 585728 64]],P 851863 12 [P 851863 32 [P 4039957 8 [G 4039957 16,P 16777183 3 [B],P 16159831 4 [P 19800247 6 [G 16777184 64,P 63963007 16 [G 16777184 64],B],G 4039958 64,B]]],P 4039957 4 [B,B,B],P 1048573 32 [G 851864 64,P 2096893 32 [P 4039957 16 [G 2096894 64]]]],P 585727 32 [P 851863 32 [G 585728 64]],G 524288 64],P 524287 16 [P 524287 24 [G 524222 64,N 524287 32 [N 19800247 1 [G 1048573 32]]],G 499712 64],P 900007 8 [P 900007 16 [P 7995391 4 [G 900008 64,P 7995391 4 [B,B]],P 63963007 8 [U 900008 64,N 23065723 1 [B,B],P 16777183 2 [B,B]],P 1048573 32 [P 7995391 6 [G 1048574 64]]],P 900007 32 [P 1048447 32 [P 1048573 32 [P 2096893 32 [G 1048574 64]]]],N 5766463 1 [B,P 7995391 8 [G 2096894 64],B,P 5766463 8 [B],P 230402047 32 [B,B,G 79200704 64,P 2147483647 32 [P 5091590143 16 [G 2147483648 64],P 5091590143 16 [P 5091590143 16 [G 2147483648 64],G 2147483648 64],P 5091590143 8 [P 5091590143 64 [P 166840907614207 8 [B]],G 2147483648 64]],B,B,B,G 175898624 64,B,B]],P 1048447 32 [G 900008 64],P 5766463 32 [P 7995391 32 [P 31981567 8 [P 33554167 12 [G 15990782 64]]],B,B,B,B,B,B]],B,P 1048447 6 [P 4466131 3 [P 4466131 6 [B],P 4466131 6 [G 4466131 12]],P 636452863 4 [G 2096893 32,B,P 16777183 32 [B,B]],P 4466131 32 [B,P 738197503 16 [B,B,B,B,B],B,B],G 524288 64,B],G 499712 64,B,B,P 524221 32 [P 524287 32 [G 524222 64]],C 0]
private def cuts24 : List State := [(38,131071,4722366482869645213696,[131071,8191,13,11,61,4327,19423])]
private theorem valid24 : Valid 39 19423 36028797018963968 [19423,4327,61,11,13,8191] := by
  refine checkTree_sound (cuts := cuts24) ?_ cert24 39 19423 36028797018963968 [19423,4327,61,11,13,8191] (by decide +kernel)
  intro s hs
  simp only [cuts24, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid23

private def cert25 : Cert := P 31231 8 [P 190387 2 [B,G 131072 64,B],P 131071 4 [P 146407 8 [B,B,P 499711 16 [G 146408 64]],P 155383 8 [B,P 499711 16 [G 155384 64]],U 31232 64],M 36607 1171424 24 [187,859,724,39,0] [G 31232 64],M 101503 406012 20 [3,0,10,0,0,0] [P 585727 32 [N 7995391 1 [N 27257983 1 [G 19886534 64,G 19800248 64,B],P 16777183 2 [B,P 16777183 24 [G 15990782 64]]],B,B,B,M 585727 18743264 24 [0,0,0,54,3,0] [P 1048573 32 [P 5252977 8 [G 1048574 64],P 5252977 6 [G 1048574 64]]],B,B,P 7995391 3 [P 11110501 2 [P 11110501 3 [G 11110501 6]],G 524288 64],B,B,P 720763 32 [G 585728 64],C 0],G 63128 64,C 1,G 36608 64,B,P 131071 16 [P 262111 24 [G 131072 64],P 262111 12 [G 131072 64]],P 190387 8 [P 262111 24 [P 427327 16 [P 524221 32 [G 427328 64]]],P 1048447 2 [P 5252977 3 [P 5252977 6 [P 5252977 6 [G 1048574 64]],G 524288 64],G 524288 64,P 4194271 32 [P 5252977 12 [P 35446783 3 [P 35446783 64 [G 33554168 64,B],G 5252978 64],G 4194272 64],B,B]],P 262111 12 [G 190388 64,P 524287 16 [P 1048447 8 [P 4194271 3 [P 4194271 6 [P 16777183 32 [B,P 33554167 8 [P 2147483647 6 [G 33554168 64]]]],P 4194271 8 [G 1048574 64]],G 524288 64],P 524287 24 [G 524222 64]]],L 131072 8388608 24 [4,124,0,2,168,0,0]]]]
private def cuts25 : List State := [(38,131071,295147905179352825856,[131071,607,13,11,61,4327,16381]),(39,19423,36028797018963968,[19423,4327,61,11,13,8191])]
private theorem valid25 : Valid 41 4327 137438953472 [4327,61,11,13,607] := by
  refine checkTree_sound (cuts := cuts25) ?_ cert25 41 4327 137438953472 [4327,61,11,13,607] (by decide +kernel)
  intro s hs
  simp only [cuts25, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid14
  · exact valid24

private def cert26 : Cert := P 131071 12 [P 146407 24 [G 138494 64,P 524287 16 [G 146408 64,P 524287 16 [P 4194271 2 [G 524288 64]]]]]
private theorem valid26 : Valid 37 31231 18446744073709551616 [31231,16381,541,607,18301] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert26 37 31231 18446744073709551616 [31231,16381,541,607,18301] (by decide +kernel)

private def cert27 : Cert := P 69247 16 [P 264007 4 [G 155384 64,P 524287 8 [N 7995391 1 [B,B,B,B],P 2215903 4 [B,P 63963007 24 [B,G 33548288 64,B],P 31975711 24 [G 31975711 32,B,B,P 255852511 2 [P 636452863 24 [B,B],G 33548288 64,P 636452863 24 [B,P 636452863 24 [G 511705022 64]]]]],G 499712 64,P 2215903 4 [P 33548287 12 [P 149921791 24 [P 149921791 64 [P 4538169343 16 [P 4538169343 24 [P 5091590143 24 [G 4538169344 64]],B,B,G 2147483648 64]],P 149921791 24 [G 127926014 64]],B],P 16777183 2 [B,P 33548287 64 [G 31975712 64,G 31981568 64,P 255852511 32 [B,B,P 2147483647 4 [P 2147483647 6 [P 2147483647 12 [P 4538169343 12 [G 2147483648 64]]]],B],P 142894207 6 [G 31975712 64,P 149921791 12 [G 149921791 64],G 33548288 64]],G 7995392 64]],P 4194271 32 [B,B,B,P 7995391 16 [G 4194272 64],B,B]],B,P 264007 32 [P 524287 16 [P 528013 32 [P 1048573 32 [G 528014 64]],G 499712 64]],P 264007 24 [P 524287 16 [P 4194271 2 [B,P 17724241 24 [G 4431872 64,P 17724241 12 [P 2147483647 4 [G 141819872 64,P 145196957701 32 [B,B,P 580894195711 12 [U 145196957702 64],B,B,B,B,B],B,B]],B],P 16777183 2 [B,G 4224128 64,P 16777183 16 [P 33548287 12 [P 33548287 24 [P 67108351 16 [G 33548288 64]],G 16777184 64]],G 7995392 64,P 17724241 12 [P 33554167 64 [P 2147483647 6 [G 1073733343 2,P 2147483647 12 [B]],P 2147483647 12 [G 33554168 64]],P 17724241 24 [P 33548287 24 [G 17724242 64,P 33554167 32 [P 2147483647 8 [P 5091590143 16 [P 5091590143 12 [P 580787929087 3 [G 580787929087 8]],G 2147483648 64]],P 2147483647 12 [G 33554168 64]]],P 33548287 32 [G 17724242 64]],P 141819871 2 [P 141819871 6 [P 285786463 6 [L 141819872 9076471808 36 [0,0,11,450,0,0,113]],P 141819871 64 [B],P 141819871 64 [B,B],P 285786463 6 [G 141819872 64,B]],P 141819871 12 [G 33554168 64],P 141819871 12 [G 33554168 64],P 141819871 12 [G 33554168 64,P 141819871 12 [P 1073733343 2 [G 141819872 64]]],B,G 33554168 64],G 16777184 64]]],P 528013 32 [P 1048573 32 [P 4194271 8 [P 33548287 2 [P 33554167 8 [G 33548288 64]]]]],G 499712 64],P 524287 16 [P 528013 32 [P 1048573 32 [P 4194271 8 [G 4194271 16]]],G 499712 64]]],C 0]
private def cuts27 : List State := [(37,31231,18446744073709551616,[31231,16381,541,607,18301])]
private theorem valid27 : Valid 38 18301 36028797018963968 [18301,607,61,541,16381] := by
  refine checkTree_sound (cuts := cuts27) ?_ cert27 38 18301 36028797018963968 [18301,607,61,541,16381] (by decide +kernel)
  intro s hs
  simp only [cuts27, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid26

private def cert28 : Cert := P 528991 12 [P 4194271 2 [B,P 4194271 12 [N 67108351 1 [B],B],B,P 9352183 8 [G 4194272 64],B],P 1048447 24 [P 1048573 32 [P 1169023 32 [P 2096893 32 [G 1169024 64]]]],P 1169023 12 [P 1169023 24 [P 4194271 8 [P 33855391 2 [P 67108351 2 [B],G 4194272 64,B],P 9352183 8 [G 4194272 64]],P 4194271 8 [P 7995391 8 [P 31981567 8 [G 7995392 64],B],B,P 7995391 8 [P 16777183 12 [P 16777183 24 [G 15990782 64,P 16777183 32 [P 33554167 24 [G 16777184 64]]],G 9352184 64]]]],P 1169023 24 [P 2115961 32 [P 4194271 16 [G 2115962 64]]],P 1169023 24 [P 4194271 6 [P 9352183 8 [G 4194272 64],B],P 4194271 8 [N 42109063 1 [G 4194272 64,B],P 9352183 8 [P 16777183 12 [G 9352184 64]]]],P 1169023 24 [P 4194271 16 [G 1169024 64],P 4194271 8 [P 16777183 4 [P 67108351 2 [B,G 16777184 64],G 4194272 64,B],P 9352183 8 [G 4194272 64],N 67108351 1 [G 4194272 64,B,B]]]],P 4194271 2 [P 4194271 12 [G 2096894 64,P 7995391 8 [G 4194272 64,P 9352183 12 [P 31981567 8 [G 31981567 16,P 33554167 12 [P 149634943 6 [G 33554168 64],N 568328191 1 [B,G 336870344 64,G 255852512 64,B]]],P 15990781 32 [G 9352184 64]]]],B,P 4194271 8 [B,P 149634943 24 [B,G 149634943 24,B],B],N 17758087 1 [G 4194272 64,B,B,B],G 1169024 64,P 7995391 4 [B,G 4194272 64,P 255850591 32 [P 336870343 24 [P 511701181 32 [G 336870344 64]],B,B,B,B,P 2046820351 2 [P 2046820351 16 [P 4563865783 8 [G 2147483648 64],G 1083243368 64,P 4093140991 8 [P 5091590143 12 [P 8187265783 16 [G 5091590144 64]],P 37382624636743 4 [N 70368206127103 1 [B],G 37382624636743 2,B],P 5091590143 24 [G 2147483648 64],G 2147483648 64],G 1023408224 64],G 1023408224 64,G 1083243368 64,G 570483224 64,P 2147483647 8 [P 4563865783 8 [N 2199006445567 1 [U 4563865784 64]],P 8187265783 8 [G 2147483648 64],U 2046820352 64,M 4093140991 32745127928 42 [0,0,1612,0,0,0] [B,B,P 16767552315391 2 [B],P 65490255871 2 [U 9127731584 64,G 70368206127103 12]]],P 2046820351 16 [P 4563865783 8 [G 2147483648 64],G 1023408224 64],B],B,B],B,B]],P 1048447 32 [P 1057981 32 [P 1169023 32 [P 1169023 32 [P 2096893 32 [P 4194271 16 [P 4194271 24 [P 9352183 12 [G 4194272 64]],G 2115962 64]]],P 2096893 32 [P 2115961 32 [G 2096894 64]]],G 1048574 64]]]
private theorem valid28 : Valid 37 131071 18889465931478580854784 [131071,9133,61,271,8191,19423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert28 37 131071 18889465931478580854784 [131071,9133,61,271,8191,19423] (by decide +kernel)

private def cert29 : Cert := P 19423 12 [P 31231 16 [P 34687 32 [P 73063 24 [G 34688 64]]],P 31231 16 [P 34687 24 [G 31232 64,P 131071 8 [P 155383 12 [G 131072 64],P 155383 12 [P 17759743 2 [B,G 1048573 32,B],G 131072 64]]],P 34687 32 [P 131071 12 [G 34688 64]],P 131071 4 [G 73064 64,P 131071 12 [P 1048447 2 [B,P 1169023 12 [N 17759743 1 [G 1169024 64,B],P 16777183 2 [P 17759743 3 [B],G 1169024 64]],P 1048573 32 [P 1169023 32 [G 1048574 64]],B],P 262111 16 [G 131072 64]],P 131071 16 [P 262111 16 [P 499711 16 [G 262112 64]]],P 524287 2 [P 528991 16 [P 1048447 24 [G 524288 64],P 528991 24 [P 1169023 24 [P 1169023 24 [P 2115961 32 [P 9352183 8 [G 2115962 64]]],P 1169023 24 [P 7995391 8 [G 1169024 64],P 16777183 2 [B,P 149634943 24 [B,B],B]]],P 1169023 24 [P 1169023 24 [P 16777183 2 [B,B]],P 1169023 24 [N 63963007 1 [G 1169024 64]]],P 1048573 32 [P 1169023 24 [P 2115961 32 [P 9352183 8 [G 2115962 64]],P 1083373567 12 [G 1169024 64,P 33855391 2 [G 2115962 64,P 149634943 24 [B,N 2147477503 1 [G 149634944 64],B]]]]]],P 1048447 32 [P 1048573 32 [P 1057981 32 [P 1169023 32 [P 2096893 32 [G 1169024 64]]]]]],P 524287 24 [G 524222 64,P 524287 32 [G 524222 64]],P 1048447 8 [P 1169023 12 [P 1169023 24 [P 16777183 2 [N 636452863 1 [B],G 1169024 64]],P 1169023 24 [G 1048574 64]],P 1169023 8 [P 2096893 32 [P 9352183 8 [G 2096894 64]],B,P 16777183 2 [B,P 149634943 12 [B,G 149634943 6],B]],G 524288 64],B,G 499712 64,B,P 1048447 64 [P 149633023 3 [P 33855391 2 [B],P 149633023 6 [B,B]],B,N 17758087 1 [N 63963007 1 [B,G 42109064 64],B],B,B,P 7995391 4 [P 31981567 2 [P 17758087 24 [P 42109063 24 [G 17758088 64]],G 17758088 64],P 31981567 2 [B,P 42109063 12 [P 42109063 24 [P 149633023 6 [G 42109064 64]],G 16777184 64],G 16777184 64,B],B],B],C 0],P 528991 32 [B,B,B,P 1169023 24 [P 1169023 24 [G 1048574 64]],B,B,P 1048573 32 [P 1169023 24 [P 2115961 32 [G 1169024 64],P 1169023 32 [P 2115961 32 [P 9352183 8 [P 19886533 6 [G 9352184 64]]]]]],B]]]]
private def cuts29 : List State := [(37,131071,18889465931478580854784,[131071,9133,61,271,8191,19423])]
private theorem valid29 : Valid 41 4567 274877906944 [4567,61,271,607] := by
  refine checkTree_sound (cuts := cuts29) ?_ cert29 41 4567 274877906944 [4567,61,271,607] (by decide +kernel)
  intro s hs
  simp only [cuts29, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid28

private def cert30 : Cert := P 1951 16 [P 19423 2 [B,P 524287 32 [N 11091103 1 [B,B,P 11091103 3 [B]],B,P 3995647 4 [P 3995647 8 [P 255721471 4 [G 1272971263 3]]],P 3995647 4 [P 3995647 8 [P 255721471 4 [P 299367391 32 [P 511442941 32 [G 299367392 64]],B,B]]],B,B,B,B,B],C 0,G 8192 64]]
private def cuts30 : List State := [(41,4567,274877906944,[4567,61,271,607])]
private theorem valid30 : Valid 43 571 1073741824 [571,61,19,271] := by
  refine checkTree_sound (cuts := cuts30) ?_ cert30 43 571 1073741824 [571,61,19,271] (by decide +kernel)
  intro s hs
  simp only [cuts30, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid29

private def cert31 : Cert := P 262111 3 [P 524287 6 [G 262112 64,P 524287 16 [P 1526263 8 [P 1526263 16 [P 1994623 16 [P 1994623 32 [P 2147477503 8 [U 1994624 64]],G 1526264 64]],P 1526263 16 [G 1048574 64]]],P 1048447 8 [P 1994623 6 [G 1526264 64,P 4194271 12 [G 2096894 64,P 4194271 24 [N 67108351 1 [G 4194272 64]],P 4194271 16 [N 67108351 1 [B,P 255311743 24 [B]],N 67108351 1 [N 2147483647 1 [G 33554168 64]]]],B,P 16777183 2 [B,P 33554167 8 [G 16777184 64],B,B,B]],P 1994623 8 [P 1994623 16 [B],P 4194271 8 [P 4194271 16 [P 34214833 3 [G 33554167 8]],G 1994624 64]],G 1048447 32]],B,B,G 190784 64,M 1620631 51860192 30 [512,290,0,0,0,1242] [G 1526228 64,P 5766463 8 [P 7214887 16 [G 5766464 64],P 27348991 32 [B,B,P 230876383 2 [B,P 230876383 6 [G 218791928 64],G 46131668 64]]],P 17759743 3 [G 1994624 64,N 1272971263 1 [B]],P 3607447 16 [G 2096894 64,P 12965047 8 [P 27348991 4 [G 17759744 64,P 27348991 24 [P 92263291 12 [G 27348992 64]]]],P 3607447 32 [P 17759743 6 [P 92263291 32 [P 255311743 64 [P 2147483647 6 [U 255311744 64]]]]],P 109038487 12 [P 1272971263 4 [B,B],P 51860197 2 [B],G 2096894 64]],B,P 9943873 3 [P 255311743 12 [G 42110018 64,B,B],B],B,B,B,B,P 17759743 24 [L 16777184 1073739776 30 [0,118,0,90,17,0,0],B,B,B,P 17759743 32 [G 16777184 64],B,B,P 636484417 4 [B,B,G 27348992 64,P 738196051 16 [B]],B,P 17759743 16 [P 42110017 24 [G 17759744 64]],B,B],B],P 1048447 32 [B,P 1994623 16 [P 9943873 6 [G 1994624 64],P 16777183 3 [G 2096894 64,P 16777183 6 [B],B]],B],B,M 405157 6482512 20 [0,2,4,4,0,0,1] [P 450943 32 [G 405158 64,G 427328 64],P 405157 24 [P 524221 32 [G 405158 64]]]]
private theorem valid31 : Valid 40 15583 18014398509481984 [15583,607,271,13,11,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert31 40 15583 18014398509481984 [15583,607,271,13,11,8191] (by decide +kernel)

private def cert32 : Cert := P 524287 24 [P 7685833 24 [B,B,B,G 3241472 64,B,B,B,B],B,B,P 1048447 12 [P 1272971263 3 [P 1272971263 6 [B],P 16777183 2 [B]],G 524288 64],B,B,P 810367 16 [P 810367 32 [P 1048573 32 [P 1620733 32 [G 1048574 64]]],G 524288 64],B,P 1048447 8 [G 851864 64,B,P 1620733 32 [P 4194271 12 [G 2096894 64,P 4194271 24 [P 12965863 8 [P 33554167 8 [G 12965864 64]]]]],B,P 3241471 8 [P 4194271 16 [P 9943873 16 [G 4194272 64]],P 9943873 4 [P 3705477631 32 [P 50008591207 2 [B,B],B,G 2545937672 64,B,B,B,B,G 2545923104 64,P 618367985887 8 [B,G 68718952448 64,P 1099503239167 32 [B,B],N 3200165249023 1 [G 1099503239168 64,B],B],P 20367540223 6 [G 53108178943 4,B,B],B,B,P 20367540223 6 [B,P 68718952447 32 [G 53108178944 64],B]],P 16777183 12 [G 16777183 32],B,B],P 9459487 4 [G 9459487 24,B],P 7685833 8 [P 13631383 8 [G 7685834 64,P 16777183 32 [P 18918973 32 [G 16777184 64]],P 67108351 3 [B,G 16777184 64],P 33554167 8 [P 983786623 8 [B,G 33554168 64],P 109051903 4 [P 436204183 2 [B,U 109051904 64],P 436204183 2 [B,U 109051904 64,B],G 33554168 64],G 16777184 64]],G 4194272 64,P 16777183 12 [G 4194272 64],B]]]]
private theorem valid32 : Valid 40 11923 2251799813685248 [11923,607,13,487,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert32 40 11923 2251799813685248 [11923,607,13,487,8191] (by decide +kernel)

private def cert33 : Cert := P 3607447 8 [P 13631383 4 [B,P 18918001 12 [P 46137211 4 [G 33554168 64,P 46137211 24 [P 738197503 2 [P 1073733343 2 [G 92274422 64]]]]],P 17759743 8 [P 46137211 64 [L 33554168 2147466752 36 [64,0,151,2850,0,0,0],P 142624723 6 [P 636452863 4 [N 2147483647 32 [P 137437872127 4 [G 2147483648 64]]],P 1073733343 32 [B,P 2147477503 24 [G 1073733344 64],B,P 2147477503 16 [G 1073733344 64],P 2147477503 16 [N 2147483647 16 [P 549686607871 2 [P 549686607871 4 [U 2147483648 64],U 2147483648 64],U 2147477504 64],G 2147477503 24]]]]],L 17759743 213116916 30 [54,93,37,26,0,110,0,0]],B,G 3241472 64,P 25931743 2 [B,B,G 17759744 64,P 33554167 8 [N 636452863 1 [P 636452863 2 [B],P 2147483647 16 [B,G 875122688 64,P 2281993471 16 [P 6638526463 64 [P 137437872127 16 [B]],P 6638526463 64 [P 137437872127 16 [B]],G 2147483648 64],G 738196052 64,G 738197504 64,B],G 33554168 64],N 636452863 1 [P 636452863 2 [B],G 33554168 64],G 25931744 64],G 16777184 64,B],P 16777183 3 [P 16777183 24 [P 18918001 32 [G 16777184 64]],P 18918001 12 [P 33554167 32 [G 18918002 64],P 75672007 6 [P 351076351 2 [P 738197503 32 [P 1073733343 16 [N 2147483647 16 [U 2147483647 64]],B,P 1073733343 32 [G 738197504 64]],B,G 75672008 64,B],P 230876383 4 [G 33554168 64],P 230876383 4 [P 351076351 6 [P 636452863 16 [G 351076352 64],N 2147483647 32 [N 2147483647 16 [P 549686607871 2 [U 2147483648 64]],N 2147483647 16 [P 549686607871 2 [U 2147483648 64]],B,U 1073733344 64]],G 75672008 64,B],G 33554168 64]],B],P 4194271 16 [P 16777183 12 [G 4194272 64]]]
private theorem valid33 : Valid 36 524287 5070602400912917605986812821504 [524287,131071,19423,13,11,487,34687,262111] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert33 36 524287 5070602400912917605986812821504 [524287,131071,19423,13,11,487,34687,262111] (by decide +kernel)

private def cert34 : Cert := P 1526227 8 [M 3241471 25931768 30 [0,430,0,497,0,0,38] [B,P 23065723 2 [B,B,G 17759744 64,P 33554167 8 [P 33554167 32 [P 636452863 2 [P 1073733343 2 [G 636452864 64]]],N 636452863 1 [P 636452863 2 [B],P 636452863 2 [B,B],G 33554168 64],G 25931744 64]],P 18918001 3 [P 18918001 24 [G 14429774 64],P 23065723 8 [G 18918002 64,P 75672007 6 [P 351076351 2 [P 738197503 32 [P 1073733343 16 [N 2147483647 16 [P 274842779647 4 [U 2147483648 64]]],B,P 1073733343 24 [G 875122688 64,N 2147483647 16 [U 1073733344 64,N 2147483647 16 [N 16731054178303 1 [U 2147483648 64]]],N 2147483647 16 [U 1073733344 64]],P 1073733343 32 [G 738197504 64]],B,G 75672008 64,B],P 230876383 4 [G 33554168 64,P 2147483647 8 [G 230876384 64,B]],P 75672007 16 [P 230876383 8 [G 75672008 64]],G 33554168 64]]],P 4194271 16 [G 3241472 64],B],G 901862 64,B,P 13631383 24 [G 4194272 64,P 67108351 3 [P 636452863 6 [G 33554168 64]],B,B,B],P 1620733 32 [P 4194271 16 [G 1620734 64]],G 585728 64,C 0]
private def cuts34 : List State := [(36,524287,5070602400912917605986812821504,[524287,131071,19423,13,11,487,34687,262111])]
private theorem valid34 : Valid 37 262111 9671406556917033397649408 [262111,34687,487,11,13,19423,131071] := by
  refine checkTree_sound (cuts := cuts34) ?_ cert34 37 262111 9671406556917033397649408 [262111,34687,487,11,13,19423,131071] (by decide +kernel)
  intro s hs
  simp only [cuts34, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid33

private def cert35 : Cert := M 810367 6482936 24 [3,0,31,11,0,27,0] [P 5766463 32 [P 5766463 32 [P 17759743 12 [G 5766464 64]],N 64639327 1 [G 13631384 64,B,B,G 16159832 64,B],P 5766463 32 [P 33554167 8 [G 5766464 64]],B,B,B,B,B,B,P 5766463 32 [P 17759743 12 [P 33554167 8 [G 17759744 64]]],B,B,B,P 16159831 16 [G 5766464 64],B],P 1048447 16 [P 4194271 8 [G 4194271 16,P 16777183 3 [P 16777183 6 [P 35656063 6 [G 33554168 64,P 35656063 24 [P 636452863 3 [G 35656064 64]],P 35656063 24 [N 636452863 1 [N 2147483647 32 [P 1303294487647 12 [U 2147483648 64],P 37388092964863 4 [B,U 2147483648 64],B],N 2147483647 16 [U 636452864 64]],P 636452863 3 [G 35656064 64]]]],G 4194272 64,B]]],G 585728 64,P 4194271 3 [G 1526228 64,P 4194271 12 [G 2096894 64,P 4194271 16 [N 67108351 1 [P 636452863 6 [G 33554168 64]]]],B,P 16777183 32 [B,P 17759743 12 [P 636452863 8 [B,N 2147483647 24 [B,P 137437872127 4 [G 2147483648 64]],G 33554168 64],P 33554167 32 [G 17759744 64]],G 16777183 16,B,B]],P 1048447 16 [G 901862 64,G 851864 64,P 3607447 8 [G 1048574 64,P 4194271 12 [P 17759743 3 [P 33554167 8 [N 636452863 1 [G 33554168 64]]]],P 4194271 12 [P 16777183 3 [B,B,P 33554167 8 [P 230876383 2 [B,B,G 230876383 8],G 16777184 64],P 16777183 24 [G 14429774 64]],N 67108351 1 [P 33554167 8 [P 230876383 2 [B,G 230876383 8]],G 7214888 64]],P 3607447 16 [P 4194271 24 [G 3607448 64],P 13631383 4 [G 4194272 64,P 67108351 3 [P 636452863 6 [G 33554168 64]],P 32319871 64 [B,P 109051903 8 [G 67108352 64,P 2147477503 12 [P 2147477503 24 [N 2147483647 12 [N 22161541625473 1 [U 2147483648 64]]]]],N 636452863 1 [B],B]]]]],C 0,P 1048573 32 [P 1048573 32 [P 2096893 32 [G 1048574 64]],G 851864 64,P 1526227 32 [P 2096893 32 [G 1526228 64]],P 1526227 32 [P 1620733 32 [P 2096893 32 [P 4194271 24 [G 2096894 64],P 4194271 16 [G 2096894 64,P 4194271 24 [P 12965863 8 [G 12965863 16]]]],P 2096893 32 [G 1620734 64]],P 1620733 32 [G 1526228 64]],P 1048573 32 [P 2096893 32 [G 2096893 32]]]]
private def cuts35 : List State := [(37,262111,9671406556917033397649408,[262111,34687,487,11,13,19423,131071])]
private theorem valid35 : Valid 38 131071 302231454903657293676544 [131071,19423,13,11,487,8191,34687] := by
  refine checkTree_sound (cuts := cuts35) ?_ cert35 38 131071 302231454903657293676544 [131071,19423,13,11,487,8191,34687] (by decide +kernel)
  intro s hs
  simp only [cuts35, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid34

private def cert36 : Cert := P 524287 4 [P 524221 32 [N 524287 32 [U 524222 64]],G 263954 64,P 524287 16 [P 1048447 16 [G 524288 64],N 524287 24 [P 151343041 3 [G 1048573 32],N 2147483647 2 [P 2147483647 3 [B],P 16777183 2 [B]]]],P 524287 16 [P 4194271 2 [P 4194271 12 [G 2096894 64],B,B,P 16777183 32 [B,P 17758087 12 [P 33554167 32 [G 17758088 64]],B]],P 1048447 16 [P 1048573 32 [P 2096893 32 [P 4194271 16 [G 2096894 64]]]],P 4194271 3 [P 4194271 6 [P 4194271 8 [N 67108351 1 [P 2147477503 16 [B,G 1422035522 64,B,B,P 2147483647 12 [P 5688142087 24 [G 2147483648 64],P 2147483647 64 [N 137437872127 1 [G 2147483648 64]],P 137437872127 4 [N 137437872127 1 [B],U 137437872127 1],P 137437872127 4 [G 5688142088 64,B,B,B,B]],B,P 2147483647 16 [P 4085219953 32 [G 2147483648 64],P 4085219953 16 [P 4085219953 32 [G 2147483648 64],G 2147483648 64],P 16340961631 2 [G 4085219954 64,N 137437872127 1 [G 32681759623 64,B],P 16340961631 8 [P 274842779647 12 [G 32681759624 64]]]],P 2147483647 16 [G 2147477504 64]],G 42109064 64,G 18918002 64]]],P 4194271 4 [B,B],G 524288 64]]]
private theorem valid36 : Valid 39 36607 4611686018427387904 [36607,8191,487,271,19423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert36 39 36607 4611686018427387904 [36607,8191,487,271,19423] (by decide +kernel)

private def cert37 : Cert := P 262111 12 [P 524287 12 [P 810343 12 [P 810343 16 [P 4456891 6 [G 810344 64,P 336870343 4 [P 336870343 3 [B],B,B,B,G 23065724 64]],P 4456891 6 [G 1048574 64,P 16777183 3 [B]]],P 1526263 8 [P 103723903 8 [P 103723903 8 [B,B],U 1526264 64],P 2096893 32 [P 2147483647 8 [U 2096894 64]],B,P 16777183 2 [B,B,B,B]],P 1048447 32 [G 810344 64]],P 810343 12 [P 810343 16 [P 1526263 16 [G 810344 64,P 16777183 2 [N 636452863 1 [B],P 103723903 32 [B,B,B],G 1526264 64]],P 1526263 16 [G 1048574 64,P 1526263 32 [P 103723903 8 [U 1526264 64]]]],P 1048447 32 [G 810344 64]],P 524287 24 [G 524222 64],P 810343 8 [P 4194271 3 [P 4456891 6 [P 23065723 8 [G 4456892 64],B,B],G 810344 64,P 16777183 2 [B,P 16777183 12 [G 4456892 64],G 4456892 64,B]],P 4194271 32 [N 67108351 1 [G 4194272 64],P 103723903 32 [G 67108352 64,B,B,B],P 67108351 12 [B,G 33554167 64,B],B,B],P 67108351 24 [B,B,B,N 738197503 1 [G 67108352 64],B,B,B,B,B],P 1048573 32 [P 1048573 32 [P 2096893 32 [P 4194271 16 [G 2096894 64]]],P 2096893 32 [G 1048574 64]]]],G 190784 64,P 262111 32 [P 524287 16 [P 524287 24 [P 1526263 16 [G 524288 64]]]],P 262111 32 [P 524287 16 [P 4194271 3 [P 4194271 6 [P 4194271 8 [G 1048574 64]],G 524288 64],P 1048447 8 [P 4194271 32 [B,N 67108351 1 [P 2147483647 6 [B]],B],P 1526263 16 [P 4194271 16 [G 1526264 64],P 2096893 32 [P 4194271 16 [G 4194271 24],P 4194271 16 [N 67108351 1 [B,P 2147477503 6 [B]],N 67108351 1 [G 4194272 64]]]]]],P 524287 16 [P 1526263 8 [P 1526263 16 [P 1526263 16 [G 1048574 64]],G 524288 64]]]]
private theorem valid37 : Valid 39 50647 144115188075855872 [50647,8191,11,271,19423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert37 39 50647 144115188075855872 [50647,8191,11,271,19423] (by decide +kernel)

private def cert38 : Cert := P 155383 32 [P 262111 32 [P 450943 16 [P 524221 32 [G 450944 64]]]]
private theorem valid38 : Valid 39 85711 288230376151711744 [85711,8191,13,271,19423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert38 39 85711 288230376151711744 [85711,8191,13,271,19423] (by decide +kernel)

private def cert39 : Cert := M 202591 6482912 20 [0,8,10,0,4,0,0] [G 190784 64,M 202591 6482912 24 [0,0,64,0,155,123,3] [P 262111 32 [G 202592 64]]]
private theorem valid39 : Valid 39 131071 2361183241434822606848 [131071,8191,487,11,13,271,19423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert39 39 131071 2361183241434822606848 [131071,8191,487,11,13,271,19423] (by decide +kernel)

private def cert40 : Cert := P 190783 6 [L 155384 2486144 30 [0,7330,8873,9529,3035,0],P 524287 32 [P 3607423 4 [P 3607423 8 [P 16777183 2 [B,G 3607424 64]],P 3607423 6 [B,B],P 3607423 8 [G 1048574 64]],P 1048447 16 [P 1048573 32 [P 2096893 32 [P 3607423 16 [G 2096894 64]]]],B,P 3607423 2 [B,P 3607423 16 [N 92263291 1 [G 3607424 64]],B,B],P 5766463 32 [P 18918001 12 [G 5766464 64],B,B,B,B,P 18918001 12 [G 5766464 64,P 33554167 8 [G 18918002 64,B]],B]],P 524287 4 [M 524287 12582888 24 [0,0,52,17,0,0] [P 585727 32 [L 524288 33554432 30 [1984,0,3538,1279,0,56,0]],N 524287 32 [N 17759743 1 [G 524288 64]],P 524287 32 [P 901861 32 [P 1048573 32 [G 901862 64]]]],G 278564 64,G 342848 64,N 3607447 1 [B,G 851864 64,P 7214887 8 [P 7214887 8 [G 2096894 64]],G 1048448 64,B,P 3607447 8 [P 17759743 3 [U 3607448 64],P 16777183 32 [P 230876383 2 [N 636452863 1 [B],G 16777184 64],B,B],P 17759743 32 [G 16777184 64,B],P 16777183 3 [B,P 636452863 4 [G 16777184 64],B]],B],P 524287 24 [P 1526227 8 [P 1526227 16 [P 1526227 16 [P 17759743 3 [U 1526228 64]]],G 524288 64]],B,B,M 585727 9371632 24 [0,50,15,0,29,0] [P 1048447 16 [P 1048573 32 [P 2096893 32 [P 17759743 3 [G 2096894 64]]]],P 1526227 8 [G 1048448 64,B,P 5766463 4 [P 5766463 8 [U 2147477503 1],G 1526228 64,P 16777183 3 [P 17759743 6 [G 16777184 64],N 2147483647 1 [B,B],B]]],P 851863 24 [P 1048573 32 [G 851864 64,P 1048573 32 [P 2096893 32 [P 7214887 8 [N 115438207 1 [P 230876383 2 [B]]]]],P 2096893 32 [L 2096893 67100576 30 [0,0,531,88,0,992]]]],P 810367 16 [P 1526227 16 [G 585728 64,P 17759743 2 [G 1620734 64,P 25931743 3 [G 12965863 8]],G 901862 64,P 16159831 2 [B,N 64639327 1 [G 16159832 64,B,B,G 16777184 64],G 3607448 64,B,G 3241472 64,B,B,G 4039958 64]],N 17759743 1 [B,B],P 3607447 6 [G 901862 64,B,B],G 585728 64,P 1526227 16 [P 3241471 16 [L 1526228 97678592 24 [0,0,10,0,0,0]],P 16777183 2 [P 151343041 8 [G 17759744 64]],P 16777183 3 [G 1620734 64,P 16777183 4 [P 16777183 6 [G 12965864 64]],P 17759743 3 [B,B]],P 7214887 8 [G 1048574 64]]],P 1048447 32 [G 901862 64,G 851864 64,P 1048573 32 [P 1526227 32 [P 1620733 32 [G 1526228 64]]],G 585728 64]],C 0],C 1,C 2,C 3,C 4]
private def cuts40 : List State := [(38,131071,302231454903657293676544,[131071,19423,13,11,487,8191,34687]),(39,36607,4611686018427387904,[36607,8191,487,271,19423]),(39,50647,144115188075855872,[50647,8191,11,271,19423]),(39,85711,288230376151711744,[85711,8191,13,271,19423]),(39,131071,2361183241434822606848,[131071,8191,487,11,13,271,19423])]
private theorem valid40 : Valid 40 19423 18014398509481984 [19423,271,13,11,487,8191] := by
  refine checkTree_sound (cuts := cuts40) ?_ cert40 40 19423 18014398509481984 [19423,271,13,11,487,8191] (by decide +kernel)
  intro s hs
  simp only [cuts40, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39

private def cert41 : Cert := P 63127 8 [P 190783 4 [M 263953 3167436 24 [0,106,25,0,0] [P 524287 64 [B],G 190784 64,P 524287 16 [P 1526263 8 [P 1526263 16 [G 1048574 64]],P 720763 16 [P 1048573 32 [G 720764 64]],G 342848 64]],B,B,P 810367 32 [N 17759743 1 [B],P 3607447 6 [G 901862 64,P 16777183 2 [B,G 16777183 12,B]],B,P 17759743 16 [B,B,B,B],B,G 585728 64,B,M 810367 25931744 30 [0,0,2485,0,38] [P 3241471 8 [P 27257983 32 [P 33548287 16 [P 2147477503 8 [G 2147477503 12]],B,B,G 17759744 64],P 115438207 32 [B,B,B,B],B]],L 720764 46128896 24 [0,2,40,0,1],B,P 1526227 16 [G 1048574 64,P 3241471 12 [P 7214887 8 [P 151351807 32 [B,P 875006281 8 [G 151351808 64],B]],P 16777183 3 [P 42110017 2 [P 17759743 32 [P 42110017 24 [U 17759744 64]],U 17759744 64,G 16777184 64],B],L 1048574 67108736 36 [0,10433,38304,0,5690,0]],P 9459487 3 [G 1048574 64],P 1620733 32 [G 1526228 64,P 17759743 3 [P 19886533 4 [P 318184543 32 [B,B,B]],G 1620734 64]],P 7214887 8 [G 1048574 64]],B],P 524287 64 [P 19886533 12 [P 16777183 2 [G 19886533 3]],B],P 427327 6 [P 810343 8 [G 720764 64,P 33548287 12 [G 810344 64,N 33548287 1 [G 16777184 64,B,B]],B,P 4456891 6 [G 1048574 64,P 16777183 2 [P 103723903 24 [P 875006281 24 [G 568328192 64,B],B],U 1048574 64],P 16777183 3 [G 1048574 64]],B],G 190784 64,P 720763 8 [P 4194271 6 [P 4194271 8 [G 1048574 64]],P 4194271 2 [G 1526264 64,B],P 1048573 32 [G 720764 64]]],P 450943 12 [G 131072 64],M 202591 6482912 24 [3,155,68,64,0,0,0] [G 190784 64]],G 50648 64,C 0,G 36608 64,B,C 1,G 28184 64,P 85711 24 [P 131071 24 [G 85712 64],G 36608 64,P 131071 24 [G 101294 64]],C 2]
private def cuts41 : List State := [(40,15583,18014398509481984,[15583,607,271,13,11,8191]),(40,11923,2251799813685248,[11923,607,13,487,8191]),(40,19423,18014398509481984,[19423,271,13,11,487,8191])]
private theorem valid41 : Valid 41 8191 562949953421312 [8191,487,11,13,271,607] := by
  refine checkTree_sound (cuts := cuts41) ?_ cert41 41 8191 562949953421312 [8191,487,11,13,271,607] (by decide +kernel)
  intro s hs
  simp only [cuts41, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid31
  · exact valid32
  · exact valid40

private def cert42 : Cert := P 278563 32 [P 810367 6 [P 35656063 8 [B],P 109051903 3 [B],B,B,U 585728 64,P 3241471 8 [G 1048574 64,P 16777183 2 [B],P 3618163 12 [P 12965863 8 [G 3618164 64],P 25931743 2 [G 3618164 64,B]]],B],B,P 2215903 32 [B,B,B,B,P 13697023 3 [P 12965863 8 [B],G 2215904 64],B,P 39845887 12 [N 89030503 1 [U 39845888 64]],M 13697023 438304736 30 [124,147,48,0,0,0] [B,B,P 142624723 24 [B,G 142624723 16,B],B,P 16777183 24 [P 39845887 16 [G 16777184 64],P 109576183 8 [G 16777184 64,P 109576183 8 [P 1843631743 8 [P 1843631743 3 [G 876609464 64]]]]],B],B],B,B,B,B,B,B,B,B,B,G 202592 64,B,B,P 1315711 4 [P 1315711 24 [P 3257017 16 [U 1315712 64]],B],B,P 585727 12 [P 1315711 12 [P 1315711 24 [G 1048574 64]],P 1315711 16 [G 1048573 32],P 1315711 8 [P 4194271 8 [P 4194271 16 [N 46137211 1 [G 4194272 64]],G 1315712 64]],P 810367 32 [G 585728 64]],B]
private theorem valid42 : Valid 42 541 4294967296 [541,19,13,11,487] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert42 42 541 4294967296 [541,19,13,11,487] (by decide +kernel)

private def cert43 : Cert := M 2287 27444 16 [4,48,0,0,0] [P 34687 32 [B,B,P 131071 6 [P 292351 6 [P 524287 16 [G 347168 64,G 292352 64]]],B],G 1664 64,P 28183 24 [G 19424 12,B,P 50647 12 [P 95383 8 [G 63128 64,P 405157 3 [G 155384 64,P 1620631 3 [P 12209023 2 [G 524288 64],P 4039957 32 [P 12965047 8 [G 12209024 64],B,P 12209023 8 [N 255311743 1 [G 12209024 64]],B],G 524288 64,B],P 524287 16 [G 405158 64,P 1620631 6 [P 4194271 6 [B],P 4039957 8 [P 4194271 16 [G 4039958 64,P 12965047 8 [P 2147477503 2 [P 13276209151 24 [B,G 5091590144 64,P 154582267303 32 [B,B,B],P 154582267303 32 [B,B]],B]],P 13631383 8 [P 33554167 8 [P 129278647 8 [G 33554168 64]],P 67108351 3 [B]]],G 1620632 64,G 1994624 64]]]]],P 95383 12 [P 101293 32 [P 131071 32 [G 101294 64]]]],P 34687 16 [P 131071 8 [P 18918001 4 [B,B,B,B,P 149921791 32 [B,B,N 2147483647 1 [P 8170488607 32 [M 8170488607 261455635424 36 [0,0,16,0] [P 43119680503 8 [P 614079655807 32 [B]]],P 43119680503 8 [G 8170488608 64],P 76759956991 32 [G 76759956991 32,B,B,B]]],P 568328191 8 [G 149921792 64],B],B],P 146407 12 [P 524287 16 [G 146408 64]]],N 131071 6 [B,P 524287 4 [P 1994623 4 [G 524288 64]],B],P 131071 8 [P 155383 12 [G 131072 64]]],B,B,M 28183 901856 20 [0,0,52,70,0] [P 36607 32 [G 28184 64,P 131071 16 [G 36608 64]]],C 0],C 1]
private def cuts43 : List State := [(41,8191,562949953421312,[8191,487,11,13,271,607]),(42,541,4294967296,[541,19,13,11,487])]
private theorem valid43 : Valid 43 487 2147483648 [487,11,13,19,271] := by
  refine checkTree_sound (cuts := cuts43) ?_ cert43 43 487 2147483648 [487,11,13,19,271] (by decide +kernel)
  intro s hs
  simp only [cuts43, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid41
  · exact valid42

private def cert44 : Cert := P 1663 8 [M 2287 27444 16 [26,11,48,0,0] [P 3343 32 [G 2288 64],N 31231 1 [P 69247 4 [B,G 37088 64,G 31232 64,B],B,B,P 69661 3 [G 37088 64,G 31232 64,B,B],P 31231 16 [G 16382 64]],P 4327 24 [G 3344 64,G 2684 64,P 8191 12 [G 4328 64,P 8191 24 [P 15607 16 [G 8192 64]]]],P 19423 2 [B,P 19423 24 [G 18302 64],B,P 19423 16 [P 69247 6 [P 69247 12 [P 155383 8 [P 524287 8 [P 720763 12 [P 4465471 2 [G 1756922197 8,B],G 524288 64],P 720763 12 [G 524288 64],P 720763 8 [P 4194271 32 [P 4465471 24 [P 17861887 12 [P 33548287 8 [P 33554167 16 [G 33548288 64]]]],B,B],P 17861887 24 [B,P 35723767 8 [P 636452863 12 [B,N 2147483647 24 [N 2147483647 12 [U 2147483647 64],U 636452864 64]],G 33548288 64],B,P 33554167 8 [N 636452863 1 [P 636452863 3 [N 2147483647 32 [N 693862862401 1 [U 2147483648 64],P 4947492632581 8 [B,B]]],G 33554168 64],B,P 33554167 32 [P 636452863 3 [G 33554168 64]],G 33548288 64],B],P 1048573 32 [G 720764 64]]],P 524287 16 [G 155384 64]]],G 19424 64]],B,P 131071 24 [P 343423 8 [G 131072 64],P 138493 32 [G 131072 64],B,P 131071 24 [P 343423 12 [N 524287 16 [U 343424 64],P 524287 16 [G 343424 64,P 4194271 2 [P 4194271 4 [B],P 4194271 8 [G 1048574 64]]]]],B,B],B,C 0,P 19423 24 [P 31231 32 [G 19424 64],P 31231 16 [P 69247 16 [G 31232 64,P 131071 8 [P 146407 12 [P 155383 24 [P 155383 32 [P 262111 32 [G 155384 64]],G 146408 64,P 155383 32 [P 262111 32 [G 155384 64],P 262111 32 [G 155384 64,P 262111 32 [P 524287 16 [P 4194271 3 [P 4194271 6 [P 4194271 8 [G 1048574 64]],G 524288 64]]]]]],G 131072 64],P 138493 32 [G 131072 64]]],G 19424 64,P 31231 32 [P 69247 16 [P 131071 12 [P 155383 24 [G 138494 64,P 155383 32 [P 524287 16 [G 155384 64]]]]],C 1]]]]],P 2287 16 [P 2683 24 [G 2288 64,P 8191 12 [G 2684 64,P 15607 8 [G 11924 64,P 34687 12 [G 16382 64,P 95383 8 [P 95383 8 [B],G 16382 64],P 34687 24 [P 131071 6 [G 34688 64]]]]],P 8191 12 [P 15607 8 [G 8192 64]]],G 1952 64,G 1664 64],C 2,C 3]
private def cuts44 : List State := [(41,4327,137438953472,[4327,61,11,13,607]),(38,18301,36028797018963968,[18301,607,61,541,16381]),(43,571,1073741824,[571,61,19,271]),(43,487,2147483648,[487,11,13,19,271])]
private theorem valid44 : Valid 44 271 268435456 [271,19,13,11,61] := by
  refine checkTree_sound (cuts := cuts44) ?_ cert44 44 271 268435456 [271,19,13,11,61] (by decide +kernel)
  intro s hs
  simp only [cuts44, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact valid25
  · exact valid27
  · exact valid30
  · exact valid43

private def cert45 : Cert := P 10267 8 [P 182443 32 [B,B,P 343423 16 [P 904663 8 [P 904663 24 [P 4194271 8 [G 1048574 64,P 4194271 12 [P 67108351 16 [B,B]]]],G 524288 64]],P 343423 24 [G 182444 64],B],B,P 31231 8 [P 113083 4 [G 42944 64,G 31232 64],P 131071 4 [P 1114111 24 [G 720764 64,B,P 2123767 8 [G 1170752 64,P 3405823 12 [P 54493183 2 [U 3405824 64]],P 16777183 32 [B,B,B,P 738197503 4 [G 33548288 64,M 2147483647 68719476704 42 [0,0,601,3412,0,0] [P 10259923207 4 [G 2147483648 64],B,P 10259923207 4 [G 2147483648 64]]],B]],B,B,P 1114111 24 [P 3405823 12 [G 1114112 64],P 3405823 8 [P 4455631 12 [P 17825791 4 [P 63963007 4 [G 35645048 64]],G 3405824 64,P 33548287 2 [P 46137211 12 [P 37464061 32 [P 63963007 32 [G 37464062 64]],G 33548288 64],B,G 18732032 64,B,B]],P 16777183 2 [G 3405824 64,B,B],P 3405823 16 [P 16777183 8 [G 3405824 64],P 16777183 4 [G 8912888 64,B]],G 1170752 64]],B,P 1170751 24 [P 2357527 24 [P 2357527 24 [G 2228222 64,P 2357527 24 [P 7995391 16 [G 2357528 64]]],G 1170752 64],P 2357527 16 [P 3405823 16 [P 3405823 32 [G 2357528 64],G 2357528 64],P 2357527 24 [P 7995391 8 [M 9430111 113161332 30 [102,0,21,190,0,0] [P 31981567 6 [P 2147477503 4 [B,B],P 255852511 32 [B,B],G 17825768 64],P 2147477503 6 [B,B,B],G 7995392 64],P 8912887 16 [N 2147477503 1 [U 8912888 64]],G 3405824 64]]],P 2228221 32 [G 1170752 64]],B],G 113084 64,P 154591 16 [P 154591 32 [P 262111 32 [P 343543 24 [P 524221 32 [G 343544 64]]]],G 131072 64],P 154591 12 [P 262111 24 [G 154592 64,P 262111 32 [P 524287 16 [P 904663 16 [P 904663 32 [P 1236727 24 [G 1048574 64,P 1236727 32 [P 4194271 16 [P 4194271 16 [G 2473454 64]]]]],P 1048573 32 [G 904664 64]]]]],P 262111 32 [G 154592 64]],B]],P 16381 32 [P 31231 16 [G 20534 64,P 31231 32 [P 131071 8 [G 42944 64,G 31232 64]]]]]
private theorem valid45 : Valid 43 1663 17179869184 [1663,61,11,17,151] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert45 43 1663 17179869184 [1663,61,11,17,151] (by decide +kernel)

private def cert46 : Cert := P 524287 12 [P 1048447 8 [P 1236727 24 [P 1236727 32 [P 2096893 32 [N 46131667 1 [G 2473454 64,P 63926143 2 [B]]]],P 2096893 32 [P 2473453 32 [G 2096894 64]],P 4978291 6 [M 4978291 59739492 24 [0,0,0,6,0,0] [P 318610687 12 [B,B,B,N 2147483647 1 [G 2147483647 32,B],G 63926144 64]],P 4978291 12 [P 5766463 24 [G 4978292 64]],P 4978291 12 [P 16777183 6 [P 63926143 4 [G 16777184 64]],P 318610687 12 [B,B,B,N 2147483647 1 [B],G 63926144 64,B],B],P 5766463 8 [B,B,B]]],P 4978291 3 [B,P 175797247 4 [B],B,P 4978291 12 [G 2473454 64],B],G 905144 64,P 1236727 24 [G 1048574 64,P 1236727 32 [P 2096893 32 [N 46131667 1 [B,G 2096894 64],P 16777183 4 [G 2473454 64,P 16777183 6 [P 92263291 32 [B]]]],P 5766463 8 [P 5766463 12 [G 2473454 64]]],P 2096893 32 [P 2473453 32 [G 2096894 64],P 2096893 32 [P 4978291 12 [G 2473454 64,P 4978291 24 [P 46137211 3 [N 2147483647 32 [U 2147477504 64]]]]]]]],P 524287 24 [P 905143 32 [P 1048573 32 [G 905144 64]],P 905143 32 [P 905143 32 [P 4978291 6 [G 1048574 64,P 16777183 3 [G 1048574 64]]],P 1048573 32 [G 905144 64]]],G 499424 64,P 1048447 8 [P 4194271 6 [P 4194271 12 [N 46131667 1 [P 637220671 24 [B,B,B,B],G 4194272 64]],P 4194271 12 [G 2096894 64],P 16777183 2 [B,P 16777183 12 [P 33554167 8 [G 16777184 64],P 33554167 8 [G 16777184 64]],G 5766464 64,B,G 4978292 64,B]],P 4978291 32 [B,B,B,P 33554167 8 [G 4978292 64],B],B,G 905144 64,P 4194271 8 [G 1048574 64,P 4194271 12 [P 16777183 3 [P 67108351 24 [B,P 92263291 8 [P 175797247 24 [G 184526581 32]]],B,G 4194272 64],N 46137211 1 [G 5766464 64,P 33554167 8 [G 5766464 64]]],P 4194271 12 [G 2096894 64,P 4978291 12 [P 33554167 8 [G 4978292 64],P 46137211 2 [M 175797247 5625511904 36 [0,40,0,8,733,0,0] [B,B,B,P 2147477503 2 [P 137437872127 2 [P 377910437887 32 [B,P 70368542818303 24 [G 28526333209952 64,B,P 96745072099327 8 [P 1125891048464383 4 [P 1125891048464383 4 [N 2305843009213693951 2 [B,G 69883412083757023 2]]]]],B],G 137437872127 16,P 648403988863 32 [B,P 28526333209951 64 [B,B,B,B,G 96745072099327 64],G 377910437888 64]]]],G 67108351 64]]]]]]
private theorem valid46 : Valid 38 113143 4611686018427387904 [113143,4831,11,8191,15607] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert46 38 113143 4611686018427387904 [113143,4831,11,8191,15607] (by decide +kernel)

private def cert47 : Cert := P 249727 4 [N 524287 8 [P 905143 8 [B,P 10987903 3 [G 1048574 64,P 10987903 4 [B]],B],P 1236727 8 [G 1048573 32],P 4194271 2 [B,P 4194271 8 [G 1048574 64]]],P 524287 16 [G 249728 64],P 524287 12 [P 720763 12 [P 905143 16 [P 1236727 32 [G 905144 64],P 1236727 24 [P 4978291 12 [P 4978291 12 [G 2473454 64]],P 16777183 2 [P 16777183 3 [B,B],P 16777183 4 [G 16777183 8],P 127860223 8 [B]],P 16777183 3 [P 16777183 4 [G 2473454 64],P 33548287 2 [B]]]],P 905143 32 [P 1048573 32 [G 905144 64]]],G 249728 64,P 720763 8 [P 905143 16 [P 4194271 8 [G 905144 64],P 4194271 8 [P 4978291 12 [P 33548287 8 [G 4978292 64]],P 16777183 32 [B,P 127860223 32 [P 1073733343 32 [B],B],B],P 16777183 3 [G 16777183 12,B]]],P 4194271 32 [P 33548287 2 [B,N 255721471 1 [P 255721471 8 [G 63918662 64],B,G 63918662 64,P 255721471 8 [B]],P 67108351 32 [B,P 318610687 6 [P 2147483647 32 [P 904158977041 2 [B,B,B],B,P 904158977041 12 [G 904158977041 2]]],B],P 63918661 4 [G 33548288 64]],P 4294148101 32 [B,B,B,B,B,B,P 16366174207 8 [G 4091543552 64],B,B,B,P 68718952447 3 [G 4294148102 64],B,B,B,B,P 65452709887 2 [B,G 16366174208 64,B,B]],B,P 4978291 32 [G 4194272 64],B,B],P 905143 32 [P 1048573 32 [G 905144 64]]]],P 524287 16 [P 720763 12 [P 720763 16 [P 1236727 24 [G 1048574 64,P 1236727 32 [P 4194271 16 [P 4194271 16 [P 67108351 2 [G 4194272 64]]]]]],G 524288 64],G 249728 64]]
private theorem valid47 : Valid 39 16381 144115188075855872 [16381,1951,11,4831,14143] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert47 39 16381 144115188075855872 [16381,1951,11,4831,14143] (by decide +kernel)

private def cert48 : Cert := P 132667 4 [P 3995647 32 [B,B,B,B,B],B,P 262111 8 [P 265333 32 [P 524221 32 [G 265334 64]],G 249728 64,P 262111 32 [P 524287 16 [P 1048447 16 [P 1048573 32 [P 2096893 32 [G 1048574 64]]],P 4194271 3 [P 4194271 6 [P 4194271 8 [G 1048574 64]],P 4194271 4 [P 67108351 8 [G 33554167 64,B],P 16777183 32 [B,P 543401983 6 [G 33554168 64,P 543401983 24 [B]]]],G 524288 64]],P 524287 24 [P 524287 24 [P 1114111 24 [G 524288 64]]]]],G 85844 64,B,B,G 131072 64]
private theorem valid48 : Valid 40 9661 2251799813685248 [9661,17,13,11,1951,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert48 40 9661 2251799813685248 [9661,17,13,11,1951,8191] (by decide +kernel)

private def cert49 : Cert := M 19447 466728 24 [57,110,1510,0,0,146] [P 85843 12 [P 154591 8 [G 131072 64],G 36608 64],P 131071 6 [P 154591 8 [G 131072 64],G 36608 64,P 405781 2 [B,P 1114111 32 [P 4455631 6 [P 8912887 8 [N 2147483647 8 [B,B,B]],B],B,P 4245103 6 [P 17825791 3 [G 4245104 64,G 4455632 64,B],P 8912887 8 [P 33548287 64 [P 2147483647 8 [U 33548288 64],P 2147483647 6 [U 33548288 64,B]]]],B],G 154592 64,P 405781 16 [P 524287 16 [P 720763 32 [G 524288 64],L 499424 31963136 24 [0,7,29,0,55,0,26]]]]],P 132667 4 [B,B,B,B,P 154591 32 [P 262111 32 [G 154592 64]]],P 85843 8 [P 499423 2 [G 262112 64,B,P 499423 16 [P 524287 24 [G 524222 64,P 524287 32 [P 1236727 24 [G 524288 64]]]],C 0,P 499423 16 [P 1048447 8 [P 1048447 24 [P 1236727 24 [P 4194271 16 [P 4194271 16 [P 5766463 24 [G 4194272 64]]],P 2096893 32 [P 4194271 16 [G 2473454 64,P 4194271 24 [P 16777183 8 [P 63926143 4 [G 33554168 64,P 63926143 16 [P 92263291 16 [P 637227007 6 [P 1073733343 4 [P 2147483647 4 [G 1073733344 64]]]]]]]]],P 4194271 16 [N 63926143 1 [B,G 46131668 64,B,P 63926143 64 [P 637227007 3 [P 3796452671047 12 [P 3796452671047 8 [B],B,B,U 2147483648 64],P 1073733343 32 [G 637227008 64,G 738197504 64],P 8588877823 16 [B,B,B,G 2147483648 64]],P 92274421 32 [N 2147483647 1 [G 2147483647 32]],N 2147477503 1 [G 63926144 64]],G 46137212 64],P 46137211 2 [G 4194272 64]]]]],P 1236727 12 [P 4194271 6 [P 23065723 3 [B,P 33554167 8 [G 23065724 64]],B],P 4194271 6 [N 63926143 1 [B,P 63926143 64 [P 637227007 3 [P 1073733343 3 [G 637227008 64,G 738197504 64]]]],B,B],P 4194271 8 [N 67108351 1 [G 46137212 64,P 2147483647 32 [B,B,P 77206455583 8 [B,B],B,P 77206455583 8 [P 77206455583 24 [B],G 77206455583 24],P 10195632127 12 [G 2147483648 64]],B],P 16777183 4 [B,P 33554167 8 [G 33554167 32]]]],P 1048573 32 [P 1236727 32 [P 2096893 32 [P 2473453 32 [G 2096894 64]]]]],P 524287 24 [G 524222 64,P 524287 32 [P 4194271 6 [G 524288 64]]]]],C 1],C 2]
private def cuts49 : List State := [(38,113143,4611686018427387904,[113143,4831,11,8191,15607]),(39,16381,144115188075855872,[16381,1951,11,4831,14143]),(40,9661,2251799813685248,[9661,17,13,11,1951,8191])]
private theorem valid49 : Valid 41 8191 1125899906842624 [8191,1951,11,13,17,4831] := by
  refine checkTree_sound (cuts := cuts49) ?_ cert49 41 8191 1125899906842624 [8191,1951,11,13,17,4831] (by decide +kernel)
  intro s hs
  simp only [cuts49, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid46
  · exact valid47
  · exact valid48

private def cert50 : Cert := M 10267 123204 16 [7,1,0,10,0] [P 15607 16 [P 19441 32 [P 131071 6 [G 19442 64]],P 131071 4 [G 16382 64,P 131071 6 [G 16382 64],P 131071 4 [P 1048447 32 [B,B,P 3995647 8 [B,B],B],B,B]]],P 15607 32 [P 18301 32 [P 20533 32 [G 18302 64]]],P 131071 24 [B,B,B,B],P 15607 16 [P 19447 24 [P 36607 24 [G 19448 64],P 85843 8 [P 131071 6 [P 425083 16 [G 131072 64]]]],P 131071 2 [B,N 524287 32 [U 499424 64,N 2147483647 1 [P 2147483647 8 [U 2473454 64],B,B],P 67108351 4 [G 4194272 64,B,B,B]],B,B],G 14144 64,P 18301 32 [P 131071 6 [P 146407 8 [G 131072 64]],P 131071 4 [M 2627791 84089312 24 [0,0,12,0] [B,B,P 176815621 6 [N 2147483647 6 [N 2147483647 4 [U 353631242 64]],B],B,B],N 1114111 1 [P 1114111 8 [B,P 2627791 12 [P 3995647 16 [P 255721471 8 [U 3995648 64],B],P 8912887 8 [P 16777183 8 [N 2147483647 1 [N 2147483647 6 [U 2147483647 32],U 17825768 64]],G 3995648 64]]],P 149921791 12 [B,B,P 16777183 2 [G 149921791 16]],P 1114111 12 [G 524288 64],G 524288 64,P 2627791 3 [B,P 3995647 16 [G 2228222 64],B,B,P 4977871 6 [B,P 4977871 32 [P 16777183 12 [P 33554167 8 [G 16777184 64]]],P 16777183 8 [G 4194272 64,P 16777183 12 [P 149921791 24 [P 1073733343 2 [G 149921792 64],B]]],P 255721471 32 [B,B,P 2147483647 24 [P 4091543551 8 [G 2147483648 64],B,B],B,B,P 2147483647 4 [G 255721472 64],B],G 4194272 64]]]]],C 0],P 16381 32 [P 20533 32 [P 20533 32 [P 36607 24 [G 20534 64]],G 16382 64],P 16381 32 [G 15608 64],P 18301 32 [P 18301 32 [P 131071 6 [G 18302 64]],P 20533 32 [P 131071 6 [P 146407 8 [B,P 249727 32 [G 146408 64]],G 20534 64],P 131071 6 [P 146407 8 [B,P 262111 32 [P 328543 24 [P 499423 32 [G 328544 64]]]],P 328543 3 [B,B,G 131072 64],G 20534 64],P 131071 8 [G 20534 64]],G 16382 64],G 15608 64]]
private def cuts50 : List State := [(41,8191,1125899906842624,[8191,1951,11,13,17,4831])]
private theorem valid50 : Valid 43 1951 4294967296 [1951,11,13,17,151] := by
  refine checkTree_sound (cuts := cuts50) ?_ cert50 43 1951 4294967296 [1951,11,13,17,151] (by decide +kernel)
  intro s hs
  simp only [cuts50, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid49

private def cert51 : Cert := P 8126431 8 [P 16777183 6 [G 9790442 64,P 34029433 6 [G 33554168 64,P 39161767 32 [G 33554168 64],P 260045791 32 [P 1124071327 3 [P 33285860863 24 [B,B,B,B],P 17985141247 12 [G 4495738592 64,B,G 5303089664 64,P 71940564991 24 [B,P 137437872127 8 [G 35970282494 64,P 266286886783 64 [P 1125891048464383 2 [U 266286886784 64],B]],B,G 19153026944 64,B],N 137437872127 1 [G 33285860864 64,B,G 71940564992 64,P 137437872127 8 [G 35970282494 64,P 137437872127 8 [B,N 321605907301663 1 [B,B]],P 137437872127 12 [P 266286886903 8 [P 287762259943 24 [G 266286886904 64]]]],B,P 71940564991 16 [P 137437872127 12 [G 71940564992 64]]]]],B,B,B,B,G 149633024 64,P 260045791 32 [P 1124073463 8 [G 260045792 64]],B],P 78323527 64 [B,N 2147483647 12 [B,P 137437872127 24 [B]],P 1073733343 2 [P 33285865471 4 [P 33285865471 64 [B],G 2147483648 64]]],P 39161767 24 [G 34029434 64,P 140509183 12 [P 149633023 12 [P 5133011124223 2 [B,B],P 1073733343 8 [G 149633024 64]],U 39161768 64],P 140509183 12 [G 34029434 64,G 39161768 64]]],P 16777183 24 [P 39161767 24 [G 16777184 64],P 65011447 8 [G 65011447 16,P 67108351 12 [P 78323527 64 [P 536866807 8 [G 78323528 64]]]]]],P 9790441 24 [P 16252861 32 [G 9790442 64]],P 140509183 16 [B,B,N 2147483647 1 [G 67108352 64],B,P 149633023 12 [P 536866807 8 [P 8588877823 16 [B,G 2147483648 64]]],G 67108352 64,B,P 561967591 3 [P 1124071327 3 [P 1124071327 24 [U 561967592 64],P 69692278687 16 [P 71940564991 16 [G 69692278688 64],B,B,B,P 137422045183 8 [P 287762259943 8 [G 137422045184 64],B],B,B,B,B],U 561967592 64,B],B,P 1124073463 8 [G 149633024 64],G 149633024 64],B,B],B]
private theorem valid51 : Valid 33 1048447 83076749736557242056487941267521536 [1048447,253951,131071,67,73063,154591,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert51 33 1048447 83076749736557242056487941267521536 [1048447,253951,131071,67,73063,154591,524287] (by decide +kernel)

private def cert52 : Cert := P 524287 16 [G 299522 64,P 1048447 8 [P 1236727 12 [P 4194271 6 [P 4194271 16 [P 8126401 16 [G 4194272 64]],P 149633023 32 [B,B,B,B,P 536866807 8 [P 536866807 16 [P 1124071327 12 [P 2147483647 12 [G 1124071328 64]]],G 260046848 64,P 1124073463 8 [N 2147483647 6 [N 2147483647 12 [P 274842779647 4 [U 2147483648 64]],U 1124073464 64],P 19153026943 8 [B,B,P 19153026943 32 [B],G 2147483648 64],G 536866808 64]],B,N 2147483647 16 [P 68718952447 4 [B],B],B,P 260046847 32 [G 149633024 64],B]],P 4194271 8 [P 4194271 16 [P 39161767 32 [B,P 78323527 8 [G 67108352 64],P 140509183 3 [B,G 39161768 64,B],B]],P 4194271 16 [P 8126401 16 [G 4194272 64]]]],P 1236727 12 [P 4194271 6 [P 4194271 16 [P 9790441 16 [P 33554167 8 [G 9790442 64]]],P 9790441 6 [P 9790441 12 [P 39161767 64 [P 140509183 12 [G 39161768 64],B]],G 4194272 64,B],B],P 2096893 32 [P 2473453 32 [P 4194271 24 [G 2473454 64]]],B,P 4194271 8 [P 8126431 8 [G 4194272 64,P 140509183 16 [B,N 2147205121 1 [G 67108352 64],B,P 149633023 12 [P 536866807 8 [P 2147483647 64 [P 19153026943 6 [G 2147483648 64],B]]],G 67108352 64,B,P 280984063 6 [N 2651542687 1 [G 536866808 64,P 20260061713 32 [P 35970248191 32 [G 20260061714 64],B,B,B,B,B,B],P 2147477503 8 [N 2147483647 64 [P 70368206127103 8 [U 2147483648 64]]],B,G 2147477504 64,G 2147483648 64],B,P 1124073463 8 [G 149633024 64],G 149633024 64],B]],P 8126431 8 [P 9790441 16 [P 16777183 12 [P 33554167 12 [P 33554167 24 [P 39161767 24 [G 33554168 64]],G 16777184 64,P 33554167 16 [P 65011447 16 [P 78323527 24 [P 1073733343 3 [G 78323528 64]]],P 78323527 12 [N 2147483647 6 [U 2147483647 2,B],G 33554168 64]]],P 32505727 16 [G 16777184 64]],P 16252861 32 [G 9790442 64]],G 4194272 64],C 0]],P 1048573 32 [P 1236727 32 [G 1048574 64]]],P 524287 24 [G 507902 64,P 4194271 3 [P 4194271 6 [P 4194271 8 [G 1048574 64]],P 4194271 6 [P 4194271 6 [P 16777183 2 [B,G 9790442 64,G 10357664 64,P 16777183 12 [G 10357664 64,G 9790442 64]]],P 4194271 8 [G 1048574 64]],G 524288 64]],P 524221 32 [P 524287 32 [P 4194271 6 [G 524288 64]]]]
private def cuts52 : List State := [(33,1048447,83076749736557242056487941267521536,[1048447,253951,131071,67,73063,154591,524287])]
private theorem valid52 : Valid 37 131071 4722366482869645213696 [131071,4831,67,31,8191,73063] := by
  refine checkTree_sound (cuts := cuts52) ?_ cert52 37 131071 4722366482869645213696 [131071,4831,67,31,8191,73063] (by decide +kernel)
  intro s hs
  simp only [cuts52, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid51

private def cert53 : Cert := P 262111 12 [P 524287 16 [P 524287 24 [P 1169023 24 [G 1048573 32]]],P 1048447 4 [B,N 9790441 1 [P 9790441 32 [B],P 16777183 32 [B,G 9790442 64,G 10357664 64]],P 1048573 32 [P 2096893 32 [G 1048574 64]],B],P 524287 16 [P 1169023 8 [P 1236727 32 [G 1169024 64],P 4194271 3 [B,P 4194271 16 [P 34029031 32 [B,B,P 2147483647 8 [B,P 2147483647 64 [N 68718952447 1 [G 2147483648 64]],B]]],P 4194271 16 [P 19581151 8 [G 4194272 64]],B],P 1236727 24 [P 1236727 32 [P 4194271 16 [P 4194271 16 [P 9352183 16 [G 4194272 64]]]],G 1169024 64,P 2096893 32 [P 2473453 32 [P 4194271 24 [G 2473454 64]],P 4194271 16 [P 4194271 16 [P 9352183 16 [P 16777183 12 [G 9352184 64]],P 9352183 12 [P 16777183 12 [P 33554167 16 [G 16777184 64]],P 34029031 4 [B,G 16777184 64,P 67108351 8 [P 140509183 64 [B,P 536866807 64 [P 287762806783 12 [B,B,G 287762806783 6]]],G 34029032 64]]]],G 2096894 64],P 2096893 32 [P 4194271 16 [P 9352183 12 [P 33554167 8 [P 34029031 16 [G 33554168 64]]],P 34029031 32 [B,B,B,P 561967591 24 [B,N 8588877823 1 [P 2147483647 32 [P 8588877823 16 [G 2147483648 64]],G 2147477504 64,G 2147483648 64],B]]],P 4194271 16 [P 19581151 8 [G 4194272 64],P 19581151 6 [L 4194272 268433408 30 [56,0,0,93,0,0,0],P 67108351 32 [G 34029032 64,G 67108351 64,B]]]]]]],P 524287 24 [P 1169023 24 [P 1169023 24 [G 1048574 64]]]]]
private theorem valid53 : Valid 38 63487 9223372036854775808 [63487,8191,67,4831,9133] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert53 38 63487 9223372036854775808 [63487,8191,67,4831,9133] (by decide +kernel)

private def cert54 : Cert := P 253951 2 [P 262111 16 [G 131072 64],P 598981 3 [P 598981 24 [P 1048447 32 [P 1048573 32 [P 2096893 32 [G 1048574 64]]]],P 598981 24 [P 598981 32 [P 1048573 32 [G 598982 64]],P 598981 24 [P 2195383 12 [P 4791847 8 [G 2195384 64],P 16777183 2 [P 68056903 32 [B,P 260046847 8 [G 68056904 64],B],P 16777183 8 [P 37412863 4 [G 37412863 24]],G 2395928 64,B]],P 2195383 12 [G 2195383 24,P 4791847 8 [G 2195384 64,P 37412863 24 [B,P 153339103 2 [G 37412864 64]]]]],G 524288 64],P 524287 24 [P 1048447 24 [G 524288 64],P 8126431 2 [P 8126431 4 [P 8126431 4 [B]],P 8126431 2 [G 2195384 64,B,B,B],P 37412863 12 [P 37412863 12 [B],P 16777183 2 [B]],G 1048573 32],P 1048447 16 [P 2195383 12 [P 2195383 24 [G 2096894 64],P 16777183 2 [B,G 2195384 64,B]],P 2195383 12 [G 1048574 64,P 2195383 24 [P 8126431 16 [G 2195384 64],P 8126431 8 [G 8126431 16,P 8126431 16 [B]]]]]],B,G 524288 64,P 1048447 8 [P 4194271 8 [G 2096893 32],P 8126431 32 [B,B,B,B,G 4194272 64,B],P 8126401 2 [B,B,P 37412863 4 [G 33554167 8],B,G 4194272 64,B],P 8126401 2 [P 8126401 16 [G 4194272 64,P 67108351 2 [G 37412864 64,B]],P 68056903 32 [P 1411897183 2 [G 67108352 64],B,B,P 260046847 16 [G 68056904 64],B,B,P 260046847 8 [U 68056904 64,N 2147483647 1 [B],P 536866807 8 [B,P 2147483647 6 [P 4788846463 6 [G 2147483648 64]]]],B],P 37412863 4 [G 4194272 64],B,G 4194272 64,B],P 2395927 12 [G 1048574 64,P 2395927 24 [P 4194271 24 [G 2395928 64],P 4194271 16 [P 37412863 4 [G 33554167 8],P 37412863 3 [G 8126402 64,P 37412863 6 [G 33554168 64],B]]],P 4791847 8 [G 4194272 64,P 37412863 32 [B,P 67108351 16 [N 2147483647 1 [G 67108352 64]],B,B,B],P 37412863 32 [B,B]]]]],P 262111 12 [G 131072 64],B,G 131072 64]
private theorem valid54 : Valid 39 9661 4503599627370496 [9661,67,31,4567,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert54 39 9661 4503599627370496 [9661,67,31,4567,8191] (by decide +kernel)

private def cert55 : Cert := P 34303 12 [P 63487 16 [P 131071 16 [P 154591 24 [G 131072 64]]],P 253951 2 [P 262111 16 [G 253952 64,P 524287 16 [P 524287 24 [G 507902 64,P 1236727 12 [P 1236727 24 [P 1236727 24 [G 1048574 64]],P 1236727 24 [P 1236727 24 [P 9790441 3 [P 9790441 6 [B],P 9790441 8 [G 2473454 64]]],P 1236727 24 [G 1048574 64]],G 524288 64]],G 262112 64],C 0],G 154592 64,B,P 262111 16 [P 524287 16 [P 524287 24 [P 1169023 24 [G 524288 64]]],P 1048447 4 [P 136116223 4 [B,B,B,B],N 136116223 1 [P 136116223 3 [B],P 16777183 2 [G 136116223 32]],G 524288 64,B],P 524287 16 [P 1048447 8 [P 4194271 3 [P 4194271 64 [B,B,B],P 4194271 16 [P 4194271 16 [P 9352183 16 [P 33554167 8 [P 136116223 4 [G 33554168 64]]]]],G 1236728 64,P 16777183 2 [B,B,B,G 4194272 64]],P 1169023 24 [P 1236727 32 [G 1169024 64],P 1236727 32 [P 2096893 32 [P 2473453 32 [P 4194271 24 [P 9352183 16 [G 4194272 64]]]],P 2096893 32 [P 4194271 16 [G 2096894 64,P 9352183 8 [P 9352183 16 [P 33554167 8 [P 136116223 4 [G 33554168 64]]],G 4194272 64,P 9352183 12 [N 136116223 1 [G 33554168 64,B],B]]],P 2473453 32 [P 4194271 24 [G 2473454 64]]]]]],P 524287 24 [P 1169023 24 [G 524288 64]]]],P 1048447 32 [P 2195383 8 [G 1169024 64,B,P 2195383 24 [G 2096894 64,P 9352183 8 [G 9352183 12,P 19169407 6 [B,G 9352184 64]]],P 16777183 2 [B,B,B,G 16777183 8]],P 1169023 12 [P 19169407 24 [B,B],B,B,P 16777183 2 [B,B]],P 1169023 16 [P 2096893 32 [P 9352183 8 [G 2096894 64]],P 16777183 2 [P 2147477503 12 [B],P 2147483647 12 [B,B,U 16777184 64,B],P 16777183 64 [N 2147483647 4 [U 16777184 64]]]],P 8126431 2 [N 352972183 1 [B,B,B],G 1169024 64,P 2096893 32 [P 9352183 8 [G 8126432 64,P 149634943 16 [G 32505728 64,B,B]]],B,B,N 32505727 1 [G 16777184 64,B,B,B,G 8126432 64]],B,B,B,P 1048573 32 [P 1169023 32 [P 2096893 32 [G 1169024 64]]],B],C 1,B,P 253951 32 [P 262111 32 [P 507901 32 [P 524221 32 [P 524287 32 [G 524222 64]]]]]],C 2]
private def cuts55 : List State := [(37,131071,4722366482869645213696,[131071,4831,67,31,8191,73063]),(38,63487,9223372036854775808,[63487,8191,67,4831,9133]),(39,9661,4503599627370496,[9661,67,31,4567,8191])]
private theorem valid55 : Valid 40 8191 2251799813685248 [8191,4567,31,67,4831] := by
  refine checkTree_sound (cuts := cuts55) ?_ cert55 40 8191 2251799813685248 [8191,4567,31,67,4831] (by decide +kernel)
  intro s hs
  simp only [cuts55, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid52
  · exact valid53
  · exact valid54

private def cert56 : Cert := P 35401 3 [P 292351 24 [P 524287 16 [P 524287 24 [P 1236727 24 [G 524288 64],P 1236727 12 [P 1236727 24 [P 9355231 3 [P 9355231 6 [B],P 9355231 8 [G 2473454 64]]],P 1236727 24 [G 1048574 64]]],G 292352 64],B,B,P 507901 32 [G 292352 64],P 1123549183 12 [P 9355231 64 [B],B,P 16777183 2 [U 1048574 64],B],P 524287 16 [G 299522 64,P 524287 24 [P 4194271 6 [G 524288 64],P 4194271 4 [P 4194271 6 [P 16777183 2 [B,G 9355232 64,P 16777183 12 [G 16777183 32]]],P 4194271 8 [G 1048574 64]]],P 524287 32 [P 4194271 4 [G 524288 64]],P 1236727 8 [P 1236727 24 [P 2265721 32 [P 2473453 32 [P 4194271 32 [G 2473454 64]]]],P 4194271 4 [P 4194271 16 [P 8126401 16 [P 9355231 24 [G 8503424 64]]],B],P 4194271 3 [B,B,P 8126431 8 [P 32505727 4 [P 260045791 2 [P 598732327 6 [G 67108352 64],B,G 67108352 64],B],P 32505727 8 [G 16252861 32]],B],P 1236727 24 [P 2265727 24 [P 2473453 32 [P 4194271 32 [G 2473454 64]]],P 4194271 8 [P 4194271 16 [P 16777183 8 [P 67108351 4 [G 67108351 16],P 33554167 64 [P 290012287 3 [B],B]],B],P 4194271 16 [P 16777183 8 [P 33554167 8 [G 16777184 64]]],P 4194271 16 [B,B]]]]],B],B,N 524287 32 [B,P 19173247 8 [B],B,P 8126431 2 [P 37412863 12 [B],P 8126431 4 [G 1048574 64]],B,B,B,B],M 35401 424812 20 [4,3,50,3,0] [P 149791 6 [P 292351 8 [P 524287 16 [P 1198303 12 [P 1198303 24 [G 1048574 64]]]],N 524287 4 [G 283208 64,P 524287 16 [P 4194271 4 [G 566414 64,P 4194271 8 [G 4194271 16,P 19788247 32 [B,P 33548287 32 [G 19788248 64],B]]]]],P 172441 16 [G 131072 64],G 131072 64]]]
private theorem valid56 : Valid 42 2143 34359738368 [2143,151,31,571] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert56 42 2143 34359738368 [2143,151,31,571] (by decide +kernel)

private def cert57 : Cert := P 524287 16 [P 1236727 8 [P 2031103 8 [P 9355231 32 [B,B,P 33548287 8 [P 33554167 16 [G 33548288 64]],P 519962623 32 [B,B,B,B],B],P 2195383 32 [G 2031104 64],P 2195383 12 [P 4194271 16 [P 33548287 4 [G 4194272 64],P 16248823 8 [G 16248823 16,P 67108351 32 [B,G 33548288 64,P 598732327 24 [B,B]]],P 33548287 32 [B,B,B,B]],P 4194271 16 [G 4194271 32,P 16777183 8 [G 4194272 64,P 16777183 8 [P 519962623 8 [G 33554168 64,P 519962623 32 [B,B],P 519962623 4 [P 1073733343 2 [G 519962624 64]]]]],P 16248823 8 [G 4194272 64,P 33548287 4 [B,B,G 16777184 64,P 33548287 24 [P 67108351 16 [G 33548288 64]]],P 33548287 4 [P 1197473791 4 [P 2147483647 24 [P 2147483647 24 [P 9579790327 8 [G 2147483648 64]],G 1197473792 64],B,B,P 2147483647 24 [G 1197473792 64,B]],G 16777184 64,P 33548287 24 [G 16777184 64]]]],P 4194271 24 [G 2195384 64]]],P 1236727 12 [P 2031103 16 [P 4194271 16 [P 9355231 12 [G 9355231 24],P 9355231 8 [P 519962623 8 [B,G 67108352 64,B,P 2147477503 16 [G 1039917314 64,P 4159700983 8 [P 4159700983 32 [G 2147483648 64],G 2147483648 64],B]],B,P 33548287 8 [P 33554167 16 [P 299367391 6 [G 33554168 64]]]]],P 4194271 16 [G 2473454 64,P 9355231 12 [G 4194272 64,P 16248823 8 [G 9355232 64,P 33548287 8 [P 33548287 24 [G 33548287 32],G 16777184 64,P 33548287 16 [P 33554167 32 [P 299367391 6 [G 33554168 64]],P 33554167 24 [P 299367391 3 [B,B],P 299367391 6 [G 33554168 64]]]]]]]]],G 524288 64],G 292352 64,P 524287 32 [P 2031103 8 [G 524288 64]]]
private theorem valid57 : Valid 37 131071 4835703278458516698824704 [131071,16381,4831,571,3967,34303] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert57 37 131071 4835703278458516698824704 [131071,16381,4831,571,3967,34303] (by decide +kernel)

private def cert58 : Cert := P 20233 12 [P 73063 8 [P 126943 8 [G 73064 64],G 34304 64],N 611977 1 [P 611977 16 [P 1048573 32 [P 1223953 32 [P 1236727 32 [G 1223954 64]]]],B,P 611977 12 [N 16248703 1 [B,B,B],P 1048573 32 [P 1223953 32 [G 1048574 64]],B],B,B,B,G 524288 64,P 611977 12 [P 4194271 32 [P 67108351 32 [B,B,P 140509183 16 [P 519962623 8 [P 1124073463 8 [P 1124073463 24 [P 2147483647 12 [P 4159700983 16 [G 2147483648 64]]],G 536866808 64]]],B,B],P 16248823 8 [P 37412863 6 [G 33554168 64,P 140509183 6 [G 37412864 64,P 140509183 12 [P 1073733343 2 [G 140509184 64]]]]],B,B],P 1048573 32 [P 1223953 32 [P 2031103 32 [G 1223954 64]]]],B],P 63463 8 [P 131071 8 [U 63464 64],G 34304 64,B,B],P 126943 4 [N 131071 6 [B,N 1198033 1 [P 1198033 12 [P 1198033 24 [G 1048574 64]],P 16248703 8 [B,B,B],G 524288 64,P 4194271 2 [G 1198034 64,G 2031104 64,B,P 37412863 32 [P 79152991 12 [G 67108352 64,P 519962623 2 [G 313323602 64,B,P 2319012991 64 [B,B,B,B,N 1114767368191 1 [U 2319012992 64]]],P 313323601 6 [P 1039917313 2 [G 633335072 64,B,G 519962624 64],G 67108352 64],P 79152991 24 [P 519962623 8 [P 519962623 8 [P 2147483647 4 [G 536866808 64,P 2147483647 12 [P 4159700983 8 [G 2147483648 64]]]]]],P 313323601 32 [B,B,B]],B,P 67108351 16 [P 67108351 24 [N 2147483647 1 [P 2147483647 24 [P 4788846463 64 [N 1225944694783 1 [P 20099635807681 3 [U 38310771704 64]]]]]],G 37412864 64],B,B,P 67108351 16 [G 37412864 64],P 67108351 24 [G 37412864 64],B]]],G 126944 64],G 20234 64,G 34304 64,B]]
private theorem valid58 : Valid 41 4567 1099511627776 [4567,67,151,3967] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert58 41 4567 1099511627776 [4567,67,151,3967] (by decide +kernel)

private def cert59 : Cert := P 20233 12 [P 20233 24 [P 20233 24 [P 34303 24 [G 20234 64]]],P 34303 8 [G 9662 64,P 63463 8 [P 131071 16 [G 63464 64],P 1015423 32 [P 9355231 2 [B,B],B,B,P 1048573 32 [P 8123383 8 [G 8123383 8]],B],B],P 126943 4 [P 131071 6 [P 292351 6 [G 274424 64,P 292351 24 [P 1236727 8 [P 1236727 12 [P 16248703 32 [P 33548287 16 [P 299367391 3 [G 33548288 64]],B,B,B],P 2195383 12 [P 16248703 4 [G 2195384 64,B],P 16248703 4 [G 2473454 64,P 16248703 8 [P 259979263 8 [B,G 33548288 64,N 180779732863 1 [B,B,B,U 4159668224 64,B,P 180779732863 12 [B]]]]]]],P 1236727 12 [P 9355231 3 [P 9355231 6 [P 33548287 32 [B,G 16248704 64,P 259979263 2 [P 299367391 3 [B],G 33548288 64]]],P 9355231 8 [G 2473454 64]]],G 524288 64],P 524287 32 [P 2195383 8 [G 524288 64]],P 4194271 2 [P 2195383 8 [B,P 16777183 2 [B,P 16777183 12 [G 16248704 64],G 16248704 64,P 33548287 64 [P 67108351 12 [B,P 598732327 3 [P 2079833983 2 [P 2079833983 16 [G 1197473792 64],G 1197473792 64]]],B,P 67108351 16 [P 259979263 8 [P 579875623 6 [G 536866808 64,P 1197473791 12 [N 2147483647 12 [P 9579790327 8 [G 2147483648 64]]]]]]]]],P 4194271 4 [P 9355231 3 [B,P 16248703 16 [G 9355232 64]]],B,G 524288 64]],P 524287 16 [G 292352 64,P 524287 32 [P 1236727 12 [G 524288 64]]],C 0],G 126944 64],G 34304 64,P 1048447 16 [P 1048447 16 [P 2031103 16 [G 1048574 64,P 2096893 32 [P 9355231 12 [G 2096894 64],P 8505247 6 [P 9355231 12 [P 20713183 64 [P 2147477503 8 [P 2147477503 8 [P 38319026047 8 [P 38319026047 3 [B],G 38319026047 3]],P 2147477503 8 [B],B,G 331410944 64,B,B],P 140509183 6 [G 2147477503 16]]],L 2096894 134201216 30 [0,213,0,220,0,0]]]]],B,P 16248703 16 [B,B,B,B,B],P 2031103 8 [P 2031103 16 [P 8505247 3 [B,P 20713183 6 [P 20713183 32 [P 44131447 24 [G 20713184 64]],G 16777184 64]]],P 8505247 2 [G 2031104 64,B,B],P 2031103 16 [G 1048574 64]],B,G 524288 64,P 8505247 24 [L 4194272 268433408 30 [56,32,0,236,0,0],B,B,M 20713183 124279098 30 [0,69,0,0,0,15] [P 44131447 16 [G 20713184 64],B],B,B]]]],C 1,G 8192 64]
private def cuts59 : List State := [(37,131071,4835703278458516698824704,[131071,16381,4831,571,3967,34303]),(41,4567,1099511627776,[4567,67,151,3967])]
private theorem valid59 : Valid 42 3967 137438953472 [3967,151,67,571] := by
  refine checkTree_sound (cuts := cuts59) ?_ cert59 42 3967 137438953472 [3967,151,67,571] (by decide +kernel)
  intro s hs
  simp only [cuts59, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid57
  · exact valid58

private def cert60 : Cert := N 8191 4 [P 9133 32 [P 34303 8 [G 9662 64,P 34303 16 [P 131071 4 [P 131071 32 [U 73064 64],P 253951 8 [P 524287 8 [P 524287 24 [P 149633023 3 [G 524288 64],P 2195383 8 [P 2195383 12 [B],P 2195383 12 [P 8126431 8 [P 32505727 4 [P 65011447 8 [G 16252862 64]]]]]],P 598981 24 [P 1048573 32 [G 598982 64]],P 2395927 3 [B,G 598982 64,B,P 2395927 12 [P 4194271 16 [P 67108351 2 [P 149633023 32 [P 1226714623 24 [P 2147477503 24 [G 1226714624 64],B]]]],B]]],P 524287 6 [B,P 1169023 12 [P 1169023 24 [P 2195383 24 [G 1169024 64]]],P 4194271 32 [B,P 9352183 8 [G 4194272 64],B]],P 524287 16 [P 507901 32 [P 524287 32 [P 1169023 24 [G 524288 64]]],G 274424 64]],P 131071 24 [U 73064 64],G 73064 64]],C 0],P 16381 32 [P 20233 24 [P 34303 24 [G 20234 64]]]],P 8191 32 [P 33223 8 [G 9662 64,P 33223 12 [P 131071 6 [P 154591 12 [P 292351 24 [G 154592 64]]],P 292351 32 [B,P 524221 32 [G 292352 64],B,P 524287 16 [P 524287 24 [G 524222 64,P 4194271 4 [P 4194271 6 [P 9355231 3 [B,G 4194272 64]],P 4194271 8 [G 1048574 64]]],G 292352 64]]]],P 33223 8 [G 9134 64,P 154591 32 [B,B,B,P 524287 16 [G 154592 64],B],P 33223 12 [N 131071 6 [N 524287 4 [G 131072 64]],N 80269183 1 [G 1169024 64,B,B,P 80269183 12 [U 2096894 64,B],B,B,B,B]]]],C 1,C 2,B,P 9661 32 [P 16381 32 [P 34303 16 [G 16382 64]]]]
private def cuts60 : List State := [(40,8191,2251799813685248,[8191,4567,31,67,4831]),(42,2143,34359738368,[2143,151,31,571]),(42,3967,137438953472,[3967,151,67,571])]
private theorem valid60 : Valid 43 571 1073741824 [571,67,31,151] := by
  refine checkTree_sound (cuts := cuts60) ?_ cert60 43 571 1073741824 [571,67,31,151] (by decide +kernel)
  intro s hs
  simp only [cuts60, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid55
  · exact valid56
  · exact valid59

private def cert61 : Cert := P 1048573 32 [G 896192 64,P 1162303 12 [P 1244953 32 [G 1162304 64]],P 1048573 32 [P 1244953 32 [P 4534807 12 [G 1244954 64]]],P 1048573 32 [P 1244953 32 [P 2029567 32 [G 1244954 64]]],G 720764 64]
private theorem valid61 : Valid 40 524287 1180591620717411303424 [524287,127,19,13,11,67,991,16381] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert61 40 524287 1180591620717411303424 [524287,127,19,13,11,67,991,16381] (by decide +kernel)

private def cert62 : Cert := P 20693887 4 [P 4261412863 32 [B,B,B,B,B,P 4294148101 32 [G 4261412864 64],P 8522760703 16 [M 8522760703 204546256872 42 [0,0,85,946,0,0] [G 4294148102 64,P 68718952447 3 [B]],G 4294148102 64,P 68718952447 3 [G 4294148102 64]]],G 33548287 12,B,G 13697024 64,P 41713663 8 [G 39845888 64,P 67108351 32 [G 39845888 64],P 67108351 24 [G 41713664 64,P 140509183 16 [G 67108352 64]]],M 108720127 3479044064 30 [0,0,12,6,15,0,0] [P 1073733343 2 [G 290228048 64,B,P 1073733343 8 [P 2147483647 8 [P 3377199103 16 [G 2147483648 64]],P 4261412863 4 [P 4261412863 16 [P 5099339743 24 [G 5099339743 64]],G 2147483648 64],P 2147483647 16 [G 1073733344 64]],B,B,P 2147483647 4 [G 1124073464 64,P 3377199103 6 [P 3377199103 16 [P 216101166103 4 [B,G 81589436407 8,B],P 10198679551 12 [G 10198679551 16]],P 3377199103 16 [P 10198679551 12 [G 3377199104 64]],G 2147483648 64],B,P 4261412863 4 [P 17042530303 4 [B,P 287762806783 12 [B],G 10198679552 64,B],P 10198679551 6 [G 8522758418 64,N 2610861965311 1 [G 81589436407 64],B],G 4261412863 32],P 2147483647 16 [P 3377199103 16 [P 3377199103 16 [P 4261412863 32 [P 10198679551 16 [G 4261412864 64]]],G 2147483648 64],P 3377199103 16 [G 2147483648 64]],P 2147483647 24 [P 2952249343 24 [G 2147483648 64]]],P 3377199103 2 [B,B,P 3377199103 16 [G 2147483648 64],G 2147483648 64],G 366215168 64,G 738197504 64,B],B,B,B,G 66572384 64,B,P 290228047 8 [P 2929184851 16 [B,P 3377199103 12 [G 2147483648 64],G 2147483648 64]],P 290228047 8 [P 2929184851 32 [B,P 137437872127 8 [B,B],B,P 3377199103 32 [P 5858369701 32 [N 137437872127 1 [G 11716739401 32]]]],P 738197503 12 [G 366215168 64,G 290228048 64]],P 366215167 6 [G 290228048 64,P 2147483647 3 [B],B],N 1821062143 1 [G 290228048 64,G 1324408832 64,B,P 2147483647 4 [G 1124073464 64,P 3377199103 6 [P 3377199103 16 [P 10200467071 12 [G 3377199104 64]],G 2147483648 64],P 4261412863 4 [P 10200467071 6 [P 81589433983 3 [G 1143704814027325447 8],B],G 4261412863 32],P 2147483647 16 [P 3377199103 16 [G 2147483648 64]]],P 3377199103 2 [B,B,G 2147483648 64],G 366215168 64,G 738197504 64,B,B]]]
private theorem valid62 : Valid 39 1649023 37778931862957161709568 [1649023,16381,67,11,19,127,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert62 39 1649023 37778931862957161709568 [1649023,16381,67,11,19,127,131071] (by decide +kernel)

private def cert63 : Cert := P 109051903 8 [P 109576183 24 [G 66572384 64],P 109051903 32 [P 109576183 32 [G 109051904 64]],P 109051903 16 [G 52768742 64,P 109576183 32 [G 109051904 64]],P 109576183 12 [P 1073733343 2 [P 1073733343 6 [G 876609464 64,B],P 8522758417 32 [G 4261412864 64,B,B,B,B],G 140509184 64],P 140509183 24 [G 109576184 64]],G 66572384 64,P 109576183 16 [P 211074967 8 [P 865599487 8 [G 211074968 64,P 1073733343 8 [P 4261412863 3 [P 8522758417 6 [G 7012875704 64,B,B,G 7012875703 64,P 214452166471 8 [B,B,B]],P 4261412863 16 [B,P 214452166471 8 [G 287762806783 12]],P 4261412863 16 [P 8522758417 16 [U 4261412864 64]],G 2147483648 64],P 1073733343 32 [P 1124073463 32 [P 2147483647 24 [G 1124073464 64]]],P 1124073463 32 [G 1073733344 64]]],P 2147483647 24 [B,B,G 1073733344 64],P 906174463 4 [G 865599488 64,B,P 27017595487 32 [B,P 58451820127 8 [G 27017595488 64],B,B,B,B],B],P 865599487 8 [G 211074968 64],P 1073733343 6 [P 1124073463 8 [G 1073733344 64],P 2147483647 3 [P 2147483647 24 [G 1073733344 64],G 1073733344 64,B]]],P 140509183 24 [G 109576184 64],G 109051904 64,P 140509183 24 [G 109576184 64,P 140509183 32 [P 876609463 8 [G 140509184 64]]]],P 109576183 16 [P 140509183 24 [P 211074967 32 [G 140509184 64],P 140509183 32 [P 876609463 8 [G 140509184 64]]],P 140509183 24 [G 109576184 64,P 1073733343 3 [G 140509184 64,P 876609463 8 [P 2147483647 64 [G 2147483647 64,P 108070381567 8 [P 108070381567 8 [P 6916504420351 2 [B]],G 2147483648 64],P 7012875703 8 [P 108070381567 8 [B,G 7012875704 64,B],P 108070381567 8 [G 7012875704 64,B],G 2147483648 64]]]]],G 109051904 64,P 211074967 8 [P 865599487 8 [G 211074968 64],P 1073733343 32 [B],P 865599487 4 [B,B],P 1073733343 6 [P 1073733343 6 [G 876609464 64]]],P 114142807 32 [G 109576184 64,P 140509183 24 [P 1073733343 6 [N 2147483647 3 [P 2147483647 24 [P 7012875703 8 [G 2147483648 64]],U 1073733344 64,B],P 1124073463 8 [G 1073733344 64]],P 876609463 8 [P 1124073463 8 [G 1073733344 64,P 1124073463 32 [G 1073733344 64]]]],P 140509183 32 [P 876609463 8 [G 140509184 64]]]]]
private theorem valid63 : Valid 37 13697023 1267650600228229401496703205376 [13697023,2029567,16381,67,13,127,4194271] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert63 37 13697023 1267650600228229401496703205376 [13697023,2029567,16381,67,13,127,4194271] (by decide +kernel)

private def cert64 : Cert := P 41713663 32 [P 64946143 32 [G 41713664 64,P 74973181 32 [G 64946144 64]],G 39845888 64,P 52768741 32 [G 41713664 64,P 109051903 16 [G 52768742 64,G 64946144 64],P 74973181 32 [G 64946144 64,P 74973181 32 [P 299892727 12 [G 74973182 64]],P 140509183 16 [P 140509183 24 [P 1073733343 4 [G 140509184 64]],G 74973182 64]]]]
private theorem valid64 : Valid 37 33548287 39614081257132168796771975168 [33548287,2029567,67,11,13,19,127,4194271] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert64 37 33548287 39614081257132168796771975168 [33548287,2029567,67,11,13,19,127,4194271] (by decide +kernel)

private def cert65 : Cert := P 41713663 6 [P 52768741 32 [P 52768741 32 [G 39845888 64,P 64946143 32 [P 74973181 32 [P 299892727 12 [G 74973182 64]]]],G 41713664 64,P 66572383 32 [P 66572383 32 [P 74973181 32 [G 66572384 64]],P 74973181 32 [P 74973181 32 [P 140509183 24 [G 74973182 64]],G 66572384 64],L 64946144 4156553216 30 [0,2,31,15,0,0,28]],P 66572383 32 [G 52768742 64,G 64946144 64]],P 64946143 12 [P 64946143 24 [P 140509183 12 [P 738197503 4 [G 140509184 64],P 1073733343 32 [N 2147483647 16 [N 65785554943 1 [G 2147483648 64]],B]],P 738197503 3 [G 64946144 64],P 140509183 12 [P 738197503 4 [G 140509184 64],P 2147483647 32 [P 5904498511 8 [G 2147483648 64],P 65785554943 8 [P 287710109311 16 [G 65785554944 64,B],G 2147483648 64],B,B]]],G 35120864 64,P 64946143 32 [P 140509183 12 [P 738197503 4 [G 140509184 64]]],P 64946143 32 [P 738197503 3 [G 64946144 64]]],P 436204183 32 [U 211074968 64,B,B,B,B,B,B,P 11306891647 12 [P 54035191807 16 [G 11306891648 64,B],B,B,G 2147483648 64],B,B],P 37486591 32 [P 64946143 24 [P 738197503 2 [G 64946144 64]],P 52768741 32 [P 109051903 16 [G 52768742 64,G 64946144 64,P 299892727 8 [G 1073733343 4,P 1073733343 32 [N 2147483647 8 [P 2128155213823 8 [U 2147483648 64]],B]]],P 74973181 32 [G 64946144 64]],P 52768741 32 [P 74973181 32 [G 64946144 64]]],P 39845887 24 [P 64946143 32 [P 64946143 32 [P 1073733343 2 [P 2147483647 24 [G 1073733344 64]]],G 39845888 64],P 64946143 32 [G 39845888 64]],B,B,C 0,G 39845888 64,M 66572383 532579064 36 [0,0,1548,0,0,0] [G 64946144 64,P 2147483647 12 [B,B,U 64946144 64],N 2147483647 1 [U 66572384 64,N 2147483647 1 [B]],P 159354367 12 [G 66572384 64,B,P 1073733343 3 [P 2491979521 4 [P 5099339743 12 [G 2491979522 64,G 4261412864 64,P 5099339743 24 [N 2128155213823 1 [B],P 2128155213823 2 [U 5099339744 64]]],G 2147483648 64],B]]],P 140509183 4 [G 64946144 64,P 137437872127 4 [B,B,B],N 2147483647 1 [U 64946144 64],P 140509183 16 [N 2147483647 1 [P 4261412863 32 [P 38079399583 32 [B,B],P 38079399583 3 [G 4261412864 64]]]],P 1073733343 2 [B,B,G 140509184 64,P 1324408831 32 [B,P 2147483647 24 [G 1324408832 64]]]],P 64946143 32 [G 41713664 64,P 66572383 32 [G 64946144 64]],P 39845887 32 [P 64946143 32 [G 41713664 64,G 39845888 64]],P 39845887 32 [P 64946143 32 [G 39845888 64]],C 1]
private def cuts65 : List State := [(37,13697023,1267650600228229401496703205376,[13697023,2029567,16381,67,13,127,4194271]),(37,33548287,39614081257132168796771975168,[33548287,2029567,67,11,13,19,127,4194271])]
private theorem valid65 : Valid 38 4194271 19342813113834066795298816 [4194271,127,19,13,11,67,16381,2029567] := by
  refine checkTree_sound (cuts := cuts65) ?_ cert65 38 4194271 19342813113834066795298816 [4194271,127,19,13,11,67,16381,2029567] (by decide +kernel)
  intro s hs
  simp only [cuts65, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid63
  · exact valid64

private def cert66 : Cert := M 13697023 109576184 30 [14,45,0,0,32,118,0,25] [G 9369932 64,G 33548287 8,G 9810944 64,P 66572383 3 [P 52768741 32 [P 109051903 16 [U 52768742 64,G 64946144 64]],P 66572383 12 [P 1744817023 2 [G 66572384 64],N 1744817023 1 [B]],B,P 64946143 24 [G 33292034 64],G 52768742 64,P 67108351 24 [G 52768742 64,G 64946144 64],G 64946144 64],P 64946143 3 [P 67108351 24 [G 64946144 64,P 226543543 8 [G 67108352 64,P 226543543 8 [P 1245989491 3 [B,G 738197504 64,P 5904498511 2 [B,G 2147483648 64]],P 1245989491 3 [P 1245989491 24 [G 738197504 64],G 738197504 64,P 5904498511 2 [P 2199006445567 4 [B],B,G 2147483648 64]]],P 226543543 16 [P 536866807 8 [G 226543544 64]]],P 67108351 32 [P 226543543 16 [G 67108352 64]]],B,P 109576183 8 [N 2147483647 1 [P 536866807 8 [B],G 109576184 64],N 2147483647 12 [B,B,B],P 536866807 8 [G 109576184 64],P 2147483647 24 [B,B,B,B,B]],G 39845888 64,P 64946143 32 [P 67108351 32 [G 64946144 64]]],P 27257983 12 [G 13631384 64],P 27257983 12 [P 39845887 16 [G 35120864 64,G 33548288 64]],G 13631384 64,C 0]
private def cuts66 : List State := [(38,4194271,19342813113834066795298816,[4194271,127,19,13,11,67,16381,2029567])]
private theorem valid66 : Valid 39 2029567 604462909807314587353088 [2029567,16381,67,11,13,19,127,131071] := by
  refine checkTree_sound (cuts := cuts66) ?_ cert66 39 2029567 604462909807314587353088 [2029567,16381,67,11,13,19,127,131071] (by decide +kernel)
  intro s hs
  simp only [cuts66, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid65

private def cert67 : Cert := M 4867147 38937176 36 [0,16960,7197,4079,1172,0,0,567] [P 9369931 4 [G 4867148 64,G 6795008 64,G 5722112 64],B,P 13631383 6 [B,P 109051903 32 [P 114142807 16 [P 58441116031 2 [B,B,P 58441116031 16 [B],G 2147483648 64],G 109051904 64],P 140509183 12 [B],G 35120864 64,P 140509183 12 [G 109051904 64,B]]],B,P 37486591 32 [P 2147483647 12 [B],G 27257984 64,P 67108351 24 [P 74973181 32 [G 67108352 64]],B,B,B,N 738197503 1 [G 738197503 2],B],B,P 159354367 32 [B,B,B,B,B,P 2147483647 32 [B],G 140509184 64,P 4294148101 32 [B,G 2175298514 64,B,B,P 68718952447 2 [G 68718952447 32,G 4294148102 64]],P 536866807 8 [P 2147483647 4 [G 543924224 64,P 2147483647 12 [P 5099339743 6 [G 2147483648 64]]],P 2147483647 4 [G 1124073464 64,B,P 2147483647 12 [P 10198679551 6 [G 2147483648 64]]]],B],P 9640447 16 [P 13697023 16 [G 9640448 64]],B,B,B,P 13631383 16 [G 4194272 64],B,B,P 13631383 12 [P 28317943 8 [P 424179583 8 [G 33554168 64,P 424179583 4 [P 1073733343 32 [N 2147483647 12 [P 35184094183423 8 [U 2147483648 64]]]],P 226543543 8 [B,B]]],G 4194272 64],B,P 20693887 6 [P 33548287 8 [G 20693888 64]],B,B,C 0,B,C 1,B]
private def cuts67 : List State := [(39,1649023,37778931862957161709568,[1649023,16381,67,11,19,127,131071]),(39,2029567,604462909807314587353088,[2029567,16381,67,11,13,19,127,131071])]
private theorem valid67 : Valid 40 131071 295147905179352825856 [131071,127,19,13,11,67,991,16381] := by
  refine checkTree_sound (cuts := cuts67) ?_ cert67 40 131071 295147905179352825856 [131071,127,19,13,11,67,991,16381] (by decide +kernel)
  intro s hs
  simp only [cuts67, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid62
  · exact valid66

private def cert68 : Cert := P 131071 16 [G 111488 64,P 262111 16 [G 131072 64],P 262111 16 [G 131072 64]]
private theorem valid68 : Valid 41 37657 2251799813685248 [37657,67,11,13,127,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert68 41 37657 2251799813685248 [37657,67,11,13,127,8191] (by decide +kernel)

private def cert69 : Cert := P 131071 16 [P 524287 4 [P 524221 32 [N 524287 32 [U 524222 64]],G 272288 64,P 8713087 16 [U 2178272 64,P 139409407 24 [B,B,B],B,B,B],P 1048447 8 [P 1048447 16 [P 4194271 8 [G 1048574 64,P 4194271 12 [G 2096894 64,N 67108351 1 [G 4194272 64,P 67108351 24 [B]]]]],P 4194271 3 [P 4194271 6 [P 16777183 32 [B,G 16777183 16,P 33554167 8 [B,G 16777184 64]]],P 4194271 64 [B,B],P 4194271 8 [G 1048574 64]],G 524288 64]],P 262111 16 [G 131072 64]]
private theorem valid69 : Valid 41 36607 288230376151711744 [36607,991,67,19,127,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert69 41 36607 288230376151711744 [36607,991,67,19,127,8191] (by decide +kernel)

private def cert70 : Cert := P 1162303 24 [L 1048574 67108736 24 [0,8,0,27,8,0,0,0],P 1509331 32 [L 1048574 67108736 30 [0,0,0,1358,0,480,0]],P 2096893 32 [P 3018661 32 [G 2096894 64],G 1162304 64,P 3916327 16 [P 4194271 16 [G 2096894 64],P 3916327 24 [G 3018662 64,P 3916327 32 [P 4194271 32 [G 3916328 64]]],G 2096894 64]],P 4194271 8 [P 4194271 12 [G 2096894 64,P 4194271 16 [P 33292033 4 [B]]],G 1048574 64]]
private theorem valid70 : Valid 38 524287 79228162514264337593543950336 [524287,37657,8191,127,13,11,34303,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert70 38 524287 79228162514264337593543950336 [524287,37657,8191,127,13,11,34303,131071] (by decide +kernel)

private def cert71 : Cert := P 851863 8 [P 2195383 8 [P 4194271 12 [G 2195384 64],P 3916327 16 [P 4194271 24 [P 5722111 24 [P 15665311 16 [G 5722112 64],P 33292033 6 [G 5722112 64,P 33554167 8 [P 2147483647 3 [B]]]],P 5722111 32 [G 4194272 64]],P 4194271 16 [P 67108351 2 [G 33554167 64],N 67108351 1 [N 2147483647 1 [G 33554168 64],B]],P 4194271 32 [L 3916328 250644992 30 [0,0,504,358,0,0]]],G 1162304 64,P 4194271 8 [B,P 33292033 4 [G 4194272 64]],P 13631383 2 [B,M 15665311 250644976 30 [56,0,0,0,14,120,0,120] [P 16777183 32 [G 15665312 64],P 16777183 16 [P 33554167 24 [G 16777184 64]],P 16777183 16 [P 33554167 24 [G 16777184 64]]],B,B,G 5722112 64,G 5766464 64,G 12074612 64,B,P 12074611 16 [G 5766464 64,G 5722112 64,P 33554167 8 [G 16777184 64,P 2147483647 16 [B,B],P 1464681601 16 [U 2147483647 8,B,B,B],P 33554167 16 [P 48298441 32 [P 772775071 2 [P 1073733343 32 [B]]],P 1545550207 8 [G 1073733343 32,B]]]],B,P 27046681 4 [P 33292033 24 [G 16777184 64],B,G 18741008 64,P 109051903 32 [B,B,P 865592857 2 [G 228319832 64,G 109051904 64],P 228319831 16 [G 109051904 64],B],P 109051903 32 [B,B,P 228319831 16 [G 109051904 64],B],P 366215167 2 [G 16777184 64],B,M 27046681 865493792 30 [0,60,1,72,0,0,0,0] [G 18741008 64]]]],G 585728 64,P 3916327 4 [P 15665311 2 [G 13631384 64,M 23065723 184525784 30 [53,0,38,8,70,0,0] [P 33554167 24 [G 23065724 64],P 109051903 3 [P 2147483647 6 [B],G 33554168 64]],B,B,B,G 5722112 64,P 23065723 8 [G 67108351 4,P 738197503 24 [B,B,P 11028376831 24 [B,M 44113507327 1411632234464 42 [0,58,26,187,0,24] [B]],B,U 366215168 64,B]],B],G 1162304 64,N 33292033 1 [G 4194272 64],P 3916327 24 [G 3018662 64],B,P 13631383 32 [B,P 33554167 8 [P 33554167 24 [G 16777184 64],P 109051903 3 [P 436204183 2 [B,G 109051904 64],P 2147483647 6 [B,B],G 33554168 64],G 16777184 64],B,B,B,P 15665311 16 [G 13631384 64],P 33292033 6 [P 67108351 64 [P 2147483647 6 [B]],P 738197503 24 [B,B,P 11028376831 16 [P 137437872127 8 [B],B,G 11028376831 12],B,U 366215168 64,B],G 16777184 64]]],C 0]
private def cuts71 : List State := [(38,524287,79228162514264337593543950336,[524287,37657,8191,127,13,11,34303,131071])]
private theorem valid71 : Valid 39 131071 151115727451828646838272 [131071,34303,11,13,127,8191,37657] := by
  refine checkTree_sound (cuts := cuts71) ?_ cert71 39 131071 151115727451828646838272 [131071,34303,11,13,127,8191,37657] (by decide +kernel)
  intro s hs
  simp only [cuts71, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid70

private def cert72 : Cert := P 274423 12 [P 428023 32 [P 524221 32 [G 428024 64]],P 524287 16 [P 851863 16 [P 851863 32 [P 1048573 32 [G 851864 64,P 1649023 32 [G 1048574 64]]],G 524288 64],P 524287 24 [G 524222 64,P 524287 32 [P 1649023 16 [G 1048573 32]],P 1649023 8 [P 1649023 16 [P 2195383 12 [G 1649024 64,G 2029568 64,P 13631383 32 [B,B,B,P 33554167 8 [G 16777184 64],P 228319831 32 [B,B,P 865599487 4 [M 865599487 27699183584 36 [0,0,55,0,149,28,0,0] [G 557627282 64],G 557627282 64,P 557627281 32 [P 2130434143 16 [U 557627282 64]],P 2130434143 6 [G 1826558648 64,P 4261412863 8 [P 7306234591 16 [G 2147483648 64],P 4261412863 24 [P 3620239238353 8 [U 2147483648 64],G 2147483648 64],G 2147483648 64]],B],B,G 109051904 64,B]]],P 2195383 12 [P 4194271 16 [P 4194271 24 [P 33292033 4 [G 33554167 8]],P 4194271 24 [P 13631383 8 [G 4194272 64]],G 2195384 64],G 1649024 64,G 2029568 64]],P 1649023 16 [P 2195383 12 [P 4194271 16 [P 4194271 24 [P 6848383 16 [G 4194272 64]],P 4194271 24 [P 6848383 16 [G 4194272 64]],G 2195384 64],G 1649024 64,G 2029568 64]],P 1649023 16 [G 1048574 64]]],G 428024 64]]
private theorem valid72 : Valid 40 53503 147573952589676412928 [53503,8191,127,13,991,34303] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert72 40 53503 147573952589676412928 [53503,8191,127,13,991,34303] (by decide +kernel)

private def cert73 : Cert := P 250951 8 [P 524287 4 [M 524287 12582888 24 [0,0,52,3,0,0] [P 585727 32 [P 1048573 32 [G 585728 64]],P 585727 24 [P 1162303 24 [G 585728 64,P 2195383 12 [P 3916327 16 [P 2147477503 8 [U 2195384 64],G 2195384 64],G 1162304 64,P 16777183 2 [G 2195384 64,B]]],P 1162303 24 [G 1048574 64,P 2195383 16 [G 1048574 64]]]],P 2147483647 12 [B,B,B,B,B,B],P 585727 24 [P 851863 32 [G 585728 64]],C 0],P 262111 16 [P 524287 16 [G 274424 64,P 524221 32 [P 524287 32 [P 581143 32 [P 1048573 32 [G 581144 64]]]]]],P 524287 4 [P 524287 24 [G 524222 64,P 2029567 8 [P 2029567 16 [P 2195383 12 [P 9640447 6 [P 39845887 3 [B],G 2195384 64],G 2029568 64]],P 2029567 16 [G 1048574 64]]],B,P 1048447 16 [G 524288 64],P 1048447 8 [P 4194271 4 [G 2195384 64,P 9640447 6 [P 9640447 12 [B,P 39845887 6 [G 33554168 64,P 278813767 2 [G 69703442 64,P 278813767 6 [P 2147483647 32 [B,B,N 35688161791 1 [G 35688161791 3]]]]]],G 4194272 64,P 33292033 3 [B,P 64946143 4 [P 64946143 32 [G 39845888 64],G 39845888 64],B],P 9640447 12 [P 33554167 8 [N 557627281 1 [G 33554168 64]]]],P 4194271 24 [P 4980127 24 [G 4194272 64]],B],P 4194271 3 [B,G 2029568 64,B,B],P 2029567 16 [G 1048574 64,P 2096893 32 [G 2029568 64,P 4194271 16 [P 4194271 24 [P 20856223 6 [G 4194272 64]],G 2096894 64]]]]],C 1,P 262111 32 [G 250952 64]]
private def cuts73 : List State := [(39,131071,151115727451828646838272,[131071,34303,11,13,127,8191,37657]),(40,53503,147573952589676412928,[53503,8191,127,13,991,34303])]
private theorem valid73 : Valid 41 34303 576460752303423488 [34303,991,11,13,19,127,8191] := by
  refine checkTree_sound (cuts := cuts73) ?_ cert73 41 34303 576460752303423488 [34303,991,11,13,19,127,8191] (by decide +kernel)
  intro s hs
  simp only [cuts73, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid71
  · exact valid72

private def cert74 : Cert := P 111487 4 [M 622477 19919264 30 [3235,1087,2073,1524,0,0,0] [G 566852 64,P 720763 32 [P 1048573 32 [G 720764 64]],B,P 1649023 8 [P 3584743 8 [G 1649024 64,G 2029568 64,B],P 1649023 16 [P 5825221 8 [G 1649024 64,G 2029568 64]]],P 1769863 8 [P 1769863 16 [P 2029567 32 [P 159353983 8 [G 2029568 64]]],G 720764 64,P 2029567 16 [P 3313903 16 [P 9640447 8 [G 3313904 64,P 64946143 32 [P 92274421 32 [G 64946144 64],P 2147477503 16 [B,B,B],P 64946143 32 [P 92274421 32 [N 2147483647 1 [U 2147483647 2]]],P 64946143 32 [N 2147483647 1 [U 92274422 64,N 2147483647 1 [B]],P 738197503 3 [G 738197503 64,P 94489008127 4 [B,B,B]]]]],G 2029568 64],P 9640447 4 [P 27388993 64 [P 39845887 24 [G 27388994 64],N 2147483647 4 [B],B],P 27388993 4 [P 39845887 24 [P 64946143 24 [G 28317824 64],G 28317824 64]],B],P 16777183 2 [B,B,B,B],G 1769864 64]],B,M 585727 18743264 24 [0,0,54,17,0] [G 566852 64,P 1048573 32 [P 1649023 24 [P 2029567 64 [U 1649024 64]],P 4534807 8 [G 1048574 64],P 2029567 16 [P 33548287 2 [G 2029568 64]]]],P 720763 24 [P 33548287 12 [U 720764 64,P 16777183 2 [B,B]],G 622478 64,P 4534807 8 [P 4534807 8 [G 1244954 64]],P 2029567 16 [P 2029567 16 [P 159353983 8 [G 2029568 64]]],P 1649023 16 [G 1048574 64,P 2029567 16 [G 1649024 64,P 9640447 6 [B,P 52768741 32 [G 52768741 32,G 41387624 64,G 39845888 64]]],P 2267407 16 [P 16777183 4 [P 159353983 12 [G 159353983 6],B,P 159353983 24 [P 738197503 4 [G 159353984 64],P 517900447 8 [G 159353984 64,P 1245985303 8 [G 159353984 64],P 738197503 8 [P 2147483647 64 [G 1476392192 64,P 2128155213823 4 [U 2147483648 64],N 35689201663 1 [G 2147483648 64]]]],G 155748164 64,N 2147483647 1 [U 299892728 64,B,P 35689201663 8 [B,G 35689201663 32],B],G 109051904 64,B]],G 1649024 64,G 2029568 64,N 37486591 1 [B,B,B,B]],P 4534807 8 [B,P 33548287 2 [B]],P 9640447 3 [B,G 2029568 64,P 33548287 2 [G 9640448 64,B]]]],B,B,B,G 585728 64,B,P 1649023 16 [G 524288 64],B,P 720763 16 [P 2029567 16 [G 1048574 64,P 16777183 2 [G 2029568 64,P 140509183 6 [B]]]],C 0,C 1],G 72644 64,G 68072 64,B,P 131071 24 [G 111488 64,G 68072 64],C 2,C 3,B,C 4]
private def cuts74 : List State := [(40,524287,1180591620717411303424,[524287,127,19,13,11,67,991,16381]),(40,131071,295147905179352825856,[131071,127,19,13,11,67,991,16381]),(41,37657,2251799813685248,[37657,67,11,13,127,8191]),(41,36607,288230376151711744,[36607,991,67,19,127,8191]),(41,34303,576460752303423488,[34303,991,11,13,19,127,8191])]
private theorem valid74 : Valid 42 8191 1125899906842624 [8191,127,19,13,11,67,991] := by
  refine checkTree_sound (cuts := cuts74) ?_ cert74 42 8191 1125899906842624 [8191,127,19,13,11,67,991] (by decide +kernel)
  intro s hs
  simp only [cuts74, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact valid61
  · exact valid67
  · exact valid68
  · exact valid69
  · exact valid73

private def cert75 : Cert := P 34303 24 [M 72643 435858 20 [0,0,0,15,0,0] [G 68072 64,B,M 111487 2675688 20 [4,18,0,0,0] [G 68072 64],P 131071 16 [G 68072 64],B,P 250951 8 [P 274423 16 [P 524287 16 [G 274424 64]],N 2013457 1 [P 2013457 8 [P 2013457 16 [G 1048574 64]],G 524288 64,P 4194271 32 [B,G 2013458 64,B]],P 428023 8 [G 274424 64,P 524287 16 [P 2013457 8 [P 2013457 12 [P 2195383 12 [P 4194271 16 [P 4194271 24 [P 52349881 2 [U 13631384 64,B]],G 2195384 64],P 4194271 24 [G 2195384 64]]],P 2013457 16 [G 1048574 64]],G 428024 64]],G 131072 64],B],N 131071 3 [B,G 53504 64,N 524287 4 [G 131072 64],B,B],B,B,G 10868 64,P 68071 8 [P 272287 4 [G 146408 64,N 140509183 1 [B,B,B,B,B],P 524287 8 [P 2029567 4 [G 524288 64],P 2029567 4 [B,P 2029567 16 [P 2178271 24 [G 2029568 64]]]],B,P 272287 24 [P 524287 16 [G 323342 64,G 272288 64]]],G 37658 64,P 131071 16 [P 274423 8 [G 131072 64]]],B,B,B,B,C 0]
private def cuts75 : List State := [(42,8191,1125899906842624,[8191,127,19,13,11,67,991])]
private theorem valid75 : Valid 43 991 137438953472 [991,67,11,13,19,127] := by
  refine checkTree_sound (cuts := cuts75) ?_ cert75 43 991 137438953472 [991,67,11,13,19,127] (by decide +kernel)
  intro s hs
  simp only [cuts75, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid74

private def cert76 : Cert := P 8191 12 [P 55711 3 [P 55711 8 [P 62983 8 [N 891391 1 [P 3565567 32 [B,B,B],B,G 524288 64,G 131072 64],P 131071 24 [G 62984 64]]],P 126943 2 [B,G 55712 64,B],P 55711 8 [G 16382 64]],G 7874 64,P 53503 4 [P 53503 8 [P 55711 8 [P 76603 12 [P 131071 24 [G 76604 64],P 131071 24 [G 63464 64],P 131071 24 [P 428023 8 [N 524287 6 [U 428024 64,P 4194271 2 [P 4194271 6 [N 33292033 1 [G 16777184 64,B,P 28524031 8 [G 28524031 32],G 28524032 64]],P 4194271 8 [G 1048574 64]]],G 131072 64],G 63464 64]],G 53504 64]],G 8192 64]]
private theorem valid76 : Valid 43 1741 8589934592 [1741,11,19,31,127] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert76 43 1741 8589934592 [1741,11,19,31,127] (by decide +kernel)

private def cert77 : Cert := N 74342707 1 [P 32505727 16 [P 74342707 12 [P 738196051 2 [P 1123549183 4 [P 71907006337 2 [N 71907006337 1 [P 326280027946111 8 [G 41441804116833151 6]],P 143814295423 8 [B,B],U 2147483648 64]]]]],G 28664768 64,P 32505727 24 [P 109576183 8 [G 32505728 64]],P 159363487 2 [B,P 637453951 3 [U 159363488 64,B],B,B,U 39845888 64],G 39845888 64,G 32505728 64,P 65011447 8 [P 159363487 6 [P 637453951 6 [P 1123549183 8 [G 637453952 64,P 281474439839743 2 [P 143814295423 8 [B,B],N 281474439839743 1 [B],U 2147483648 64]],G 159363488 64],B,P 2147483647 24 [G 1476392192 64,N 2147483647 32 [P 143814295423 8 [U 2147483648 64],P 143814295423 8 [U 2147483648 64]],U 1189483328 64,B,P 7241655601 6 [P 143814295423 8 [B],G 2147483648 64]],B],P 260045791 4 [M 260045791 4160732656 36 [0,495,89,149,0,0] [P 637453951 12 [N 2147483647 4 [B,N 2147483647 32 [U 2147483647 64],U 1189483304 64],P 1123549183 12 [P 1189483303 32 [P 2147483647 32 [G 1189483304 64]],P 1189483303 32 [P 2147483647 32 [G 1189483304 64]]]],P 1123549183 8 [G 260045792 64]],G 159363488 64,B,P 1189483327 32 [P 6179520511 32 [B,B,B,B,N 98859881647 1 [G 24718082048 64,P 133143444991 32 [B],P 133143444991 3 [B,B],G 71907006338 64,G 11442014804 64,P 66571722487 8 [P 549686607871 24 [G 98859881648 64,B,G 115866489632 64,P 1795296284671 2 [G 549686607872 64]],P 549686607871 2 [P 549686607871 4 [P 5222680100863 12 [G 549686607872 64]],G 66571722488 64]]]],B,G 1123549184 64,B,P 2147483647 16 [U 1123549184 64],P 2147483647 16 [U 1123549184 64]],P 458636287 8 [G 738196051 12,P 5336858623 32 [B,B,B,B,B,P 11300091463 8 [G 5336858624 64,B],P 33285860863 4 [G 5336858624 64,G 11300091464 64]]]],G 28664768 64,P 260045791 32 [P 876609463 8 [P 2147483647 6 [G 1123549184 64,P 7012875703 8 [P 7012875703 8 [G 2147483648 64],G 2147483648 64]]],B,P 7241655601 24 [N 115866489631 1 [G 7241655602 64,B],B,B,P 33285860863 4 [G 7241655602 64]],B],B,P 74342707 32 [G 65011448 64]],L 28664767 917272544 36 [0,4079,0,3300,1549,0,0]]
private theorem valid77 : Valid 37 1689607 158456325028528675187087900672 [1689607,262111,11,19,2143,253951,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert77 37 1689607 158456325028528675187087900672 [1689607,262111,11,19,2143,253951,524287] (by decide +kernel)

private def cert78 : Cert := P 9960217 3 [B,G 8126432 64,P 9960217 32 [P 9960217 32 [P 16252861 32 [G 16252861 32]],G 8126432 64],P 39845887 32 [P 128410207 6 [P 637453951 2 [G 159363488 64,N 2147483647 3 [U 256820414 64],B,B,B],B,P 159363487 12 [G 128410208 64,P 637453951 4 [G 2147483647 4],P 2147483647 24 [B]],N 2147483647 1 [U 54493184 64],G 54493184 64],B,P 2147483647 4 [B,P 2147483647 12 [B],U 54493184 64,B],B,B,B,G 32505728 64,P 260045791 32 [P 2147483647 24 [L 2080366304 133143443456 42 [0,1129,1998,83,0,0,645],P 4261412863 8 [P 6920634367 16 [G 4261412864 64,P 12359032831 8 [P 81594105727 4 [G 12359032832 64],P 81594105727 4 [G 12359032832 64],P 81594105727 3 [P 266286886783 32 [P 1581956202367 3 [P 57140244905983 8 [B,B],G 266286886784 64]],B]]],M 6920634367 110730149872 36 [0,3,10,17,0,0,0] [G 6975114247 32]],B,B,P 4261412863 16 [P 4261412863 24 [G 2147483648 64],G 2147483648 64]],B,B,N 2147483647 3 [P 2147483647 6 [G 260045792 64],G 260045792 64],G 159363488 64,B,P 6920634367 24 [P 274842779713 6 [U 6975114248 64,B],G 4261412864 64,B,B,P 266286891007 8 [G 6975114248 64,G 6920634368 64,N 266286891007 1 [B]]],B,B,B],P 57329497 16 [M 57329497 1834543904 30 [0,0,0,0,35,0,0] [P 159363487 16 [U 57329498 64],N 2147483647 1 [G 2147483647 24]],G 39845888 64,G 54493184 64]],G 6795008 64,P 32505727 3 [B,P 54493183 8 [P 114041887 8 [G 54493184 64,B],P 260045791 4 [G 114041888 64,P 260045791 12 [B],P 1123549183 3 [G 114041888 64]]],G 16777184 64],P 9960217 32 [P 16252861 32 [G 9960218 64]],G 6758432 64,C 0,B,P 9960217 16 [P 16777183 24 [P 16777183 24 [G 16252862 64]],P 16777183 16 [P 39845887 12 [P 39845887 24 [G 16777184 64],P 65011447 8 [G 16777184 64,P 1123549183 12 [B]],G 16777184 64],G 9960218 64],P 16777183 16 [P 39845887 12 [P 39845887 24 [G 16777184 64],P 65011447 8 [G 16777184 64,P 2147483647 6 [P 98099871871 8 [B,B,B]]],G 16777184 64],G 9960218 64],P 16252861 32 [G 13697024 64,G 9960218 64]]]
private def cuts78 : List State := [(37,1689607,158456325028528675187087900672,[1689607,262111,11,19,2143,253951,524287])]
private theorem valid78 : Valid 38 524287 19807040628566084398385987584 [524287,253951,2143,127,19,11,1663,262111] := by
  refine checkTree_sound (cuts := cuts78) ?_ cert78 38 524287 19807040628566084398385987584 [524287,253951,2143,127,19,11,1663,262111] (by decide +kernel)
  intro s hs
  simp only [cuts78, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid77

private def cert79 : Cert := P 1689607 8 [P 6795007 4 [G 6034688 64,P 39845887 32 [P 54493183 12 [P 2130434143 8 [N 2147483647 3 [U 256820414 64],B,B,B],P 128410207 16 [U 54493184 64,P 2147483647 32 [G 2130434144 64,B]],N 2130434143 1 [U 54493184 64]],B,B,B,B,G 32505728 64,P 260045791 32 [P 2147483647 24 [P 4261412863 24 [G 2130434144 64,G 2147483648 64],B,G 2130434144 64],B,N 2147483647 3 [P 2147483647 6 [G 2147483647 6],G 260045792 64],P 4261412863 64 [P 266286891007 8 [B],P 274842779647 8 [B],B,B,P 266286891007 8 [B,B]],B,B,B]],P 32505727 3 [B,P 54493183 8 [P 114041887 8 [G 54493184 64]]],G 5722112 64,G 6758432 64,P 32505727 3 [G 28664768 64,G 13697024 64,N 2147483647 2 [P 2147483647 12 [B],B,U 39845888 64],G 23065724 64,P 65011447 8 [P 458636287 2 [P 1123549183 4 [G 148685414 64],B,B,P 2147483647 32 [N 2147483647 64 [P 143814295423 8 [G 143814295423 12]],U 2147483647 32,B,P 7241655601 6 [P 143814295423 8 [B],G 2147483648 64]]],P 65011447 16 [P 260045791 8 [P 2080366303 2 [G 1123549184 64]]],G 28664768 64,P 260045791 32 [P 876609463 8 [P 2147483647 6 [G 1123549184 64,P 7012875703 8 [P 7012875703 8 [P 8321465311 16 [G 7012875704 64]],G 2147483648 64]]],P 7241655601 32 [N 115866489631 1 [B,B],B,B,N 115866489631 1 [B,G 33285860864 64]],B],P 74342707 32 [G 65011448 64]]],B,M 8126431 195034344 30 [0,134,42,0,0,253,0] [G 6795008 64,P 32505727 8 [G 8126432 64],P 32505727 8 [G 8126432 64]],B],G 1170752 64,P 8126431 32 [B,P 1123549183 3 [G 32505728 64,B],B,B],P 3017341 32 [G 1689608 64],P 6795007 4 [G 6034688 64,P 57329497 32 [B,B,B,B,B,L 54493184 3487563776 30 [0,16,0,36,0,0],B,P 129006853 16 [G 54493184 64]],P 54493183 24 [B],G 5722112 64,G 6758432 64,P 28664767 32 [G 74342707 8,G 13697024 64,B],B,P 6795007 32 [G 5722112 64,G 6034688 64],B,B],C 0]
private def cuts79 : List State := [(38,524287,19807040628566084398385987584,[524287,253951,2143,127,19,11,1663,262111])]
private theorem valid79 : Valid 39 262111 37778931862957161709568 [262111,1663,11,19,127,2143,253951] := by
  refine checkTree_sound (cuts := cuts79) ?_ cert79 39 262111 37778931862957161709568 [262111,1663,11,19,127,2143,253951] (by decide +kernel)
  intro s hs
  simp only [cuts79, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid78

private def cert80 : Cert := P 1048447 12 [M 1170751 28098024 24 [0,4,26,20,0,0,0] [P 1689607 32 [P 2096893 32 [G 1689608 64],G 1170752 64],P 1698751 16 [M 3405823 54493168 30 [0,0,352,591,296,14,0,0] [G 1170752 64,G 1689608 64,G 1698752 64,P 4980127 16 [P 6758431 24 [G 4980128 64,P 24138727 8 [G 4980128 64]],P 12069367 8 [G 4980128 64,P 79682047 2 [G 24138728 64,B,G 39845888 64]],G 3405824 64]],P 3017341 32 [G 1689608 64],G 1689608 64,G 1170752 64,P 3405823 16 [G 3405823 32,P 16777183 4 [G 2096894 64],P 6034687 16 [L 2096894 134201216 36 [0,0,20726,2425,0,7168,0]],P 3405823 24 [P 16777183 6 [G 3405824 64]],P 6758431 12 [P 6758431 24 [G 3405824 64],P 12069367 8 [B,P 96554911 2 [G 24138728 64,P 96554911 8 [N 2147483647 1 [U 96554912 64],P 637532953 32 [U 2147483647 4,B]],G 39845888 64]],G 3405824 64,P 12069367 8 [G 6758432 64,P 16777183 12 [P 24138733 32 [P 39845887 24 [G 24138734 64]]],P 24138727 8 [P 39845887 24 [G 24138728 64],P 96554911 4 [G 39845888 64,P 637532953 24 [L 96554912 6179514368 36 [0,0,0,0,171,0],B,B],N 1274910943 1 [U 39845888 64]],B]]],P 6758431 8 [G 6034688 64,P 57329497 32 [B,B,B,B,B,L 54493184 3487563776 30 [0,1,16,36,0,0,0],B,P 129006853 16 [G 54493184 64]],P 54493183 24 [B,B],G 5722112 64,M 28664767 917272544 30 [0,0,0,68,51,0,0] [B,G 13697024 64,B],B,P 6795007 32 [G 5722112 64,G 6034688 64],P 18732031 6 [P 46137211 8 [U 28664768 64,G 13697024 64,G 39845888 64],B,G 6795008 64,G 13697024 64,P 54493183 6 [G 39845888 64],P 54493183 6 [B,G 39845888 64]]]]]],P 1048447 24 [P 3405823 8 [P 3405823 16 [G 2096894 64],P 16777183 32 [B,B,N 2147483647 32 [P 143814295423 8 [U 2147483648 64],B]]],P 3405823 8 [G 1048574 64,P 3405823 16 [P 8126431 16 [G 3405824 64],P 32505727 2 [G 8126432 64,P 1123549183 3 [G 32505728 64,B],B]]]],C 0,M 1170751 28098024 24 [1,4,26,20,0,0,0,3] [P 1508671 32 [G 1170752 64],M 1689607 54067424 30 [985,225,277,1192,78,0,591,89] [P 2096893 32 [G 1689608 64],G 1170752 64,P 2096893 32 [G 1170752 64,G 1689608 64,G 1698752 64,P 3017341 32 [P 3405823 32 [G 3017342 64],P 3017341 32 [P 8126431 16 [G 3017342 64]]]]]]]
private def cuts80 : List State := [(39,262111,37778931862957161709568,[262111,1663,11,19,127,2143,253951])]
private theorem valid80 : Valid 40 253951 1180591620717411303424 [253951,2143,127,19,11,1663,8191] := by
  refine checkTree_sound (cuts := cuts80) ?_ cert80 40 253951 1180591620717411303424 [253951,2143,127,19,11,1663,8191] (by decide +kernel)
  intro s hs
  simp only [cuts80, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid79

private def cert81 : Cert := P 4194271 16 [P 6758431 24 [P 8126401 24 [G 4194272 64],G 4194272 64],P 8126401 12 [P 57329497 2 [P 67108351 8 [P 260046847 4 [P 536866807 8 [G 520029464 64,P 1274910943 12 [G 536866808 64]],P 39527119903 16 [B,B,B,B]],P 260046847 8 [G 67108352 64]],B,P 308803237 24 [B,U 57329498 64,P 12359032831 8 [G 2147483648 64],B],B,G 39845888 64],G 4194272 64,P 24138727 8 [P 24138727 16 [P 39845887 24 [G 24138728 64]],N 260046847 1 [P 159363943 12 [P 260046847 16 [P 1073733343 8 [G 260046848 64]],P 1073733343 3 [P 8320475263 16 [N 65745987583 1 [G 8320475264 64,B],G 2147483648 64]],P 8588877823 8 [B,B,B,P 8588877823 8 [P 11972809087 8 [G 8588877824 64]],G 2147483648 64]],G 159363944 64,G 65003714 64,P 260046847 8 [G 96554912 64,N 2147483647 1 [U 96554912 64]],G 96554912 64,P 260046847 64 [B,P 2147483647 4 [U 260046848 64],B,B]]]],G 3405824 64,P 8126401 16 [G 6758432 64,P 12069367 16 [P 16252801 32 [P 24138733 32 [G 16252802 64]],P 32251903 8 [P 39845887 16 [P 39845887 32 [P 153196543 12 [G 39845888 64],N 1274910943 1 [U 39845888 64,P 1073733343 2 [B]]],P 39845887 32 [G 33554168 64],G 33554168 64]]],P 12069367 16 [G 6758432 64],P 13094461 12 [P 24138727 16 [G 16252802 64],P 39845887 6 [G 33554168 64,G 31344224 64,P 96554911 8 [P 104755687 12 [P 1073733343 2 [G 104755688 64,B],G 39845888 64],G 39845888 64,P 96554911 16 [P 104755687 24 [G 96554912 64]]],P 260046847 24 [G 96554912 64,B,B,B],P 39845887 32 [P 54493183 32 [G 39845888 64]],P 39845887 32 [P 39845887 32 [P 54493183 32 [P 1073733343 2 [G 54493184 64]]],G 31344224 64,P 52377847 32 [G 39845888 64]]],P 24138727 16 [P 39845887 12 [P 96554911 8 [G 39845888 64,N 1274910943 1 [U 39845888 64]],G 24138728 64]],P 67108351 3 [G 39845888 64,P 67108351 24 [G 39845888 64],B,P 96554911 16 [G 39845888 64],B,P 67108351 16 [P 260046847 8 [G 39845888 64],P 67108351 24 [N 2147483647 1 [N 2147483647 24 [U 536866808 64]]],G 39845888 64]]]]]
private theorem valid81 : Valid 38 1508671 154742504910672534362390528 [1508671,131071,127,31,19,1663,1048447] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert81 38 1508671 154742504910672534362390528 [1508671,131071,127,31,19,1663,1048447] (by decide +kernel)

private def cert82 : Cert := P 260046847 6 [N 2147483647 12 [N 2147483647 32 [P 469586212993 2 [U 2147483648 64]]],G 33554168 64]
private theorem valid82 : Valid 36 28664767 162259276829213363391578010288128 [28664767,1689607,31,8191,524287,4194271] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert82 36 28664767 162259276829213363391578010288128 [28664767,1689607,31,8191,524287,4194271] (by decide +kernel)

private def cert83 : Cert := P 136054783 64 [P 260046847 24 [G 136054784 64],B,B,B]
private theorem valid83 : Valid 36 13697023 166153499473114484112975882535043072 [13697023,1689607,2143,31,8191,524287,4194271] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert83 36 13697023 166153499473114484112975882535043072 [13697023,1689607,2143,31,8191,524287,4194271] (by decide +kernel)

private def cert84 : Cert := M 74342707 223028121 30 [0,0,8,10,0,0,0,0] [P 79682047 24 [P 136054783 32 [G 79682048 64],G 46768832 64,P 89391103 24 [G 46768832 64,P 148685413 32 [G 136054784 64]]],P 74342707 24 [G 39845888 64,P 458636287 4 [G 79682048 64,P 148685413 32 [P 1073733343 4 [P 1189483303 8 [N 2147483647 32 [U 1189483304 64],N 2147483647 24 [N 2147483647 32 [U 2147483647 64],U 1189483304 64]]]],P 738197503 3 [B]]],M 89391103 1072693236 36 [0,0,0,1281,0,58,0,0] [P 154383967 24 [P 260046847 32 [P 1123549183 8 [G 308767934 64]],P 1123549183 4 [N 2147483647 4 [B],G 260046848 64,P 1189483303 8 [P 71906582023 3 [P 137437872127 8 [B,B],N 71906582023 1 [B],G 2147483648 64],G 1123549184 64]],P 637532953 12 [G 148685414 64]],P 637532953 4 [U 2147483647 2],P 2147483647 24 [B,B],M 71906582023 2301010624736 42 [0,115,0,115,0,0] [B,B,B,B],P 136054783 32 [G 89391104 64],P 738196051 3 [B,P 7241655601 16 [P 137437872127 8 [G 137437872127 16],G 2147483648 64],B,P 1189483327 6 [U 738196052 64,U 738197504 64],G 260046848 64],P 888607807 32 [P 1123549183 32 [P 1123549183 32 [G 1073733344 64],P 1123549183 32 [G 1073733344 64],G 1073733344 64],P 6179520511 24 [B,P 115866489631 12 [B,B,B,B],N 71907006337 1 [G 71907006337 24],P 27171578191 2 [B,L 27171578191 1738981004224 42 [0,0,0,0,313,0,56]],P 71907006337 16 [B,B,B,B],M 6179520511 49436164088 36 [0,0,17,0,0,0] [B,B,P 71907006337 32 [L 71907006337 1725768152088 48 [0,0,7176,0,0,0],B,P 35184094183423 8 [U 49436164094 64],B]],G 2147483648 64],B,G 458636288 64,B,B,B,G 738196052 64,G 738197504 64,P 1123549183 32 [P 1123549183 32 [G 1073733344 64],G 1073733344 64],B,P 5170081753 32 [B,B,B,B,B,P 65745987583 2 [G 23619436544 64,U 56103010304 64,B]],P 1189483327 12 [P 2147483647 16 [P 6179520511 8 [P 35184094183423 8 [U 2147483648 64],P 23619436543 3 [B,L 23619436543 94477746172 42 [0,0,0,0,186,0,0,0]],G 2147483648 64],U 1189483328 64,P 7241655601 6 [P 143814295423 8 [B],P 115866489631 8 [U 7241655602 64,B,B],G 2147483648 64],P 2147483647 32 [P 143814295423 8 [U 2147483648 64]]],P 2147483647 16 [P 5336858623 12 [N 65745987583 1 [G 2147483648 64],G 2147483648 64],U 1123549184 64],N 2147483647 12 [P 35184094183423 8 [U 2147483648 64]],P 2147483647 32 [U 1189483328 64],P 2147483647 16 [P 5336858623 12 [P 28051505113 2 [G 2147483648 64],G 2147483648 64],G 1123549184 64],P 1834545151 32 [G 1189483328 64,P 2147483647 32 [U 2147483647 64]]]]],B,B,B,N 1123549183 1 [G 33554168 64],C 0,C 1,G 46768832 64,B,B,G 39845888 64,B]
private def cuts84 : List State := [(36,28664767,162259276829213363391578010288128,[28664767,1689607,31,8191,524287,4194271]),(36,13697023,166153499473114484112975882535043072,[13697023,1689607,2143,31,8191,524287,4194271])]
private theorem valid84 : Valid 37 4194271 2535301200456458802993406410752 [4194271,524287,8191,11,19,31,2143,1689607] := by
  refine checkTree_sound (cuts := cuts84) ?_ cert84 37 4194271 2535301200456458802993406410752 [4194271,524287,8191,11,19,31,2143,1689607] (by decide +kernel)
  intro s hs
  simp only [cuts84, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid82
  · exact valid83

private def cert85 : Cert := P 16777183 6 [P 28664767 16 [P 28664767 32 [P 39845887 24 [U 28664768 64]],G 16777184 64,P 109576183 8 [G 16777184 64,P 109576183 8 [P 1123549183 12 [G 109576184 64]]]],C 0,B,B,P 39845887 12 [G 16777184 64,P 67108351 12 [G 16777184 64]],P 39845887 8 [G 32505794 64,G 16777184 64,P 67108351 8 [N 2147483647 8 [B]],P 79682047 6 [B,U 39845888 64,B]],G 9648998 64,P 39845887 8 [G 39845887 24],G 13697024 64,P 46768831 6 [G 32505794 64,P 74342707 12 [L 67108352 4294934528 30 [4,0,28,15,1,0,0],G 46768832 64],B,B,P 738197503 12 [N 2147483647 2 [B],N 2147483647 32 [P 56096150527 8 [B,B,B,G 56096150527 2],U 1476392192 64,U 1189483328 64,B,P 2199006445567 4 [U 2147483648 64]],B],P 738197503 16 [B,B,B]],P 39845887 8 [G 32505794 64,P 67108351 16 [G 39845888 64],P 219125593 2 [G 67108352 64,N 2147483647 1 [N 2147483647 24 [U 536866808 64]],B],P 219125593 2 [B,G 39845888 64,B]]]
private def cuts85 : List State := [(37,4194271,2535301200456458802993406410752,[4194271,524287,8191,11,19,31,2143,1689607])]
private theorem valid85 : Valid 38 1689607 79228162514264337593543950336 [1689607,131071,2143,31,19,11,8191,524287] := by
  refine checkTree_sound (cuts := cuts85) ?_ cert85 38 1689607 79228162514264337593543950336 [1689607,131071,2143,31,19,11,8191,524287] (by decide +kernel)
  intro s hs
  simp only [cuts85, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid84

private def cert86 : Cert := P 9648997 16 [G 8126402 64,P 16777183 12 [M 32251903 258015224 30 [0,0,0,0,50,45,0,56] [P 39845887 12 [G 33554168 64,P 219125593 4 [U 39845888 64,P 637532953 3 [G 219125594 64,B]]],P 33554167 32 [G 32251904 64]],G 9648998 64,M 32251903 258015224 30 [0,0,0,0,50,0,0,56] [N 366215167 1 [G 33554168 64,P 366215167 32 [B]],P 260046847 16 [B,B,B,B],P 136054783 32 [B,B,B,B],P 557385727 16 [B,B],P 33554167 32 [G 32251904 64]],P 16777183 24 [P 33554167 16 [G 33554167 64]],G 13697024 64,P 33554167 8 [G 16777184 64],P 32505793 8 [P 39845887 12 [G 33554168 64,P 79682047 12 [U 39845888 64,P 637532953 3 [P 2929720831 32 [N 12000136527871 1 [P 28570114064383 2 [B],B],G 2929720831 64],B]]],P 33554167 16 [P 1123549183 12 [G 33554168 64]],G 16777184 64],M 32251903 258015224 30 [0,0,0,50,45,0,0,56] [P 33554167 16 [P 2147483647 6 [G 33554168 64]],P 33554167 32 [G 32251904 64]],P 16777183 32 [P 33554167 24 [G 16777184 64]]],G 8503424 64,P 9648997 32 [G 8126402 64],L 6795008 434880512 30 [0,124,0,255,0,28,0],P 9648997 32 [G 8503424 64,G 8126402 64],G 5586944 64,P 16777183 16 [G 5586944 64,P 16777183 16 [P 1123549183 6 [P 1123549183 12 [G 1123549183 12],U 16777184 64],P 67108351 8 [G 16777184 64]],P 16777183 16 [P 16777183 64 [P 1264952257 12 [U 16777184 64]]],G 8503424 64,G 8126402 64],P 16777183 16 [G 8503424 64,G 8126402 64]]
private theorem valid86 : Valid 38 3405823 20282409603651670423947251286016 [3405823,131071,2143,127,31,19,11,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert86 38 3405823 20282409603651670423947251286016 [3405823,131071,2143,127,31,19,11,8191,524287] (by decide +kernel)

private def cert87 : Cert := P 16777183 6 [P 108973063 2 [G 33554168 64,M 108973063 6974276032 36 [0,0,207,13,1222,0,0] [G 557385727 6,B],B,G 54493184 64],P 67108351 6 [G 16777184 64],B,P 557385727 8 [B,N 2181560338423 1 [P 143814295423 8 [B],U 2147483648 64],G 67108352 64,B]]
private theorem valid87 : Valid 38 1658623 2535301200456458802993406410752 [1658623,131071,2143,127,1663,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert87 38 1658623 2535301200456458802993406410752 [1658623,131071,2143,127,1663,8191,524287] (by decide +kernel)

private def cert88 : Cert := P 16777183 6 [P 16777183 24 [P 54493183 16 [G 16777184 64]],P 54493183 4 [G 33554168 64,P 54493183 32 [M 108973063 1743569008 30 [1,0,17,0,0,0] [G 54493184 64]],M 114041887 912335096 30 [0,0,14,6,0,0,0] [G 108973064 64,G 54493184 64,P 1073733343 2 [N 6740643967 1 [G 4160741384 64,B,P 4160741383 16 [P 6740643967 16 [G 4160741384 64]],B,P 4160741383 16 [P 143814295423 8 [G 13948552064 64,B,B,B],P 6740643967 16 [G 4160741384 64]],G 2147483648 64],N 6740643967 1 [U 4160741384 64,B,P 4160741383 16 [G 2147483648 64],G 2147483648 64],B,N 2147483647 4 [U 1073733344 64],G 260046848 64]],B],G 8503424 64,P 136054783 24 [N 1123549183 1 [B],B,B,B,G 67108352 64,B]]
private theorem valid88 : Valid 38 1698751 633825300114114700748351602688 [1698751,131071,2143,31,1663,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert88 38 1698751 633825300114114700748351602688 [1698751,131071,2143,31,1663,8191,524287] (by decide +kernel)

private def cert89 : Cert := P 6758431 24 [P 16777183 16 [G 6758432 64],P 16777183 12 [P 33554167 8 [B,B,P 54493183 16 [G 33554168 64]],P 33554167 12 [G 16777184 64],P 39845887 8 [P 888607351 6 [B,B,U 79682048 64,U 2147483647 24],P 39845887 24 [P 54493183 32 [G 39845888 64]],G 33554168 64]],P 16777183 16 [G 6758432 64,P 33292033 8 [P 67108351 6 [N 2147483647 12 [B]],G 16777184 64]],P 16777183 12 [P 67108351 4 [B,U 33292034 64,P 1264952257 12 [U 2147483647 64,G 67108352 64]],P 79682047 32 [P 158119063 12 [G 79682048 64,B],B,B,U 39845888 64,B],P 39845887 8 [G 33292034 64,P 79682047 12 [N 1484909653 1 [G 67108352 64],P 637532953 3 [U 79682048 64,U 2147483647 16],G 67108352 64]]]]
private theorem valid89 : Valid 38 2923051 39614081257132168796771975168 [2923051,131071,127,19,1663,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert89 38 2923051 39614081257132168796771975168 [2923051,131071,127,19,1663,8191,524287] (by decide +kernel)

private def cert90 : Cert := P 8126401 32 [G 6758432 64]
private theorem valid90 : Valid 38 6034687 2535301200456458802993406410752 [6034687,131071,127,31,19,1663,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert90 38 6034687 2535301200456458802993406410752 [6034687,131071,127,31,19,1663,8191,524287] (by decide +kernel)

private def cert91 : Cert := P 158119063 32 [B,B,B,L 108973064 6974276096 36 [0,0,13,757,69,0,0],G 154383968 64,B,G 209511391 24,B,B,G 256820413 32,P 1275065983 2 [B,B],B,B,P 1275065983 2 [B,P 12359032831 12 [P 12359032831 6 [N 98860193287 1 [G 12359032832 64]],G 2147483648 64],P 4160716831 2 [B,G 2147483648 64],G 617535872 64,P 4261412863 32 [B,G 2147483648 64],G 1275065983 12,B],G 153196544 64,N 2147483647 1 [U 209511392 64,G 260046848 64,B],P 4261412863 24 [B,B,G 4160716832 64,B,B,B,M 6920634367 110730149872 36 [0,6,0,0,17,1,0,10,0] [M 6920634367 221460299744 42 [0,0,672,0,1192,0,0,0] [P 12359032831 16 [P 98860193287 4 [U 12359032832 64]]],P 12359032831 16 [G 6975114248 64]]],B,B]
private theorem valid91 : Valid 37 4194271 20282409603651670423947251286016 [4194271,524287,8191,1663,19,31,127,1508671] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert91 37 4194271 20282409603651670423947251286016 [4194271,524287,8191,1663,19,31,127,1508671] (by decide +kernel)

private def cert92 : Cert := P 33292033 16 [P 54493183 16 [G 33292034 64],P 67108351 8 [P 67108351 64 [N 2147483647 1 [N 4261412863 1 [P 4261412863 8 [G 2147483648 64],G 2147483648 64]],P 2147483647 12 [B]],G 33292034 64,G 54493184 64,P 1743768583 8 [P 8522760703 32 [B,G 68718952447 3,B],B,N 4261412863 1 [P 4261412863 8 [G 2147483648 64],G 2147483648 64],B]]]
private theorem valid92 : Valid 37 9648997 1267650600228229401496703205376 [9648997,524287,1663,127,131071,1508671] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert92 37 9648997 1267650600228229401496703205376 [9648997,524287,1663,127,131071,1508671] (by decide +kernel)

private def cert93 : Cert := N 260046847 1 [N 1264952257 1 [P 2147483647 24 [B],G 67108352 64,P 1264952257 2 [B]],P 1743768583 16 [G 1032053054 64,B,B,B,B,B,G 1264952258 64,M 6920634367 221460299744 42 [0,0,0,1192,89,672,0] [B,B,G 4261412864 64,P 68718952447 32 [B,B,B,B]],B],G 209511392 64,G 52377848 64,B,B,G 54493184 64,N 1743768583 1 [G 67108352 64,N 2147483647 1 [B]],B,P 260046847 8 [G 54493184 64],G 67108352 64,B]
private theorem valid93 : Valid 37 4980127 20282409603651670423947251286016 [4980127,524287,1663,31,127,131071,1508671] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert93 37 4980127 20282409603651670423947251286016 [4980127,524287,1663,31,127,131071,1508671] (by decide +kernel)

private def cert94 : Cert := M 31344223 94032669 36 [0,1205,0,1338,1988,1061,0,0] [P 33292033 16 [P 39845887 32 [G 33292034 64,P 54493183 32 [G 39845888 64],G 31344224 64,P 54493183 32 [G 39845888 64,P 54493183 32 [G 39845888 64]]],P 39845887 32 [G 33292034 64],P 52377847 16 [P 54493183 32 [G 39845888 64],P 67108351 24 [G 54493184 64,P 67108351 32 [G 54493184 64]],G 31344224 64,G 39845888 64,P 79682047 16 [P 67108351 24 [U 33292034 64],L 52377848 3352182272 36 [41,0,2008,1643,0,0],P 79682047 32 [L 67108352 4294934528 30 [4,0,0,26,8,0,0,0]],P 108973063 16 [G 67108352 64,P 1676091103 2 [G 67108352 64],P 260046847 12 [G 67108352 64]],P 79682047 24 [P 108973063 32 [G 79682048 64],N 1743768583 1 [U 108973064 64,P 2147205121 24 [B],P 536866807 8 [P 13948552063 16 [B,P 49436125183 2 [G 13948552064 64]]]],P 637532953 4 [U 79682048 64,P 536866807 8 [P 2147483647 32 [U 536866808 64]]]],P 79682047 24 [P 260046847 8 [G 108973064 64,P 2147483647 24 [U 260046848 64]],P 154383967 16 [G 79682048 64]],G 67108352 64]],G 31344224 64,P 67108351 12 [G 39845888 64,P 104755687 8 [P 1676091007 16 [B,B,B,P 2147205121 16 [P 2147483647 32 [P 3352182013 32 [G 2147483648 64]]],B],G 79682048 64,N 1676091007 1 [G 104755688 64,P 1676091007 2 [G 536866808 64,B]],P 104755687 32 [P 536866807 8 [G 104755688 64]]],P 79682047 16 [P 104755687 24 [P 536866807 8 [G 104755688 64]],P 104755687 32 [G 79682048 64]]],G 32251904 64],B,P 39845887 12 [P 57329497 16 [G 39845888 64,L 54493184 3487563776 30 [0,0,0,36,0,0,0],P 158119063 64 [G 108973064 64,G 79682048 64,G 128410208 64,P 2147483647 32 [B,B,B,P 12359032831 3 [G 4261412864 64,N 98860193287 1 [G 12359032832 64,B]]],P 2147483647 24 [B],B]],P 57329497 16 [G 39845888 64,L 54493184 3487563776 30 [0,0,0,36,0,0,0]],P 79682047 8 [P 308803237 4 [P 1275065983 4 [G 308803238 64],U 158119064 64,G 2064105853 2,N 2147483647 3 [U 256820414 64],B,B],P 108973063 16 [U 54493184 64],G 54493184 64,B,B]],C 0,P 39845887 16 [G 16777184 64],P 57329497 6 [M 57329497 1834543904 30 [0,0,31,35,0,0] [G 39845888 64],P 79682047 12 [P 260046847 12 [G 67108352 64],L 67108352 4294934528 36 [224,0,0,1660,496,0,0],P 260046847 8 [G 260046847 16]],P 2147483647 6 [B,B,B],G 39845888 64,B,P 154383967 4 [B,P 260046847 16 [G 308767933 32,P 1676090887 3 [N 2147483647 6 [P 98872254463 4 [G 2147483648 64]],G 536866808 64]],P 2147205121 24 [B,B,B],G 79682048 64,N 2147205121 1 [G 1676090888 64,G 260046848 64,B],B]],B,C 1,C 2,B,M 32251903 1032060896 30 [0,0,37,51,6,62,30,0] [G 31344224 64]]
private def cuts94 : List State := [(37,4194271,20282409603651670423947251286016,[4194271,524287,8191,1663,19,31,127,1508671]),(37,9648997,1267650600228229401496703205376,[9648997,524287,1663,127,131071,1508671]),(37,4980127,20282409603651670423947251286016,[4980127,524287,1663,31,127,131071,1508671])]
private theorem valid94 : Valid 38 1508671 633825300114114700748351602688 [1508671,131071,127,31,19,1663,8191,524287] := by
  refine checkTree_sound (cuts := cuts94) ?_ cert94 38 1508671 633825300114114700748351602688 [1508671,131071,127,31,19,1663,8191,524287] (by decide +kernel)
  intro s hs
  simp only [cuts94, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid91
  · exact valid92
  · exact valid93

private def cert95 : Cert := P 16777183 8 [P 18732031 12 [G 16777184 64,P 54493183 6 [B,P 54493183 16 [P 1073733343 2 [G 54493184 64]],G 33554168 64],P 33554167 12 [P 111075931 8 [G 33554168 64]],P 54493183 6 [P 54493183 16 [P 108973063 16 [G 54493184 64]],G 33554168 64]],G 5722112 64,G 6758432 64,P 16777183 16 [G 6758432 64],P 16777183 12 [P 67108351 64 [U 33292034 64,P 1464681601 16 [B,B]],P 67108351 64 [P 2147205121 16 [B]],B]]
private theorem valid95 : Valid 38 2524453 19807040628566084398385987584 [2524453,131071,127,11,1663,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert95 38 2524453 19807040628566084398385987584 [2524453,131071,127,11,1663,8191,524287] (by decide +kernel)

private def cert96 : Cert := M 8503423 204082152 30 [54,0,0,232,43,136,29,0,118] [M 9648997 308767904 30 [0,122,0,33,47,202,0,58] [P 16777183 24 [G 9648998 64]],G 6795008 64,P 9648997 32 [G 8503424 64],P 9648997 32 [G 8503424 64],P 16777183 16 [G 6758432 64],M 9073327 290346464 36 [0,7719,13727,0,3315,0,0,3623] [P 16777183 24 [G 8503424 64],P 16777183 16 [P 33554167 12 [G 16777184 64]],P 16777183 16 [P 33554167 16 [G 16777184 64]],P 16777183 16 [G 13094462 64,P 32505793 12 [G 16777184 64]],G 8503424 64],P 13094461 24 [P 16777183 24 [P 33554167 16 [G 16777184 64]],G 8503424 64]]
private theorem valid96 : Valid 38 4194271 316912650057057350374175801344 [4194271,2143,127,31,19,11,1663,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert96 38 4194271 316912650057057350374175801344 [4194271,2143,127,31,19,11,1663,8191,524287] (by decide +kernel)

private def cert97 : Cert := M 6795007 27180028 30 [49,0,0,79,0,106,0,0,0] [B,P 8126401 32 [L 6758432 432539648 30 [0,124,49,255,0,28,0]],P 8126401 32 [P 8126401 32 [G 6758432 64],L 5722112 366215168 30 [0,123,34,253,0,27,0],L 6758432 432539648 30 [0,124,0,255,0,28,0],G 5586944 64],B,P 72586561 24 [P 136054783 12 [G 79682048 64,P 260046847 8 [P 2322769951 2 [G 1123549184 64,G 2147483648 64],U 136054784 64],P 1123549183 4 [G 79682048 64]],B,P 79682047 32 [G 72586562 64],B,B,B,P 79682047 24 [P 1123549183 2 [P 2147483647 32 [P 9590792191 32 [B,P 19179242881 64 [G 138231656257 4]],P 9590792191 6 [G 2147483648 64]]],P 536866807 8 [G 79682048 64]],B,P 79682047 24 [P 297370753 8 [P 2147483647 24 [P 9590792191 3 [B,B,G 4261412864 64,P 9590792191 12 [N 153452675071 1 [G 19179242882 64,U 9590792192 64]]],P 9590792191 3 [P 153452675071 32 [B,B,B],G 2147483648 64],B,P 4261412863 16 [G 2147483648 64]]],P 1123549183 24 [P 153452675071 8 [B,G 78567769628671 2,B],B],P 158119063 24 [L 297370753 4757932048 36 [0,0,405,94,0,228]]],B,P 72586561 32 [P 136054783 24 [G 72586562 64]],M 320605657 3847267884 42 [0,0,9224,7385,0,18290,0,0] [P 557385727 16 [P 2147483647 8 [P 2147483647 16 [P 9590792191 6 [G 2147483648 64]],G 1123549184 64],P 1123549183 16 [P 38063456383 8 [B,G 2147483648 64]]],P 1123549183 8 [P 2147483647 6 [G 1123549184 64]],P 4160741383 24 [B,P 9590792191 64 [B,B],B,B,N 68718952447 1 [P 68718952447 3 [G 9590792192 64,P 143814295423 3 [B],B],G 9218493374 64,G 8522760704 64,P 68718952447 3 [G 9590792192 64],G 9590792192 64,B],B,P 4261412863 32 [P 8522760703 24 [G 4261412864 64]]],G 153196544 64,B,B,P 2147205121 4 [P 2147205121 8 [N 38063456383 1 [P 38063456383 3 [G 2147483648 64],G 2147483648 64]],P 68718952447 12 [G 9590792192 64,B],G 637532954 64],P 68718952447 24 [B,P 38056262893567 8 [B,B,U 4719868542464 64,B],B,B,B,G 35672686592 64,B,P 10843172931847 32 [B,U 4719868542464 64,B,B,B],B,B,B,B,B,B,B],P 557385727 24 [P 1123549183 16 [G 637532954 64]],B,L 297370754 19031728256 36 [0,0,115,0,201,201,18],B]],G 6758432 64,C 0,C 1,P 6582661 32 [P 16777183 12 [P 33554167 12 [G 16777184 64]],P 16777183 12 [P 33554167 64 [B,P 1123549183 12 [P 2147483647 32 [P 26962583551 2 [P 26962583551 2 [P 143814295423 16 [G 26962583552 64]],G 2147483648 64],P 26962583551 2 [G 2147483648 64]]]],P 67108351 6 [G 16777184 64]]],C 2,C 3,C 4,G 5586944 64,G 5722112 64,C 5,C 6,C 7,C 8]
private def cuts97 : List State := [(38,1689607,79228162514264337593543950336,[1689607,131071,2143,31,19,11,8191,524287]),(38,3405823,20282409603651670423947251286016,[3405823,131071,2143,127,31,19,11,8191,524287]),(38,1658623,2535301200456458802993406410752,[1658623,131071,2143,127,1663,8191,524287]),(38,1698751,633825300114114700748351602688,[1698751,131071,2143,31,1663,8191,524287]),(38,2923051,39614081257132168796771975168,[2923051,131071,127,19,1663,8191,524287]),(38,6034687,2535301200456458802993406410752,[6034687,131071,127,31,19,1663,8191,524287]),(38,1508671,633825300114114700748351602688,[1508671,131071,127,31,19,1663,8191,524287]),(38,2524453,19807040628566084398385987584,[2524453,131071,127,11,1663,8191,524287]),(38,4194271,316912650057057350374175801344,[4194271,2143,127,31,19,11,1663,8191,524287])]
private theorem valid97 : Valid 39 524287 9903520314283042199192993792 [524287,8191,1663,11,19,31,127,2143,131071] := by
  refine checkTree_sound (cuts := cuts97) ?_ cert97 39 524287 9903520314283042199192993792 [524287,8191,1663,11,19,31,127,2143,131071] (by decide +kernel)
  intro s hs
  simp only [cuts97, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid85
  · exact valid86
  · exact valid87
  · exact valid88
  · exact valid89
  · exact valid90
  · exact valid94
  · exact valid95
  · exact valid96

private def cert98 : Cert := P 34303 6 [P 34303 12 [P 131071 4 [B,P 274423 8 [P 1048447 3 [P 3405823 4 [P 54493183 16 [B,B],B,P 54493183 16 [G 16777184 64,B,B]],P 2195383 8 [P 3405823 16 [P 3405823 32 [P 54493183 2 [U 2147483647 1]],G 2195384 64],P 16777183 32 [B,B,N 2147483647 3 [B],B]],P 1048573 32 [P 2096893 32 [G 1048574 64]],B],G 262112 64,P 524287 16 [P 524287 24 [G 524222 64,P 2195383 8 [P 2195383 12 [P 2195383 12 [P 3405823 16 [G 2195384 64]]],G 524288 64]],G 274424 64]],P 222841 16 [G 131072 64]]],N 131071 2 [U 33224 64,B],M 126943 4062176 24 [256,1,134,3,0] [B,P 131071 32 [G 126944 64],P 274423 8 [P 524287 12 [P 1689607 8 [G 524288 64],P 1689607 4 [B,P 4194271 8 [P 16248703 4 [P 34851847 6 [G 33554168 64,P 34851847 24 [P 54493183 32 [P 69703693 32 [P 1073733343 3 [G 69703694 64]]]],P 259979263 24 [B,B]],P 67108351 3 [P 67108351 12 [G 54493184 64],G 54493184 64,B,B],G 6758432 64,B,P 67108351 3 [P 67108351 12 [G 33292034 64,N 2079833983 1 [G 69703694 64,P 536866807 8 [P 8922072703 32 [P 466038891397 4 [P 2199006445567 4 [G 2199006445567 32],B],P 28043036311 64 [B,P 8796067856383 24 [B,B,P 28570114064383 4 [P 28570114064383 64 [B],G 8796067856384 64],G 4259499997184 64],B],B,P 28043036311 64 [P 2199006445567 4 [G 2199006445567 32,B]]]]]],G 34851848 64,G 33292034 64,B]],P 16248703 6 [G 4194272 64],G 3405824 64,P 4194271 32 [P 16248703 12 [G 4194272 64]]]]],P 524287 16 [P 1689607 8 [P 1689607 16 [G 1048574 64]]]],B],P 34303 12 [P 63487 16 [G 34304 64]]]
private theorem valid98 : Valid 42 3343 8796093022208 [3343,127,31,67,1663] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert98 42 3343 8796093022208 [3343,127,31,67,1663] (by decide +kernel)

private def cert99 : Cert := P 3405823 12 [G 2195384 64,P 8123383 8 [B,G 6758432 64,P 27388993 32 [B,G 16777184 64,P 166849183 3 [P 2669586943 32 [B,B,B,B,B,P 7011582463 16 [U 2669586944 64]],G 27388994 64,U 39845888 64]],P 16777183 12 [G 8123384 64],P 16777183 8 [P 27388993 12 [N 308688553 1 [G 219111943 64,U 39845888 64,B],G 16777184 64],P 257917441 24 [B,B,B,P 2929180831 32 [B,B,G 2147483648 64]],P 27388993 16 [G 16777184 64]]],P 16777183 6 [G 2195384 64],P 6758431 8 [P 27388993 3 [B],G 3405824 64,P 27388993 4 [G 6758432 64,P 128958847 24 [N 2147477503 1 [G 76569314 64],P 219111943 8 [G 128958848 64],G 39845888 64]]]]
private theorem valid99 : Valid 35 720763 19807040628566084398385987584 [720763,274423,7933,1663,19,127,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert99 35 720763 19807040628566084398385987584 [720763,274423,7933,1663,19,127,524287] (by decide +kernel)

private def cert100 : Cert := P 3405823 16 [G 2195384 64,P 8123383 8 [G 2195384 64],P 8123383 12 [G 2195384 64],P 3405823 24 [G 2195384 64],P 5722111 8 [P 8123383 12 [P 33548287 4 [B,P 2147477503 3 [P 2147477503 12 [B],G 54493184 64]],P 33548287 6 [G 8123384 64]],M 8123383 97480596 30 [0,242,0,42,133,31,0] [P 44678611 3 [P 109576183 8 [G 33548288 64],G 39845888 64,L 33548288 2147090432 30 [0,0,0,46,52,0,0],P 159354367 3 [P 159354367 24 [G 148685414 64],P 738197503 32 [B,G 308688554 64,B,B],B,P 308688553 8 [N 2147483647 2 [U 308688554 64,P 1151012962303 6 [U 5099339744 64,B]],G 159354368 64],P 738197503 3 [B,P 609015455743 6 [B,P 609015455743 3 [B],G 609015455743 3]]]]],P 33548287 2 [G 8123384 64,B],L 3405824 217972736 30 [0,255,11,55,356,44,0,0],M 6795007 108720112 30 [0,245,45,20,257,34,0,0] [G 6758432 64,P 13697023 12 [P 33548287 12 [G 8123384 64],P 33548287 8 [G 8123384 64],G 8123384 64],G 5722112 64]]]
private theorem valid100 : Valid 35 1015423 633825300114114700748351602688 [1015423,274423,16381,1663,11,19,127,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert100 35 1015423 633825300114114700748351602688 [1015423,274423,16381,1663,11,19,127,524287] (by decide +kernel)

private def cert101 : Cert := M 1689607 27033712 30 [49,1112,0,0,551,0,0,899] [P 2195383 24 [P 3405823 24 [P 33548287 3 [G 2195384 64],G 2195384 64],G 1170752 64,G 1689608 64,P 3405823 24 [G 2195384 64]],P 3405823 8 [M 5722111 68665332 30 [0,97,313,115,8,0,0] [P 22339327 64 [P 159353983 4 [P 159353983 8 [P 6182200447 16 [B,B,G 2147483648 64]],P 1545550207 24 [B,B]],B,P 74342707 12 [P 159353983 8 [G 159353983 16]]],P 278813767 24 [P 557627527 8 [P 6975114247 32 [L 4461020192 285505292288 36 [0,0,0,19,0],B,P 18575137927 64 [G 1142021169151 16,B]],P 6975114247 16 [B,G 2147483648 64]],B,B,B,P 1264872247 32 [B,P 13905696746167 12 [B],B],B,B,G 159353984 64],P 12074611 16 [G 5722112 64],P 18732031 6 [P 22339327 16 [P 159353983 6 [P 159353983 8 [N 2147483647 1 [U 2147483647 64]]]],B,P 54493183 6 [P 159353983 6 [G 54493184 64]],L 16777184 1073739776 30 [0,11,12,110,37,0,0]]],P 5722111 24 [G 3405824 64],P 6758431 12 [P 16777183 6 [B],G 3405824 64,P 16777183 8 [G 6758432 64,P 557627281 6 [G 557627281 24]]],P 12074611 4 [G 8123384 64,B,P 16777183 16 [G 8123384 64],P 12074611 32 [P 16777183 24 [P 24149221 32 [G 16777184 64]]],B,B,P 16777183 12 [P 24149221 32 [G 16777184 64],P 2147483647 2 [B,U 16777184 64],P 69703441 6 [G 16777184 64,N 632436631 1 [P 632436631 2 [B],B]]],M 44678611 1429715552 30 [0,0,38,45,5,0,0] [P 257917441 4 [G 37464062 64],B,B,B,M 109555951 876447608 30 [0,3,0,15,0,0,0] [P 557627281 4 [P 4261412863 32 [B,B,P 11348367193 12 [G 4261412864 64]]],B,P 178714447 16 [L 109555952 7011580928 36 [0,0,0,494,0,0]]],B],B],P 16777183 4 [G 16777183 8,B],P 12074611 8 [G 2195384 64],P 12074611 4 [G 5722112 64,G 6758432 64,B,B,B,P 12074611 16 [U 5722112 64],N 128958847 1 [G 109555952 64,P 54493183 24 [G 44678654 64],P 128958847 8 [G 37464062 64],B,G 54493184 64,B,B,G 46137212 64],B]],G 1170752 64,P 2195383 32 [G 1689608 64],C 0,C 1]
private def cuts101 : List State := [(35,720763,19807040628566084398385987584,[720763,274423,7933,1663,19,127,524287]),(35,1015423,633825300114114700748351602688,[1015423,274423,16381,1663,11,19,127,524287])]
private theorem valid101 : Valid 36 524287 4951760157141521099596496896 [524287,127,19,11,1663,7933,16381,274423] := by
  refine checkTree_sound (cuts := cuts101) ?_ cert101 36 524287 4951760157141521099596496896 [524287,127,19,11,1663,7933,16381,274423] (by decide +kernel)
  intro s hs
  simp only [cuts101, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid99
  · exact valid100

private def cert102 : Cert := P 178714447 6 [P 714857791 32 [G 2147483647 64,B,B,B],P 257917441 16 [G 178714448 64],P 178714447 16 [P 714857791 6 [G 536866808 64,P 2147483647 64 [B]]],P 714857791 32 [P 1743768583 8 [N 2147483647 16 [G 1743768584 64]],P 4261412863 2 [P 4261412863 24 [G 2147483648 64],G 2147483648 64],B,G 366215168 64,B,B],P 257917441 12 [G 178714448 64,P 2147483647 24 [B,G 714857792 64,B,G 738197504 64],N 4126679071 1 [P 2952249343 8 [P 17042530303 2 [G 4261412864 64,P 17042530303 8 [P 70368206127103 12 [G 42713544704 64]]],P 17042530303 2 [G 4126679072 64,G 4261412864 64,P 17042530303 8 [P 132053730271 2 [P 70368206127103 6 [G 42713544704 64],G 42713544704 64],G 42713544703 64]],G 2147483648 64],G 2952249344 64,P 42713544703 8 [B,G 2147483648 64],G 714857792 64,B,G 738197504 64,P 42713544703 24 [P 132053729791 64 [P 2199006445567 32 [B,B]],B,G 14682780992 64,B,B,B],G 2147483648 64]],N 1743768583 1 [B,B,B]]
private theorem valid102 : Valid 35 20856223 633825300114114700748351602688 [20856223,131071,16381,1663,11,127,1015423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert102 35 20856223 633825300114114700748351602688 [20856223,131071,16381,1663,11,127,1015423] (by decide +kernel)

private def cert103 : Cert := P 257917441 32 [P 2230518271 3 [P 4126679071 12 [P 2230518271 32 [P 4126679071 32 [G 2230518272 64]],G 2230518272 64,P 4294148101 32 [G 4126679072 64,G 2230518272 64,G 4261412864 64]],B,B,G 1743768584 64,G 2147483648 64],B,B,B,B,B,G 139407392 64,B]
private theorem valid103 : Valid 35 13697023 1298074214633706907132624082305024 [13697023,131071,16381,1663,127,34303,1015423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert103 35 13697023 1298074214633706907132624082305024 [13697023,131071,16381,1663,127,34303,1015423] (by decide +kernel)

private def cert104 : Cert := P 139407391 16 [G 67108352 64,P 178714447 16 [G 67108352 64],P 139407391 24 [P 178714447 16 [P 536866807 8 [N 2147483647 4 [U 536866808 64]]],P 178714447 24 [G 139407392 64]],P 139407391 16 [P 1743768583 2 [G 536866807 8],N 2147483647 1 [N 4261412863 1 [P 2230518271 12 [G 2147483648 64],G 2230518272 64,B,G 2147483648 64],P 2147483647 24 [B],G 139407392 64],P 536866807 8 [G 139407392 64]]]
private theorem valid104 : Valid 35 39845887 41538374868278621028243970633760768 [39845887,131071,16381,1663,11,127,34303,1015423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert104 35 39845887 41538374868278621028243970633760768 [39845887,131071,16381,1663,11,127,34303,1015423] (by decide +kernel)

private def cert105 : Cert := P 159354367 6 [P 2147483647 16 [P 4294148101 3 [L 2147483648 137438953472 36 [0,0,0,0,30,1,0]],B,B,B,B,B],P 2147483647 32 [B,B,B,B],P 257917441 16 [P 536866807 16 [P 2147483647 4 [P 5099339743 6 [G 2147483648 64]]],P 536866807 16 [G 257917442 64]],N 2147483647 1 [P 2550117337 32 [P 153452797951 24 [G 85427093504 64,P 17834012246527 2 [B],B],G 2147483648 64]],P 2230518271 32 [B,B,B,B,B,B,G 2147483648 64],B,N 2230518271 1 [G 257917442 64,B,B,B,G 2147483648 64],G 139407392 64,P 2147483647 24 [B,B,B,B,B]]
private theorem valid105 : Valid 35 18732031 20282409603651670423947251286016 [18732031,131071,16381,19,127,34303,1015423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert105 35 18732031 20282409603651670423947251286016 [18732031,131071,16381,19,127,34303,1015423] (by decide +kernel)

private def cert106 : Cert := M 88977151 2135451624 30 [0,0,0,21,0,13,0,0] [M 128410207 4109126624 36 [223,702,0,970,286,153,0,0] [G 108720128 64,G 88977152 64],M 108720127 3479044064 36 [0,690,0,1146,0,147,0,0] [P 257917441 16 [P 536866807 12 [G 217440254 64],G 178714448 64,P 536866807 16 [G 178714448 64]]],M 128410207 2054563312 30 [0,0,13,0,0,0,0] [N 2147483647 1 [B,U 139407392 64],P 536866807 8 [P 536866807 12 [G 256820414 64],G 139407392 64]],P 178714447 12 [N 2230518271 1 [G 1743768584 64,B,B,P 22875448831 8 [P 22875448831 64 [B],G 2147483648 64],G 2147483648 64],G 139407392 64,P 366215167 8 [B,G 178714448 64,N 2147483647 4 [U 714857792 64,B,U 738197504 64],G 257917442 64],P 366215167 8 [G 178714448 64,P 714857791 12 [N 2147483647 64 [N 285506336767 1 [U 2147483648 64]],G 536866808 64],G 257917442 64]],P 178714447 12 [P 355908607 12 [P 8922072703 16 [G 2147483648 64],G 178714448 64],P 1743768583 24 [B,B,B],U 88977152 64,P 5904498511 16 [P 5904498511 16 [G 5904498511 16],B,B,P 17844145663 32 [B,B],B,B,P 17844145663 32 [B,B],B,G 2147483648 64],P 738197503 4 [B,G 714857792 64,U 2147483647 4,B],P 536866807 8 [G 355908608 64,P 17844145663 16 [B,N 2199006445567 1 [U 17844145664 64]],P 2147483647 4 [G 536866808 64],B]]]
private theorem valid106 : Valid 35 33548287 40564819207303340847894502572032 [33548287,131071,1663,11,19,127,34303,1015423] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert106 35 33548287 40564819207303340847894502572032 [33548287,131071,1663,11,19,127,34303,1015423] (by decide +kernel)

private def cert107 : Cert := M 67108351 1610600424 30 [5,13,0,13,9,0,0,31] [M 67108351 2147467232 36 [0,1984,0,0,734,878,0] [G 66572384 64,P 139407391 24 [N 2147483647 1 [G 67108352 64],P 159354367 24 [G 139407392 64]]],B,P 88977151 24 [L 69703694 4461036416 36 [0,708,1453,156,18,0,0],M 88977151 2847268832 30 [4,0,12,11,0,0,0] [P 178714447 24 [G 159354368 64,G 88977152 64]],P 159354367 16 [P 178714447 24 [P 714857791 6 [P 2147483647 4 [P 8922072703 3 [G 2147483648 64]],P 3066962491 3 [P 8922072703 3 [G 5099339743 64,B,B,G 5099339744 64,P 12267849967 8 [N 224370948691 1 [N 652715487103 1 [B],P 9820979412991 4 [B,B,B,G 652715487104 64],G 652715487103 16],U 9590800208 64,B,P 28046368591 16 [G 9590800208 64]]],P 5099339743 8 [G 2147483648 64],B,P 5099339743 8 [G 2147483648 64],G 2147483648 64],G 536866808 64],P 536866807 16 [G 178714448 64]],P 178714447 24 [G 159354368 64]],P 159354367 16 [N 2147483647 1 [P 4294148101 24 [B,L 2147483648 137438953472 42 [0,0,64,1920,0,320,921]],P 5297480743 32 [G 2550117338 64,B,B,B,P 17844145663 6 [G 5297480744 64,G 10198679552 64,P 366007181311 16 [B,B]]],G 159354368 64],P 536866807 8 [N 2147483647 2 [B,G 536866808 64],G 159354368 64],G 69703694 64],P 178714447 12 [N 1743768583 1 [B,B,B],P 714857791 4 [B,B,G 178714448 64],P 536866807 8 [P 2952249343 24 [P 8922072703 4 [G 8922072703 64],B,P 8922072703 4 [G 8922072703 64],P 8922072703 32 [B,B,B,B,B],G 2147483648 64],G 178714448 64],G 178714447 24]],P 67108351 24 [N 2147483647 12 [U 2147483647 32,B],P 1743768583 2 [G 67108352 64],P 257917441 8 [P 2147483647 32 [B,B],N 4126679071 1 [G 536866808 64,P 2147483647 64 [B],G 2147483648 64]],P 257917441 12 [N 2147483647 1 [N 2147483647 32 [P 70368206127103 3 [B]]],G 67108352 64]],C 0,B,B,B,B,B,B,G 66572384 64,P 88977151 16 [P 178714447 12 [P 2147483647 24 [B],U 88977152 64,P 76726403071 8 [U 7301873792 64,B,B,B,B,P 47235988087 8 [B],B,B],P 714857791 64 [P 27164595943 6 [G 2147483648 64]]],G 54493184 64,P 159354367 16 [N 2147483647 1 [G 159354368 64]],P 178714447 12 [N 2147483647 1 [B],P 714857791 4 [U 178714448 64]]],C 1,C 2,C 3,B,P 108720127 32 [L 67108352 4294934528 36 [224,705,0,1168,798,154,0,0],G 66572384 64],B,C 4,B]
private def cuts107 : List State := [(35,20856223,633825300114114700748351602688,[20856223,131071,16381,1663,11,127,1015423]),(35,13697023,1298074214633706907132624082305024,[13697023,131071,16381,1663,127,34303,1015423]),(35,39845887,41538374868278621028243970633760768,[39845887,131071,16381,1663,11,127,34303,1015423]),(35,18732031,20282409603651670423947251286016,[18732031,131071,16381,19,127,34303,1015423]),(35,33548287,40564819207303340847894502572032,[33548287,131071,1663,11,19,127,34303,1015423])]
private theorem valid107 : Valid 36 1015423 19807040628566084398385987584 [1015423,34303,127,19,11,1663,16381,131071] := by
  refine checkTree_sound (cuts := cuts107) ?_ cert107 36 1015423 19807040628566084398385987584 [1015423,34303,127,19,11,1663,16381,131071] (by decide +kernel)
  intro s hs
  simp only [cuts107, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact valid102
  · exact valid103
  · exact valid104
  · exact valid105
  · exact valid106

private def cert108 : Cert := P 33292033 2 [P 67108351 32 [P 114709117 16 [P 1039603783 2 [N 2147483647 24 [U 1039603784 64]],G 54493184 64,P 458836471 4 [G 114709118 64,B,B]],B,G 66572384 64,M 114709117 1835345872 30 [0,14,16,0,0,0,0] [N 1743768583 1 [G 76569314 64,N 2147483647 24 [U 536866808 64,B],P 2147483647 32 [B,B]],N 1743768583 1 [N 4261412863 1 [G 536866808 64,B,G 2147483648 64],G 128958848 64,P 2147483647 24 [B,B]],P 128958847 24 [P 2147483647 3 [G 128958848 64],P 458836471 8 [G 536866807 16,P 2147483647 3 [P 2147483647 12 [P 4126683103 8 [G 2147483648 64]],G 536866808 64],P 2147483647 3 [B,P 3670691743 8 [G 2147483648 64]]]],P 128410207 32 [P 536866807 12 [G 128958848 64]]],P 76569313 32 [N 2147483647 1 [P 536866807 8 [P 2147483647 32 [G 2147483647 12]],U 76569314 64],G 67108352 64],B,P 114709117 24 [P 114709117 32 [G 67108352 64],G 67108352 64],B,P 128958847 16 [G 66572384 64,P 128958847 24 [P 536866807 8 [G 128958848 64],N 2147483647 1 [N 2147483647 24 [P 1056237428677 8 [U 2147483648 64]]]],G 67108352 64]],G 6758432 64,B,P 66572383 3 [P 39845887 32 [P 229418311 8 [U 39845888 64]],B,P 67108351 24 [P 76569313 32 [G 67108352 64],G 39845888 64],G 38284658 64,G 39845888 64],P 38284657 6 [L 33554168 2147466752 30 [1,0,30,52,38,0,0],P 38284657 32 [P 54493183 32 [G 38284658 64,G 39845888 64]],M 159354367 5099339744 30 [0,0,13,1,0,0] [B,B,B]]]
private theorem valid108 : Valid 36 1509331 618970019642690137449562112 [1509331,127,19,1663,7933,16381,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert108 36 1509331 618970019642690137449562112 [1509331,127,19,1663,7933,16381,131071] (by decide +kernel)

private def cert109 : Cert := P 5722111 24 [L 4194272 268433408 30 [56,0,359,140,98,31,0,56],B,B,P 20856223 4 [P 33548287 12 [G 20856224 64],B,P 139407391 24 [P 159354367 12 [U 2147483647 16,P 54329206783 8 [B,B]],G 67108352 64,B,G 66572384 64,P 139407391 12 [P 5297480743 16 [B,B,B,G 2147483648 64],P 2147483647 16 [B,B],P 536866807 8 [G 139407392 64]],P 2147483647 8 [B,B,B,B],P 139407391 16 [N 2147483647 1 [N 2147483647 24 [U 536866808 64]],P 536866807 8 [G 139407392 64]],P 159354367 12 [G 159354367 24,P 2147483647 16 [B,B],P 536866807 8 [G 159354368 64,P 2550117337 24 [B,P 10198679551 32 [L 8922072704 571012653056 42 [108,0,832,0,0,0],B],G 2147483648 64]]]],P 54493183 4 [P 66572383 32 [P 69703693 32 [P 159354367 16 [G 69703694 64],P 1073733343 2 [P 1073733343 3 [B],G 69703694 64]],P 66572383 32 [L 54493184 3487563776 30 [0,2,0,0,31,0,0]],G 54493184 64],P 54493183 32 [P 69703693 32 [G 54493184 64,N 2147483647 1 [N 2147483647 1 [B],U 69703694 64]],G 39845888 64,P 128410207 16 [G 54493184 64,P 139407391 16 [P 1073733343 3 [G 1073733343 8]],P 1073733343 2 [G 69703694 64,P 2147483647 32 [P 17844145663 3 [G 2147483648 64],B,B],P 1073733343 3 [B]]]],B,P 66572383 16 [G 54493184 64,P 2147483647 12 [P 1073733343 32 [B],U 54493184 64],P 1073733343 2 [G 66572384 64,P 1073733343 3 [G 1073733343 32]]],G 39845888 64,P 54493183 32 [P 69703693 32 [G 54493184 64]]]],B,C 0,M 33292033 1065345056 30 [0,0,60,51,0,62,30] [G 20856224 64,B],P 13697023 6 [P 26527951 8 [P 33554167 32 [G 33548288 64],G 13697024 64,P 33548287 32 [P 33554167 32 [G 33548288 64]]]],P 5722111 32 [P 13697023 16 [G 6795008 64,G 5722112 64]],P 33548287 3 [P 33548287 6 [B],G 4194272 64],B,C 1,B,B]
private def cuts109 : List State := [(36,1015423,19807040628566084398385987584,[1015423,34303,127,19,11,1663,16381,131071]),(36,1509331,618970019642690137449562112,[1509331,127,19,1663,7933,16381,131071])]
private theorem valid109 : Valid 37 131071 154742504910672534362390528 [131071,16381,7933,1663,11,19,127,34303] := by
  refine checkTree_sound (cuts := cuts109) ?_ cert109 37 131071 154742504910672534362390528 [131071,16381,7933,1663,11,19,127,34303] (by decide +kernel)
  intro s hs
  simp only [cuts109, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid107
  · exact valid108

private def cert110 : Cert := P 428023 8 [G 272288 64,P 2178271 2 [G 1015424 64,P 2178271 12 [P 8123383 8 [P 8123383 16 [G 3405824 64],G 3405824 64],P 33548287 16 [G 16777184 64,B,P 54493183 8 [G 33548288 64,N 1039603783 1 [P 2147483647 12 [U 2147483647 24],G 54493184 64]],B,B,B]],P 2178271 12 [P 3405823 16 [G 2178272 64],P 6848383 8 [P 6848383 16 [G 3405824 64],G 3405824 64,P 8713087 6 [P 8713087 32 [P 33548287 12 [G 8713088 64]],P 33548287 6 [P 33548287 12 [G 33548287 16],G 8713088 64,P 33548287 12 [P 2147477503 4 [U 33548288 64],P 139409407 3 [B,G 33548288 64]]],P 33548287 4 [P 2147477503 3 [G 54493184 64,P 2147477503 12 [B]],B,P 2147477503 4 [P 4461099007 32 [P 224407814143 8 [N 224407814143 1 [G 8922198014 64],B],P 224407814143 8 [N 224407814143 1 [G 8922198014 64]]],B,B]],G 8123384 64]]],B],G 222842 64,P 1689607 32 [B,B,B,P 3405823 8 [G 1689608 64,B],P 3405823 8 [P 13589761 4 [P 33548287 12 [G 6848384 64],B,P 33548287 6 [G 13589762 64,M 35120863 421450356 30 [0,0,0,51,10,0,0] [G 33548288 64]],G 6848384 64],G 1689608 64],B],P 524287 16 [P 1015423 12 [P 1015423 24 [P 4194271 8 [G 1048574 64,P 4194271 12 [P 7130911 8 [P 8123383 32 [G 7130912 64]]]]],P 1048573 32 [G 1015424 64]],P 1015423 16 [P 1015423 24 [P 1048573 32 [P 3405823 16 [G 1048574 64]]],G 524288 64],P 1015423 24 [G 524288 64]]]
private theorem valid110 : Valid 38 53503 590295810358705651712 [53503,127,67,1663,7933,16381] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert110 38 53503 590295810358705651712 [53503,127,67,1663,7933,16381] (by decide +kernel)

private def cert111 : Cert := P 34303 6 [P 34303 12 [P 68071 6 [P 222841 4 [M 222841 2674092 24 [0,0,29,22,126,0,0] [M 622477 3734862 24 [7,36,11,0,0,0] [P 1170751 24 [G 1048574 64,P 1244953 32 [G 1170752 64,P 2178271 24 [P 2178271 32 [G 1244954 64],G 1244954 64]],P 2178271 16 [G 1048574 64]],B],P 524287 16 [P 622477 16 [G 424688 64,L 524288 33554432 24 [31,7,51,3,12,0,0,3]],P 524287 24 [P 1689607 16 [G 524288 64]],G 323342 64,P 622477 24 [L 524288 33554432 24 [31,7,51,26,0,11,0,0]],G 424688 64]],P 349051 12 [P 524287 16 [G 349052 64]],P 1015423 2 [P 1170751 12 [P 1689607 24 [G 1015424 64],P 1689607 16 [P 1689607 32 [P 2195383 32 [G 1689608 64]],P 2195383 32 [G 1244954 64],G 1396208 64,P 2195383 24 [P 2195383 32 [P 8123383 8 [G 8123383 16]],G 1689608 64,P 3405823 16 [P 8123383 12 [G 2195384 64],P 5722111 24 [G 3405824 64]]]],P 2195383 8 [G 1689608 64,P 6758431 4 [B,P 54493183 2 [G 44678528 64,B,B],B,G 3405824 64],P 33548287 16 [P 39845887 24 [G 33548288 64],B,B,B,P 39845887 8 [G 33548288 64,P 44678527 24 [P 166849183 12 [G 44678528 64,P 714856447 3 [B]],P 714856447 3 [U 44678528 64]]],B,B]],P 1689607 32 [G 1170752 64],P 2195383 12 [P 3405823 16 [G 2195384 64],P 16777183 2 [B,P 16777183 8 [P 1039603783 3 [B,U 33548288 64]],B,G 3405824 64]],C 0],P 1015423 24 [P 1048573 32 [G 1015424 64]],B,L 622478 39838592 24 [26,33,27,21,0,0],P 622477 32 [P 1048573 32 [P 1689607 16 [P 3405823 16 [G 1689608 64],P 3405823 16 [G 1689608 64,P 6758431 8 [B,G 3405824 64]]]]],G 720764 64,B,P 1048573 32 [P 1048573 32 [G 1015424 64],M 1170751 37464032 30 [1667,0,0,1423,1719,0,71] [P 1509331 32 [P 1509331 32 [P 1689607 32 [P 3018661 32 [G 1689608 64]],G 1170752 64],G 1170752 64,G 1244954 64],P 1396207 32 [G 1170752 64,L 1244954 79677056 30 [0,0,1218,1485,604,0,0]]],G 1015424 64],C 1],C 2,L 131072 8388608 24 [4,11,45,88,142,5,29,0]],P 68071 32 [L 63464 4061696 24 [0,120,0,476,3,70]],P 131071 16 [G 63464 64,P 131071 24 [P 262111 12 [G 131072 64]]],G 63464 64]],P 34303 12 [G 16382 64]]
private def cuts111 : List State := [(36,524287,4951760157141521099596496896,[524287,127,19,11,1663,7933,16381,274423]),(37,131071,154742504910672534362390528,[131071,16381,7933,1663,11,19,127,34303]),(38,53503,590295810358705651712,[53503,127,67,1663,7933,16381])]
private theorem valid111 : Valid 42 3967 70368744177664 [3967,127,19,11,67,1663] := by
  refine checkTree_sound (cuts := cuts111) ?_ cert111 42 3967 70368744177664 [3967,127,19,11,67,1663] (by decide +kernel)
  intro s hs
  simp only [cuts111, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid101
  · exact valid109
  · exact valid110

private def cert112 : Cert := P 8191 12 [P 33223 8 [P 33223 12 [G 16382 64]],P 63487 2 [P 1170751 24 [B,B,B,M 1170751 28098024 24 [1,0,0,26,8,1] [L 1048574 67108736 30 [0,101,598,1770,21,0]],B,B],B,G 53504 64,B,P 1048447 12 [P 1170751 12 [M 1170751 28098024 24 [0,26,20,9,1,0,0] [P 1698751 16 [M 2524453 60586872 30 [0,0,595,313,18,726,0,0] [G 2524453 24,L 1689608 108134912 30 [0,316,358,117,54,0,0],P 3405823 24 [U 1689608 64],G 1698752 64,P 3405823 24 [G 3017342 64,P 12069367 8 [G 3017342 64]]],P 3017341 32 [G 1689608 64],G 1689608 64,G 1658624 64,G 1170752 64]],P 3405823 6 [P 3405823 8 [P 16777183 2 [B,P 26330593 8 [N 2147483647 4 [U 2147483647 8],G 16777184 64],G 8503424 64]],P 3405823 8 [G 1048574 64]],P 1689607 12 [P 1689607 16 [B],P 1689607 16 [P 6758431 8 [G 9960217 8,G 3405824 64]]],M 1170751 28098024 24 [1,26,20,9,1,0,0,0] [P 1508671 32 [G 1170752 64]]],B,P 1048447 24 [G 524288 64],B,P 1048447 16 [G 524288 64],B,B,C 0,B,G 524288 64,P 2524453 3 [P 3405823 24 [G 3017342 64,P 4194271 24 [G 3017342 64]],G 1698752 64,M 8126401 260044832 30 [0,0,31,248,0,24] [B,P 26330593 8 [P 1123549183 6 [N 2147483647 32 [P 143814295423 8 [U 2147483648 64]]],B,G 8503424 64],P 26330593 8 [G 33554167 16],B],L 1689608 108134912 24 [0,0,7,9,3,0,8],G 1658624 64,B,B,G 1170752 64,M 3291331 52661296 30 [0,590,306,13,171,0,0,472] [P 5586943 24 [L 4194272 268433408 30 [56,301,368,45,236,0,0,0],P 5722111 24 [P 5722111 32 [L 4194272 268433408 36 [3584,0,22994,0,0,0]],G 4194272 64],P 5846101 32 [P 5846101 32 [G 4194272 64],G 4194272 64],P 4194271 32 [P 6582661 32 [G 4194272 64]],M 5586943 178782176 24 [0,5,0,3,0,0,0,0] [G 4194272 64]],P 4194271 16 [G 2524454 64,M 8126401 130022416 30 [0,37,231,31,0,16,0] [P 33292033 4 [B],P 32251903 8 [G 8503424 64]]],P 4194271 24 [G 2524454 64,G 4194271 32,M 5586943 134086632 30 [0,352,37,232,0,16,0] [P 39845887 4 [G 5846102 64,P 33554167 8 [P 39845887 64 [P 888607351 2 [G 1073733343 32]]]],P 67108351 2 [G 4194272 64],P 8503423 24 [G 6034688 64,G 5586944 64]]],P 3405823 24 [P 4194271 24 [N 67108351 1 [B]],P 6758431 16 [P 33292033 6 [G 4194272 64],G 4194272 64]],P 4194271 24 [G 3405824 64,P 8126401 16 [P 8126401 24 [P 33554167 8 [G 8503424 64]],G 4194272 64]],G 2923052 64,C 1,P 4194271 32 [G 3405824 64]],B,C 2]]],C 3,G 7874 64,C 4]
private def cuts112 : List State := [(40,253951,1180591620717411303424,[253951,2143,127,19,11,1663,8191]),(38,1508671,154742504910672534362390528,[1508671,131071,127,31,19,1663,1048447]),(39,524287,9903520314283042199192993792,[524287,8191,1663,11,19,31,127,2143,131071]),(42,3343,8796093022208,[3343,127,31,67,1663]),(42,3967,70368744177664,[3967,127,19,11,67,1663])]
private theorem valid112 : Valid 43 1663 549755813888 [1663,67,11,19,31,127] := by
  refine checkTree_sound (cuts := cuts112) ?_ cert112 43 1663 549755813888 [1663,67,11,19,31,127] (by decide +kernel)
  intro s hs
  simp only [cuts112, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact valid80
  · exact valid81
  · exact valid97
  · exact valid98
  · exact valid111

private def cert113 : Cert := P 79682047 24 [P 89367871 24 [P 108163063 24 [P 259979263 16 [G 108163064 64]]],P 92274421 32 [P 108163063 32 [G 92274422 64]]]
private theorem valid113 : Valid 32 33554167 1329227995784915872903807060280344576 [33554167,126943,8191,19,11,2143,1048573,13520383] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert113 32 33554167 1329227995784915872903807060280344576 [33554167,126943,8191,19,11,2143,1048573,13520383] (by decide +kernel)

private def cert114 : Cert := P 46137211 16 [P 108163063 16 [G 33554168 64],P 109576183 8 [P 544077697 3 [P 2147477503 3 [B,P 2147477503 16 [G 1073733344 64],P 2147483647 64 [P 33277345663 2 [B,P 33277345663 4 [B],G 2147483648 64],P 33277345663 4 [G 2147483648 64],P 33277345663 2 [P 33277345663 4 [B],G 2147483648 64]],G 1123549184 64,P 2147477503 24 [G 1123549184 64]],G 259979264 64,P 2147477503 3 [P 2147477503 24 [P 2147477503 24 [P 2147483647 32 [G 2147477504 64]],G 1123549184 64],P 2147477503 16 [G 1073733344 64,P 2147477503 24 [P 2147483647 24 [P 7012875703 16 [G 2147483648 64]]]],P 2147483647 64 [P 33277345663 2 [P 143814295423 12 [G 33277345664 64,B,B],P 33277345663 4 [P 14834780553727 4 [U 33277345664 64]],G 2147483648 64],P 33277345663 4 [G 2147483648 64],P 33277345663 2 [P 33277345663 4 [P 143814295423 12 [G 33277345664 64]],G 2147483648 64],P 7012875703 8 [B,P 33277345663 4 [G 7012875704 64,B],B,P 33277345663 4 [G 7012875704 64]]],G 1123549184 64,G 1073733344 64]],B,G 108163064 64],G 39845888 64,P 108163063 8 [P 458636287 4 [G 108163064 64,P 1123549183 32 [B,B,B,P 2079833983 32 [G 1123549184 64]],P 714942931 6 [P 2147477503 3 [P 2147477503 24 [G 2079833984 64,P 2147483647 32 [G 2147477504 64,P 2147483647 32 [G 2147477504 64]]],G 1123549184 64,P 2147477503 16 [N 2147483647 32 [G 2147477504 64],N 2147483647 24 [G 2147477504 64,P 91512695167 12 [N 91512695167 1 [G 2147483648 64],G 2147483648 64]]],P 2147477503 16 [G 2079833984 64,N 2147483647 32 [U 2147477504 64,N 2147483647 32 [P 143814295423 12 [U 2147483648 64]]],N 2147483647 24 [U 2147477504 64,P 143814295423 8 [P 143814295423 12 [P 143814295423 12 [B],U 2147483648 64],P 143814295423 12 [U 2147483648 64],U 2147483648 64],N 2147483647 32 [P 4259499997183 8 [U 2147483648 64]]]],G 2079833984 64]],P 2859771727 32 [B,P 6179520511 16 [P 23619436543 4 [U 6179520512 64,B],P 23619436543 4 [U 6179520512 64]],B,B,P 23619436543 3 [B,P 5222680100863 4 [B],B,B],P 6179520511 16 [U 2859771728 64,P 23619436543 4 [B,U 6179520512 64]],B,P 23619436543 32 [B,U 6179520512 64,B,B,B,B],P 6179520511 16 [U 2859771728 64]]],G 79682048 64,P 2079833983 12 [G 108163064 64,B],P 714942931 3 [G 108163064 64,P 1123549183 2 [B,P 71906582023 16 [B,B,B]]],P 108163063 24 [P 1123549183 4 [G 108163064 64],P 1123549183 4 [G 108163064 64,P 1123549183 4 [N 2147483647 32 [N 71906582023 1 [G 2147483648 64],P 137437872127 8 [P 137437872127 12 [P 4259499997183 16 [B,B]],G 2147483648 64]]]]]],C 0]
private def cuts114 : List State := [(32,33554167,1329227995784915872903807060280344576,[33554167,126943,8191,19,11,2143,1048573,13520383])]
private theorem valid114 : Valid 33 13520383 166153499473114484112975882535043072 [13520383,1048573,2143,11,19,8191,126943,4194271] := by
  refine checkTree_sound (cuts := cuts114) ?_ cert114 33 13520383 166153499473114484112975882535043072 [13520383,1048573,2143,11,19,8191,126943,4194271] (by decide +kernel)
  intro s hs
  simp only [cuts114, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid113

private def cert115 : Cert := P 108163063 8 [P 259979263 8 [P 458636287 12 [G 259979264 64,P 544077697 16 [G 259979264 64]],P 1073733343 32 [P 1123549183 32 [G 1073733344 64],P 1073733343 32 [N 2147483647 16 [U 1073733344 64]],P 2147483647 6 [P 5336858623 12 [P 33277345663 2 [G 2147483648 64],G 2147483648 64],G 1123549184 64,N 33277345663 1 [P 33277345663 32 [B],P 33277345663 32 [B,B],G 2147483648 64]],B],G 159363944 64,P 637532953 8 [G 178735742 64,P 714942967 12 [P 1123549183 8 [G 1073733344 64]],P 1073733343 6 [P 11439087487 12 [P 71907006337 32 [B,B,B],B,P 11439087487 6 [P 143814295423 12 [P 5222037684223 2 [G 143814295424 64]]],P 11439087487 6 [B,P 71907006337 32 [B]],G 2147483648 64],P 1073733343 32 [P 1123549183 32 [G 1073733344 64]],G 714942968 64,P 2549823103 4 [P 8588877823 4 [B,B,P 137422045183 16 [B]],P 2549823103 24 [P 8588877823 16 [G 2549823104 64]],P 5336858623 12 [G 2549823104 64,N 65763142303 1 [B,G 8588877824 64,B],P 5336858623 24 [G 2549823104 64]],G 2147483648 64]]],P 2147483647 24 [P 4159668223 8 [P 8588877823 8 [G 4159668224 64,B,P 34820972671 3 [G 8588877824 64,P 137422045183 24 [B]]],P 8588877823 8 [G 4159668224 64,P 8588877823 16 [N 143814295423 1 [G 137422045184 64,P 5222680100863 8 [B]]]],G 2147483648 64],B,P 8588877823 4 [P 8588877823 64 [B],B,B,G 2147483648 64],B,B,P 4159668223 8 [P 8588877823 8 [G 4159668224 64,B,P 34820972671 3 [G 8588877824 64,P 71907006337 32 [B]]],P 8588877823 8 [G 4159668224 64,N 137422045183 1 [G 8588877824 64,P 137422045183 24 [P 5222680100863 8 [B]]]],G 2147483648 64],P 4159668223 16 [G 2147483648 64],B,P 4159668223 16 [P 4159668223 16 [P 8588877823 16 [G 4159668224 64]],G 2147483648 64]]],P 159363943 32 [G 108163064 64],P 259979263 6 [G 108163064 64,B],P 259979263 8 [G 108163064 64,P 544077697 4 [G 259979264 64,P 4159668223 24 [P 137437872127 8 [B],P 4159668223 16 [N 137437872127 1 [G 4159668224 64]],B,G 2147483648 64]],P 178735741 32 [P 714942967 8 [G 178735742 64]]],G 108163063 24]
private theorem valid115 : Valid 32 16777183 340282366920938463463374607431768211456 [16777183,4194271,126943,19,11,2143,1048447,13520383] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert115 32 16777183 340282366920938463463374607431768211456 [16777183,4194271,126943,19,11,2143,1048447,13520383] (by decide +kernel)

private def cert116 : Cert := P 46131667 16 [P 108163063 16 [G 33554168 64],P 109576183 8 [P 544077697 3 [P 1123549183 6 [B,P 2147483647 16 [G 1073733344 64],P 8588877823 24 [P 8588877823 8 [B,P 33277345663 4 [G 8588877824 64]],P 8588877823 8 [P 33277345663 4 [G 8588877824 64]],G 2147483648 64],G 1073733344 64],G 259979264 64,P 1123549183 6 [P 1123549183 32 [P 2147483647 24 [G 1123549184 64]],P 1073733343 32 [P 2147483647 24 [P 7012875703 8 [G 2147483648 64]]],N 8588877823 1 [P 8588877823 8 [B,P 33277345663 4 [G 8588877824 64]],P 8588877823 8 [G 8588877823 16],P 8588877823 6 [G 7012875704 64,B,B,P 33277345663 4 [P 14834780553727 8 [U 33277345664 64],P 137422045183 32 [B,P 1099374264577 24 [G 1099376361463 8]]]],G 2147483648 64],G 1073733344 64]],B,B,G 108163064 64],G 39845888 64,P 108163063 8 [P 159363943 12 [P 458636287 12 [G 159363944 64],P 1275065983 32 [P 2079833983 32 [G 1275065984 64],B,P 2079833983 32 [P 2079833983 32 [N 2147483647 32 [U 2079833984 64]],G 1275065984 64]],M 2859771727 91512695264 42 [0,0,0,2883,0,928,0,0] [B,P 8588877823 12 [G 6179520512 64,N 137422045183 1 [G 49436069804 64,G 24718082048 64,P 137422045183 32 [B],G 94488534272 64,P 94488534271 4 [U 49436069804 64,P 4259499997183 4 [G 4259499997183 8]]]],P 8588877823 8 [B,B],B,B,P 45756347647 24 [G 8588877824 64,B,B,B,B],B,P 24718082047 32 [M 45756347647 549076171764 42 [0,0,0,0,160,0,0,0] [P 5222680100863 4 [U 49436164094 64]],P 137422045183 32 [B],B,B,B,B,B],P 8588877823 16 [G 6179520512 64,N 137422045183 1 [U 8588877824 64]]]],B,P 2079833983 12 [G 108163064 64,B],P 714942931 3 [G 108163064 64,P 1123549183 2 [P 5222680100863 2 [B,G 197720324762 64,B,N 5222680100863 1 [B],B,B]]],G 46131668 64],C 0,P 89367871 24 [P 89367871 24 [G 46131668 64],G 46131668 64]]
private def cuts116 : List State := [(32,16777183,340282366920938463463374607431768211456,[16777183,4194271,126943,19,11,2143,1048447,13520383])]
private theorem valid116 : Valid 33 13520383 10633823966279326983230456482242756608 [13520383,1048447,2143,11,19,126943,524287,4194271] := by
  refine checkTree_sound (cuts := cuts116) ?_ cert116 33 13520383 10633823966279326983230456482242756608 [13520383,1048447,2143,11,19,126943,524287,4194271] (by decide +kernel)
  intro s hs
  simp only [cuts116, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid115

private def cert117 : Cert := P 16248703 16 [P 16777183 16 [P 24138733 32 [P 33554167 32 [G 24138734 64],P 33554167 24 [P 33554167 32 [P 2079833983 8 [G 1073733343 32]],G 24138734 64],P 33554167 24 [P 108163063 8 [P 2079833983 8 [G 108163064 64,B],G 33554168 64,P 2079833983 16 [B,B,B]],P 108163063 8 [P 259979263 4 [G 108163064 64,B],G 108163063 16],P 108163063 12 [G 33554168 64]]],P 33554167 24 [G 16777184 64,P 33554167 24 [P 108163063 8 [G 33554168 64]]],G 16248704 64],G 13520384 64,P 16777183 32 [P 24138733 32 [G 16777184 64,P 24138733 32 [P 33554167 32 [G 24138734 64]]],G 16248704 64]]
private theorem valid117 : Valid 34 4194271 10384593717069655257060992658440192 [4194271,524287,126943,8191,19,26407,1508671] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert117 34 4194271 10384593717069655257060992658440192 [4194271,524287,126943,8191,19,26407,1508671] (by decide +kernel)

private def cert118 : Cert := P 12069367 8 [P 16777183 8 [G 16248704 64,P 24138727 12 [P 67108351 12 [G 24138728 64,P 108163063 8 [P 108163063 32 [P 259979263 16 [G 108163064 64]],G 96554912 64,P 259979263 64 [P 2147483647 3 [P 33277345663 8 [P 68718952447 2 [G 33277345664 64]]],B]],P 96554911 8 [P 108163063 32 [G 96554912 64],B,P 2079833983 8 [G 2079833983 32,B]]],P 67108351 12 [G 24138728 64,P 67108351 16 [P 2079833983 8 [G 67108352 64]]],P 67108351 16 [G 24138728 64]],P 24138727 32 [P 24138727 32 [P 39845887 24 [G 24138728 64]],G 16777184 64],P 39845887 6 [G 33554168 64,P 96554911 8 [P 259979263 4 [M 1073733343 34359466976 36 [124,0,0,29,0,99,0] [B,P 3669086503 4 [P 33277345663 2 [G 2147483648 64],P 3669086503 16 [P 33277345663 2 [B],P 20401055743 6 [G 3669086504 64]],G 2147483648 64],B,B],P 259979263 16 [G 108163064 64],N 2147483647 1 [P 4159668223 24 [B,G 2147483648 64],U 259979264 64],G 108163064 64],P 259979263 64 [B,P 2147483647 2 [B,B,P 33277345663 8 [G 2147483648 64]],B,P 637532953 8 [B,N 2147483647 6 [G 2147483647 16]],B,P 637532953 8 [N 2147483647 6 [G 637532954 64]]],P 1275065983 12 [B,P 2079833983 32 [B,B],B,B,N 2147483647 2 [B,G 1275065984 64,G 2079833984 64],B,G 1275065983 4],G 79682048 64,P 108163063 16 [G 96554912 64],P 108163063 16 [P 108163063 32 [P 259979263 16 [G 108163064 64]],P 259979263 8 [P 1073733343 6 [G 259979264 64],P 1073733343 4 [G 259979264 64,P 2147483647 32 [B,P 4159668223 16 [G 2147483648 64]]]],G 96554912 64]],B,P 39845887 24 [P 79682047 16 [P 1073733343 2 [P 2079833983 2 [G 1073733344 64],B],G 39845888 64],N 637532953 1 [P 55379492863 24 [B,B,B,B,B,B,B],P 2079833983 2 [G 96554912 64],P 2079833983 16 [B],G 96554912 64,B],P 79682047 24 [G 39845888 64]],P 79682047 12 [P 79682047 16 [P 259979263 8 [P 1073733343 4 [N 2147483647 6 [G 1073733344 64]],B],G 39845888 64],G 39845888 64,M 79682047 1912369128 36 [57,0,1581,0,457,1352,0] [P 259979263 8 [G 96554912 64]]],P 39845887 32 [G 33554168 64]]],C 0,P 13520383 16 [P 16248703 32 [P 16777183 32 [G 16248704 64]]]]
private def cuts118 : List State := [(34,4194271,10384593717069655257060992658440192,[4194271,524287,126943,8191,19,26407,1508671])]
private theorem valid118 : Valid 35 1508671 324518553658426726783156020576256 [1508671,131071,26407,19,8191,126943,524287] := by
  refine checkTree_sound (cuts := cuts118) ?_ cert118 35 1508671 324518553658426726783156020576256 [1508671,131071,26407,19,8191,126943,524287] (by decide +kernel)
  intro s hs
  simp only [cuts118, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid117

private def cert119 : Cert := P 602983 8 [P 602983 24 [P 2031103 16 [G 602984 64,P 16777183 2 [B,G 13520384 64,B,P 39845887 32 [P 617455273 32 [B,B,B],B,B,P 637532953 24 [B,B,B]],P 16777183 12 [P 16777183 64 [P 108163063 8 [P 519962623 32 [P 56855940541 2 [B,G 2147483648 64]]]],G 13520384 64]]],P 2031103 16 [P 3583057 16 [L 2031104 129990656 30 [116,0,566,142,0,0]],P 13520383 2 [B]]],P 16248703 32 [G 13520384 64,N 259979263 1 [P 108163063 8 [B],U 16248704 64],N 259979263 1 [B,B,B],B,B,B,B],P 1048447 32 [G 602984 64],P 13520383 16 [P 13520383 16 [P 33554167 8 [P 108163063 8 [P 519962623 4 [G 108163064 64]]]],B,P 67108351 32 [P 617455273 24 [B,B,B,B],G 57328928 64,B,B,G 39845888 64,B,B],G 4980128 64,P 13520383 16 [P 67108351 6 [G 13520384 64],P 519962623 8 [G 33554168 64,B,B]],B,B,B]]
private theorem valid119 : Valid 38 94291 9223372036854775808 [94291,8191,19,3967,26407] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert119 38 94291 9223372036854775808 [94291,8191,19,3967,26407] (by decide +kernel)

private def cert120 : Cert := P 602983 12 [P 602983 24 [P 1508671 16 [G 602984 64,P 1508671 16 [P 2031103 32 [P 3017341 32 [P 4194271 24 [G 3017342 64]]],P 4194271 8 [P 4194271 16 [P 13520383 12 [G 4194272 64]],P 4647631 12 [N 67108351 1 [P 24138733 32 [P 67108351 12 [P 77181823 16 [P 108163063 32 [G 77181824 64]]]],B,P 2147477503 3 [B,B,G 77181824 64,B],G 13520384 64],M 6034687 193109984 30 [53,16,0,333,0,147,0] [G 4647632 64]]]]],M 1048573 33554336 30 [1984,448,87,1295,0,993,94,0] [P 1508671 24 [G 1048574 64]]],P 1048447 32 [G 602984 64]]
private theorem valid120 : Valid 38 131071 302231454903657293676544 [131071,8191,19,11,2143,3967,26407] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert120 38 131071 302231454903657293676544 [131071,8191,19,11,2143,3967,26407] (by decide +kernel)

private def cert121 : Cert := P 131071 24 [P 262111 24 [G 131072 64]]
private theorem valid121 : Valid 39 53503 73786976294838206464 [53503,3967,2143,3301,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert121 39 53503 73786976294838206464 [53503,3967,2143,3301,8191] (by decide +kernel)

private def cert122 : Cert := P 131071 4 [B,P 524287 3 [B,P 524287 12 [P 1508671 8 [P 1508671 16 [P 1508671 16 [G 1048574 64]],G 524288 64],P 4194271 2 [G 1508672 64,M 2096893 67100576 30 [992,100,21,398,0,126,480] [P 3017341 32 [P 4194271 24 [P 13520383 12 [G 4194272 64]]]],B,M 4647631 27885786 30 [51,55,277,0,308,0,81,0] [P 16248703 4 [M 33554167 268433336 36 [3584,16,0,2937,1954,0,0,0] [P 39845887 24 [G 28664768 64,P 46137211 32 [G 39845888 64]],B,P 259979263 32 [G 219125594 64,B,B,B,B],G 28664768 64,P 33554167 24 [P 109576183 8 [P 1073733343 2 [G 109576184 64]]],P 259979263 24 [B,G 259979263 16,P 4159668223 32 [B,P 55379492863 2 [G 4159668224 64,B],P 55379492863 2 [G 4159668224 64]],B,B],B,C 0],P 39845887 6 [G 16248704 64,P 259979263 32 [B,B]],P 16248703 32 [G 13697024 64],P 16248703 16 [P 39845887 16 [G 16248704 64]],B,G 13697024 64,P 16248703 16 [P 39845887 16 [G 16248704 64]],P 46137211 6 [G 16248704 64,N 259979263 1 [G 67108352 64,B,P 2147483647 32 [P 2147483647 32 [P 55379492863 2 [G 2147483648 64]],B,G 2147477504 64]],P 46137211 16 [P 67108351 12 [P 92274421 32 [G 67108352 64]]]]],P 16777183 3 [B,M 33554167 268433336 36 [3584,0,16,2937,1955,0,0,0] [P 39845887 24 [G 28664768 64,P 46131667 32 [G 39845888 64]],P 39845887 24 [G 28664768 64,P 46131667 16 [P 159363943 12 [G 46131668 64,P 714942931 3 [B]],P 2079833983 12 [G 1073733343 32],P 714942931 3 [G 46131668 64]],P 46131667 32 [G 39845888 64]],G 28664768 64,P 33554167 24 [P 109576183 8 [P 1073733343 2 [G 109576184 64],B],P 109576183 8 [P 259979263 8 [G 109576184 64]]],P 159363943 32 [B,P 8588877823 24 [G 4159668224 64,B,P 55379492863 2 [G 8588877824 64,P 137437872127 32 [P 1099374264577 3 [P 167125444460551 24 [B,B,B],P 167125444460551 24 [B,B]],P 1099376361463 8 [G 137437872128 64],B]]],B,B,B],B,C 1],P 39845887 6 [G 16777184 64,P 39845887 24 [P 67108351 16 [G 39845888 64]]],P 16777183 32 [G 16248704 64,P 16777183 32 [G 16248704 64]],P 16777183 16 [P 39845887 24 [G 16777184 64],P 39845887 16 [P 39845887 24 [P 108163063 8 [G 67108352 64,P 108163063 16 [G 67108352 64]]],G 16777184 64]],B,G 13697024 64,G 16248704 64,B],C 2,M 5766463 184526816 30 [53,147,0,349,42,0,121,117] [G 4647632 64,G 4980128 64]]]],C 3,P 272040991 4 [B,B,B,B,B,B,G 108163063 8,B,B],G 262112 64,C 4],C 5,G 94292 64,G 126944 64]
private def cuts122 : List State := [(33,13520383,166153499473114484112975882535043072,[13520383,1048573,2143,11,19,8191,126943,4194271]),(33,13520383,10633823966279326983230456482242756608,[13520383,1048447,2143,11,19,126943,524287,4194271]),(35,1508671,324518553658426726783156020576256,[1508671,131071,26407,19,8191,126943,524287]),(38,94291,9223372036854775808,[94291,8191,19,3967,26407]),(38,131071,302231454903657293676544,[131071,8191,19,11,2143,3967,26407]),(39,53503,73786976294838206464,[53503,3967,2143,3301,8191])]
private theorem valid122 : Valid 40 8191 288230376151711744 [8191,3301,19,11,2143,3967] := by
  refine checkTree_sound (cuts := cuts122) ?_ cert122 40 8191 288230376151711744 [8191,3301,19,11,2143,3967] (by decide +kernel)
  intro s hs
  simp only [cuts122, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid114
  · exact valid116
  · exact valid118
  · exact valid119
  · exact valid120
  · exact valid121

private def cert123 : Cert := P 8191 16 [P 63487 2 [P 62983 8 [P 131071 4 [B,G 62984 64]],P 126943 32 [B,B],P 63487 8 [G 16382 64]],P 8191 24 [P 55717 8 [P 55717 8 [G 16382 64]],P 55717 4 [N 131071 3 [G 63464 64,P 131071 24 [U 63464 64],B],P 126943 4 [B,P 131071 24 [G 126944 64],G 103142 64]]],P 26407 8 [P 26407 8 [N 131071 3 [P 131071 24 [G 94292 64],P 524287 3 [B,P 1015423 4 [P 3583057 8 [G 1048574 64,P 3583057 16 [P 13520383 4 [N 2147477503 1 [B,B,G 108163063 64],G 8123384 64]]],B],B,G 349052 64,B,P 1015423 8 [P 4194271 4 [P 4194271 8 [G 1048574 64]],M 1048573 33554336 24 [31,1,0,22,0,0,7] [P 1508671 32 [G 1048574 64]]]],P 131071 24 [P 428023 8 [P 524287 16 [G 428024 64]]],G 94292 64,B],C 0],P 63487 3 [B,G 26408 64,P 829063 16 [P 829063 16 [P 829063 32 [P 8503423 3 [G 1048574 64,P 16777183 3 [B]]],P 1048573 32 [G 829064 64]],B,B,P 1048447 12 [P 1048447 24 [P 16777183 2 [U 1048574 64,P 16777183 3 [G 2096894 64,B]]],P 8126431 2 [B,B,B],P 1048573 32 [P 2096893 32 [G 1048574 64]]],B,G 524288 64,P 4194271 2 [P 4194271 12 [B],B,P 4194271 12 [P 8126401 16 [P 33554167 8 [G 8503424 64]]],B,P 67108351 24 [P 88281943 16 [G 67108352 64,G 57312392 64],P 209573887 4 [P 536866807 8 [P 536866807 24 [P 2147483647 6 [G 536866808 64]],N 4160741383 1 [B,G 1123549184 64,B,P 4160741383 8 [P 4160741383 16 [P 143814295423 12 [G 4160741384 64]],G 2147483648 64],G 2147483648 64],G 136054784 64,G 212240384 64,G 260046848 64,P 536866807 24 [G 260046848 64]],N 2147205121 1 [G 209573888 64,G 260046848 64,B],P 260046847 16 [G 136054784 64],G 136054784 64],B,B,B,B,B,G 57312392 64,B]]]],G 8192 64],P 9151 32 [G 8192 64],P 9151 24 [P 9151 32 [P 36607 12 [G 16382 64,P 63463 8 [G 16382 64],P 63463 8 [P 131071 8 [G 63464 64],P 63463 16 [P 622477 32 [P 22253863 6 [P 128958847 8 [B,B],G 1015424 64,B],B,P 1015423 32 [P 1048573 32 [G 1015424 64]],P 4194271 32 [B,B,B,B]]]]]],P 16381 32 [G 10868 64,P 18301 32 [G 16382 64]]]]
private def cuts123 : List State := [(40,8191,288230376151711744,[8191,3301,19,11,2143,3967])]
private theorem valid123 : Valid 43 2143 137438953472 [2143,11,13,19,31,127] := by
  refine checkTree_sound (cuts := cuts123) ?_ cert123 43 2143 137438953472 [2143,11,13,19,31,127] (by decide +kernel)
  intro s hs
  simp only [cuts123, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid122

private def cert124 : Cert := M 4153 132896 16 [0,30,1,17,0,3] [P 8191 24 [G 4154 64,P 8191 24 [P 26407 8 [P 26407 16 [G 16382 64]],P 26407 8 [P 26407 16 [P 63463 8 [N 131071 6 [P 442333 8 [L 131072 8388608 24 [4,0,0,67,0,0]],P 1015423 2 [P 1015423 16 [P 2195383 12 [G 1048574 64,P 8123383 8 [G 2195384 64,P 33548287 2 [B,G 8123384 64]]]],B,G 524288 64,P 33548287 16 [B,B,B,B]],B],P 131071 12 [P 131071 24 [P 262111 12 [P 447961 16 [P 524221 32 [G 447962 64]]]],G 63464 64,P 262111 8 [P 524287 6 [P 524221 32 [P 524287 32 [P 2195383 12 [G 524288 64]]],G 274424 64,P 1048447 8 [P 1048447 16 [P 2195383 12 [P 4194271 16 [P 13520383 8 [G 4194272 64]],P 4194271 12 [P 13520383 8 [G 4194272 64,P 67108351 2 [P 67108351 12 [G 16777184 64],B,G 16777184 64]],P 13520383 8 [G 4194272 64],P 67108351 16 [B,G 13520384 64,B,B]]]],P 4194271 3 [P 4194271 6 [N 2147483647 3 [B,B,B,G 536866807 64,B]],P 67108351 12 [B,B,G 13520384 64,B,B],P 4194271 8 [G 1048574 64]],G 524288 64]],P 524287 6 [B,P 524287 24 [P 1015423 32 [G 524288 64],P 1015423 16 [P 2195383 12 [G 1015424 64,P 16777183 2 [B,G 2195384 64,B]],P 2195383 12 [G 1048574 64,P 2195383 24 [P 8123383 8 [N 108161023 1 [G 8123384 64]]]]]],P 1015423 16 [P 1048447 32 [G 1015424 64]],P 1048447 8 [P 4194271 64 [P 67108351 2 [G 33554167 8],B,B,B],P 4194271 32 [B,B,B,B],G 1015424 64,P 4194271 8 [G 1048574 64,P 4194271 12 [P 8123383 8 [N 108161023 1 [P 108161023 64 [B,P 536866807 8 [N 2147483647 3 [P 14021531527 2 [G 2147483648 64]]]],G 67108352 64,B,G 16777184 64],B,P 16777183 12 [G 8123384 64]],P 8123383 8 [G 8123383 32]],P 4194271 12 [G 2096894 64,N 67108351 1 [G 4194272 64,N 108161023 1 [G 67108352 64,B]]]]]],G 131072 64]],P 131071 16 [G 63464 64]]],P 26407 16 [P 34303 24 [P 52813 32 [G 34304 64]]]]],P 8191 24 [P 26407 16 [G 8192 64]]],P 7933 32 [G 6968 64],C 0,P 6967 24 [G 4154 64,P 8191 24 [G 7934 64,P 8191 32 [P 13933 32 [P 16381 32 [G 13934 64]]]]],B,B,P 7873 16 [G 4154 64,P 8191 24 [P 34303 12 [G 8192 64]]],B,C 1,C 2,C 3]
private def cuts124 : List State := [(43,991,137438953472,[991,67,11,13,19,127]),(43,1741,8589934592,[1741,11,19,31,127]),(43,1663,549755813888,[1663,67,11,19,31,127]),(43,2143,137438953472,[2143,11,13,19,31,127])]
private theorem valid124 : Valid 44 127 4294967296 [127,31,19,13,11,67] := by
  refine checkTree_sound (cuts := cuts124) ?_ cert124 44 127 4294967296 [127,31,19,13,11,67] (by decide +kernel)
  intro s hs
  simp only [cuts124, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact valid75
  · exact valid76
  · exact valid112
  · exact valid123

private def cert125 : Cert := P 607 12 [G 572 64,B,P 2287 4 [P 4831 12 [P 7927 12 [P 8191 32 [P 9661 32 [G 8192 64]]],P 7927 16 [P 9151 32 [P 9151 32 [P 9661 32 [P 16381 32 [G 9662 64]]],G 8192 64],N 8191 16 [U 7928 64,P 9661 32 [P 131071 3 [U 9662 64,P 131071 4 [N 524287 24 [P 1236727 8 [G 524288 64],P 4194271 2 [P 67108351 16 [B,G 33548288 64,B,B],G 524288 64]],B]],P 16381 32 [P 131071 4 [U 16382 64]]]]],P 7927 16 [P 8191 32 [G 7928 64]],P 7927 12 [P 8191 32 [P 9661 32 [P 16381 32 [G 9662 64]]],N 94291 1 [P 94291 4 [P 94291 4 [L 16382 1048448 20 [0,0,0,0,18,0]]],P 94291 3 [G 9662 64,P 154591 32 [P 154591 32 [P 524287 16 [G 524287 16]],B,G 131072 64,B],P 262111 2 [B,P 262111 16 [G 154592 64,P 262111 32 [P 524287 16 [P 1236727 12 [P 1236727 24 [P 1236727 24 [G 1048574 64]],G 524288 64]]]],G 154592 64,B,P 262111 32 [G 154592 64]]],G 8192 64]]],C 0,G 1742 64,P 3967 24 [G 2144 64],P 3967 32 [G 2288 64]],C 1]
private def cuts125 : List State := [(43,571,1073741824,[571,67,31,151]),(44,127,4294967296,[127,31,19,13,11,67])]
private theorem valid125 : Valid 45 67 33554432 [67,11,13,19,31] := by
  refine checkTree_sound (cuts := cuts125) ?_ cert125 45 67 33554432 [67,11,13,19,31] (by decide +kernel)
  intro s hs
  simp only [cuts125, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid60
  · exact valid124

private def cert126 : Cert := P 262111 16 [P 349051 24 [P 524287 16 [P 524287 24 [P 1015423 32 [G 524288 64]]],P 524221 32 [G 349052 64,G 425084 64]],G 144848 64,P 349051 24 [P 524287 16 [P 1015423 16 [P 1015423 32 [P 1048573 32 [P 2215903 24 [G 1048574 64]]],G 524288 64]],P 524221 32 [G 349052 64,P 524287 32 [G 524222 64]],P 1015423 8 [P 1015423 16 [P 1015423 32 [P 1396207 24 [P 1685503 32 [G 1396208 64],P 1685503 32 [P 4194271 16 [G 1685504 64]]]],P 1015423 24 [P 1685503 16 [G 1015424 64,P 4194271 8 [P 4194271 16 [P 67108351 24 [B]],G 1685504 64,P 8123383 8 [P 16777183 12 [G 8123384 64],P 67108351 32 [N 2147483647 6 [N 2147483647 24 [U 536866808 64]],B,B],B]]],P 1685503 16 [G 1048574 64,P 1685503 32 [P 4194271 16 [G 1685504 64]]]],P 1685503 12 [P 1685503 16 [P 4194271 8 [P 44678527 24 [B,B],P 16777183 6 [G 4194272 64]]],P 1685503 16 [G 1048574 64]],P 1048573 32 [G 1015424 64]],P 1048447 8 [G 1015424 64,P 4194271 32 [B,B,B],P 4194271 8 [G 1048574 64,P 2096893 32 [P 4194271 16 [N 67108351 1 [G 4194272 64]]],P 4194271 12 [P 8123383 8 [P 16777183 6 [G 8123384 64,P 33554167 8 [G 16777184 64,P 74161663 64 [B,P 1073733343 2 [G 1073733343 4]]]],B,G 4194272 64],P 8123383 8 [G 4194272 64]]]],P 1048447 16 [G 524288 64],P 1015423 24 [P 1048447 32 [G 1015424 64]],G 524288 64]]]
private theorem valid126 : Valid 35 69247 2361183241434822606848 [69247,8191,823,11,7933,9661] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert126 35 69247 2361183241434822606848 [69247,8191,823,11,7933,9661] (by decide +kernel)

private def cert127 : Cert := P 9661 32 [P 63463 8 [G 9662 64,P 63463 8 [P 69247 12 [P 131071 24 [P 138493 32 [P 144847 32 [G 138494 64]]]],P 144847 4 [P 262111 12 [G 144848 64,P 1048447 4 [P 1685503 4 [G 1048448 64,B,B,N 2147483647 3 [U 1685504 64,P 2147483647 6 [B,B],B],P 5766463 4 [P 5766463 8 [P 46137211 64 [B,U 24374768 64]],G 1685504 64,P 16777183 3 [N 92263291 1 [L 16777184 1073739776 30 [0,0,0,0,84,0,0],U 24374768 64],P 46131667 64 [B,U 24374768 64,B],B]]],P 1048447 24 [G 524288 64],P 1048447 8 [P 1186586623 8 [B,B,B,B],P 2215903 12 [P 74161663 12 [G 2215904 64],P 16777183 3 [P 16777183 6 [P 74161663 32 [B]],G 2215904 64,P 1186586623 8 [B,B,B]]]],P 1685503 8 [P 1685503 16 [P 1685503 16 [P 2215903 24 [G 1685504 64]]],P 1685503 16 [P 1685503 16 [P 16777183 2 [B,G 2215904 64,P 16777183 64 [B]]],P 1685503 16 [P 2215903 24 [G 1685504 64]]],G 524288 64],G 524288 64,P 2215903 3 [P 2215903 24 [G 2096894 64,P 4194271 24 [G 2215904 64,P 4194271 24 [G 4194271 32]]],B,B,G 1685504 64,P 4194271 64 [P 67108351 2 [N 2147483647 1 [G 33554168 64]],P 67108351 24 [B,B],B,B],B,P 5766463 4 [P 46137211 16 [P 2147483647 24 [B,B,P 2147483647 32 [G 2147477504 64],B,B,P 7294755967 6 [P 7294755967 16 [G 2147483648 64],G 2147483648 64],L 2147477504 137438560256 36 [0,0,3,51,0,0,14,0]],P 113980561 3 [G 67108352 64],B,B],P 5766463 24 [P 16777183 12 [G 5766464 64]],P 16777183 6 [P 16777183 12 [P 33554167 8 [G 16777184 64]],G 5766464 64,P 67108351 2 [G 16777184 64,B,B]],P 16777183 32 [B,P 2147483647 24 [B,G 1476392192 64,B,B,B,P 7294755967 6 [G 2147483648 64]],B,B,B],G 4194272 64]]],P 425083 16 [P 524287 16 [P 4194271 3 [P 4194271 6 [P 4194271 8 [G 1048574 64]],G 524288 64]],P 524221 32 [P 524287 32 [G 524222 64]]]],C 0,B,L 131072 8388608 24 [4,124,15,223,3,29,0]]]],P 16381 32 [P 69247 8 [G 16382 64]]]
private def cuts127 : List State := [(35,69247,2361183241434822606848,[69247,8191,823,11,7933,9661])]
private theorem valid127 : Valid 39 4831 562949953421312 [4831,823,11,541,3967] := by
  refine checkTree_sound (cuts := cuts127) ?_ cert127 39 4831 562949953421312 [4831,823,11,541,3967] (by decide +kernel)
  intro s hs
  simp only [cuts127, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid126

private def cert128 : Cert := P 76837 6 [M 308101 9859232 24 [0,0,102,0,0,13] [B,P 19516597 6 [G 2029568 64,B,B,B],P 524287 24 [P 2029567 8 [G 524288 64],P 2029567 8 [G 524288 64]],B,P 2029567 4 [P 2029567 8 [P 4194271 8 [P 4194271 16 [P 12126943 8 [P 33548287 8 [P 33554167 16 [G 33548288 64]]]],G 2029568 64]],P 4194271 3 [B,B,G 2029568 64,B],P 2029567 8 [P 4194271 8 [P 33548287 2 [G 9859232 64,P 33548287 8 [P 39341047 16 [P 67108351 24 [G 39341048 64]]],B,P 33554167 8 [B,G 33548288 64,P 54001663 8 [P 315495391 6 [P 315495391 6 [P 1073733343 32 [P 2147477503 16 [G 1073733344 64],P 2147483647 64 [N 50063212543 1 [P 50063212543 2 [G 2147483648 64],G 2147483648 64],G 2147477504 64,P 6056230903 8 [N 28312423890943 1 [U 6056230904 64,B],B,P 8796067856383 4 [U 6056230904 64]]]],P 2147483647 24 [B,G 2147477504 64,B,P 6056230783 8 [P 6056230783 16 [G 2147483648 64],G 2147483648 64]]],P 315495391 8 [G 54001664 64],G 54001664 64],G 47314304 64,P 315495391 6 [P 315495391 8 [G 315495391 8],G 54001664 64]]]],P 4917631 24 [P 9859231 24 [P 16777183 16 [G 16777183 32]]]]],G 524288 64]],G 47744 64,P 131071 12 [P 262111 12 [P 1048447 8 [P 1674271 8 [P 1674271 16 [P 2029567 16 [P 4194271 16 [G 2029568 64,P 4194271 24 [P 14478367 8 [G 4194272 64]]],G 1674272 64]],P 1674271 16 [G 1048574 64]],G 524288 64]],P 381943 8 [P 524221 32 [P 524287 32 [G 524222 64]],B,P 1048447 8 [P 2029567 8 [P 2029567 16 [P 13394431 2 [B,P 16777183 6 [P 97777663 32 [P 635961343 3 [B,G 1073733343 6,N 5087040583 1 [P 2147483647 16 [P 5087040583 12 [G 2147483648 64]],N 2147483647 16 [P 274842779647 4 [U 2147483648 64],P 274842779647 2 [P 274842779647 24 [B],U 2147483648 64]],G 1073733344 64,G 2147483648 64]],B,B,P 115824517 32 [G 97777664 64]],P 64946143 12 [G 16777184 64]],G 4194272 64]],P 2029567 12 [P 67108351 32 [B,B,B,P 153866623 16 [G 67108352 64],B],P 67108351 32 [P 2147483647 16 [B,B,B,U 635961344 64],B,B,B,B,P 153866623 16 [G 67108352 64]]],P 2029567 16 [P 4194271 16 [G 2029568 64]]],P 1048447 16 [P 1048573 32 [P 2029567 32 [P 2096893 32 [P 4194271 24 [G 2096894 64]]]]],G 524288 64]]],B]
private theorem valid128 : Valid 39 8191 288230376151711744 [8191,991,373,103,127,1213] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert128 39 8191 288230376151711744 [8191,991,373,103,127,1213] (by decide +kernel)

private def cert129 : Cert := P 109576183 8 [P 109576183 16 [N 4499118379057 1 [U 4537188224 64,B,B,B],B],G 67108352 64,P 109576183 32 [G 67108352 64],N 1125435391 1 [P 8522760703 32 [G 4537188224 64,B,B,P 68718952447 3 [G 68718952447 4],P 68718952447 32 [B,B,B,B],P 68718952447 32 [B,B,B]],P 536866807 8 [P 2147477503 3 [P 2147477503 24 [G 2147477503 32],G 1125435392 64,P 2147483647 12 [N 2147483647 32 [U 2147477504 64],G 2147477504 64,P 4261412863 12 [P 4261412863 32 [P 7012875703 16 [G 4261412864 64]],P 7012875703 8 [P 7012875703 64 [B],G 7012875703 64],G 2147483648 64]]]],G 109576184 64],P 4294148101 16 [P 4294148101 32 [G 2147483648 64],B,B,B,G 2147483648 64],P 109576183 16 [N 2147477503 1 [P 2147477503 3 [G 876609464 64],P 2199006445567 2 [B,U 4537188224 64,B,B,B]],P 536866807 8 [P 2147477503 3 [G 876609464 64,P 2147477503 12 [P 2147483647 24 [G 2147477504 64]]]]]]
private theorem valid129 : Valid 31 13697023 1361129467683753853853498429727072845824 [13697023,131071,16381,127,4327,63463,210943,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert129 31 13697023 1361129467683753853853498429727072845824 [13697023,131071,16381,127,4327,63463,210943,1048573] (by decide +kernel)

private def cert130 : Cert := P 37125967 24 [P 67108351 8 [P 637532953 32 [P 4294148101 2 [G 2147483648 64],P 5099339743 2 [G 2147483648 64],B,B,B],P 167056663 12 [N 2147483647 1 [B],G 67108352 64],G 39845888 64],B,P 67108351 12 [P 109576183 8 [N 2147483647 12 [N 2147483647 3 [G 876609464 64],B],G 109576183 32],G 33548288 64],G 33548288 64,B,P 39845887 24 [P 67108351 24 [P 67108351 32 [N 2147483647 1 [G 67108352 64]],G 39845888 64],P 67108351 32 [G 39845888 64]]]
private theorem valid130 : Valid 32 1099057 20769187434139310514121985316880384 [1099057,210943,63463,19,11,16381,131071,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert130 32 1099057 20769187434139310514121985316880384 [1099057,210943,63463,19,11,16381,131071,524287] (by decide +kernel)

private def cert131 : Cert := P 5722111 4 [P 46137211 24 [P 66572383 32 [G 39845888 64],P 159354367 32 [B,P 1125435391 3 [G 536866808 64,P 2357498713 4 [P 5099339743 12 [P 5099339743 24 [G 2147483648 64],G 2147483648 64],P 2357498713 32 [G 2147483648 64],P 5099339743 64 [N 69749517853 1 [G 5099339744 64,B,P 70368206127103 12 [B],B],B,P 301759835263 8 [G 5099339744 64],G 4261412864 64,N 69749517853 1 [G 5099339744 64,B,P 8796067856383 6 [B]]],G 2147483648 64]],N 2147477503 1 [B],B,B,B,B],B,P 67108351 16 [P 67108351 24 [N 2147483647 1 [U 92274422 64,P 536866807 8 [B]],N 2147477503 1 [P 2147483647 24 [P 81589433983 6 [N 81589433983 1 [U 2147483648 64],U 2147483648 64],G 2147477504 64],B],P 738197503 3 [P 2147477503 24 [P 2147483647 12 [N 2147483647 64 [P 2231984444401 12 [U 2147483648 64]],G 2147477504 64],G 738197504 64],B]],P 159354367 12 [N 2147477503 1 [G 536866807 64],G 67108352 64],P 92274421 32 [P 159354367 24 [G 92274422 64]],P 67108351 32 [N 2147483647 1 [U 92274422 64,P 536866807 8 [N 2147483647 32 [P 2231984444401 3 [B]]]]]],B,P 67108351 12 [P 2147477503 12 [G 2147477503 24],G 66572384 64,P 2147477503 12 [G 67108352 64]],P 66572383 32 [P 66572383 32 [P 67108351 32 [N 2147477503 1 [G 67108352 64]]],P 67108351 32 [G 66572384 64],P 66572383 32 [P 92274421 32 [G 67108352 64,P 92274421 32 [P 536866807 8 [G 92274422 64]]]]],B,B,B,P 46137211 32 [P 46137211 32 [N 2147477503 1 [G 39845888 64],P 738197503 3 [N 2147477503 1 [B],N 2147483647 1 [G 92274422 64],P 738197503 3 [B]],P 738197503 3 [N 2147483647 1 [U 92274422 64]]],G 37125968 64,G 39845888 64,P 46137211 32 [P 159354367 12 [G 39845888 64],P 738197503 3 [N 2147483647 1 [G 92274422 64]]]],C 0,P 66572383 32 [P 67108351 32 [G 66572384 64]],P 46137211 32 [P 67108351 32 [G 39845888 64],P 67108351 32 [P 92274421 32 [G 67108352 64]],P 67108351 32 [P 92274421 32 [G 67108352 64],P 67108351 32 [N 2147477503 1 [N 4261412863 1 [G 536866808 64,G 2147477504 64,G 2147483648 64]]],P 67108351 32 [N 2147483647 1 [G 92274422 64,P 536866807 8 [P 4261412863 32 [B,P 4537188223 64 [N 2199006445567 1 [U 4537188224 64]]]]]]]],B],G 5722111 32,B,B,P 16777183 6 [P 33548287 8 [G 16777184 64]],B,P 9281491 16 [G 5722112 64,P 16777183 12 [P 33548287 8 [G 16777184 64],P 17584927 32 [G 16777184 64]]],C 1]
private def cuts131 : List State := [(31,13697023,1361129467683753853853498429727072845824,[13697023,131071,16381,127,4327,63463,210943,1048573]),(32,1099057,20769187434139310514121985316880384,[1099057,210943,63463,19,11,16381,131071,524287])]
private theorem valid131 : Valid 33 524287 10384593717069655257060992658440192 [524287,131071,16381,11,19,127,4327,63463,210943] := by
  refine checkTree_sound (cuts := cuts131) ?_ cert131 33 524287 10384593717069655257060992658440192 [524287,131071,16381,11,19,127,4327,63463,210943] (by decide +kernel)
  intro s hs
  simp only [cuts131, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid129
  · exact valid130

private def cert132 : Cert := M 720763 5766104 30 [140,0,0,2235,1398,0,1209,0] [G 622478 64,P 1099057 16 [P 2411593 12 [P 4194271 8 [P 33292033 32 [B,G 17584928 64],P 67108351 32 [B,B]],P 5261623 8 [G 4194272 64],G 1099058 64],G 657704 64,P 1244953 32 [P 4194271 16 [G 1244954 64]],P 2411593 12 [P 4194271 16 [G 2411594 64,P 33548287 2 [G 4194272 64,N 148504063 1 [G 33548288 64,G 67108352 64,B]]],P 16777183 2 [B,B,G 4194272 64,B],P 5261623 8 [P 16777183 12 [G 5261624 64],B],P 4194271 16 [G 2411594 64],P 16777183 2 [P 33292033 4 [P 33548287 32 [G 17584928 64,G 33292034 64],P 4261412863 32 [B,P 79023079423 12 [B],B,B,B,G 2450178488 64,B,B,P 9429991807 12 [N 137437872127 1 [G 4537179698 64],G 4537179698 64,P 79023079423 3 [G 4537179698 64]]],G 17584928 64],B,B,B,P 17584927 12 [G 16777184 64],B]]],P 1698751 6 [G 1099058 64,M 4194271 33554168 30 [344,448,0,247,0,0,0] [P 33292033 32 [B,B]],P 33548287 12 [G 4194272 64,B],P 4194271 8 [P 9281491 8 [G 5722112 64,P 17584927 12 [G 33554167 8,G 9281492 64]],P 9281491 6 [P 33554167 8 [G 9281492 64],B]],P 2411593 16 [P 4194271 16 [P 67108351 2 [N 2147483647 1 [G 33554168 64]]]],C 0],P 3565447 6 [G 524288 64],P 2411593 4 [G 1001984 64,P 4194271 8 [P 67108351 32 [P 78439441 32 [P 159353983 24 [P 536866807 8 [G 159353984 64]]],P 159353983 12 [P 313757767 8 [P 2510062111 2 [B,G 2147483648 64],G 313757767 32],G 54001664 64],G 54001664 64,B]],B,P 16777183 2 [B,P 33548287 8 [P 33548287 12 [P 33548287 24 [P 33554167 32 [N 2147483647 12 [G 33554168 64]]],G 16777184 64],G 16777184 64],B,G 7953248 64,B,P 66572383 2 [G 39219722 64,G 33292034 64,G 54001664 64,G 33548288 64,B,P 66572383 16 [P 39219721 32 [P 496788157 4 [P 313757767 8 [P 2510062111 32 [P 40160993791 3 [G 2510062112 64]]],U 54001664 64]],P 67108351 24 [P 78439441 32 [P 313757767 12 [G 78439442 64]],G 54001664 64],P 67108351 32 [P 78439441 32 [G 67108352 64]],G 54001664 64]]]],G 657704 64,M 1048573 33554336 30 [1984,0,0,1825,762,0,474,0,448] [P 1048573 32 [P 4194271 8 [G 1048574 64]],L 1001984 64126976 30 [234,479,31,0,1887,27,0,2015],P 1244953 32 [G 1099058 64,P 1244953 32 [P 4194271 16 [G 1244954 64]]],P 1099057 32 [P 1099057 32 [P 4194271 16 [G 1099058 64]],L 1048574 67108736 30 [0,0,1889,0,826,7,480,0]]]]
private def cuts132 : List State := [(33,524287,10384593717069655257060992658440192,[524287,131071,16381,11,19,127,4327,63463,210943])]
private theorem valid132 : Valid 35 131071 9671406556917033397649408 [131071,16381,103,11,19,127,4327,63463] := by
  refine checkTree_sound (cuts := cuts132) ?_ cert132 35 131071 9671406556917033397649408 [131071,16381,103,11,19,127,4327,63463] (by decide +kernel)
  intro s hs
  simp only [cuts132, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid131

private def cert133 : Cert := P 262111 12 [P 524287 16 [P 524287 24 [G 524222 64]],P 657703 12 [P 657703 24 [M 657703 21046496 24 [0,7,19,0,48,0,0] [P 1674271 16 [L 1048574 67108736 30 [0,29,480,1250,28,826,0,0],P 4194271 8 [G 1674272 64,P 5261623 12 [P 5261623 16 [P 23065723 8 [G 5261624 64]],G 4194272 64]]]],P 1048573 32 [P 1674271 24 [G 1048574 64]]],P 1048447 8 [M 1988197 15905576 30 [0,377,185,810,0,0] [P 6697087 64 [P 67108351 32 [B,P 2147483647 12 [B],B],B,B,P 26788351 8 [P 214306783 2 [G 39845888 64,P 214306783 8 [G 39845888 64]]],B],G 1674272 64,P 9960217 32 [B,P 67108351 32 [B,P 2147483647 12 [B],B,B],B,P 16777183 24 [G 9960218 64],B,P 33554167 8 [P 33554167 16 [P 2147483647 6 [G 33554168 64,P 2147483647 12 [P 13715635711 24 [B,G 3428908928 64,B]]],G 26788352 64],G 26788352 64,P 159363487 2 [P 463021183 2 [B,N 2147483647 4 [U 214306784 64],B,G 214306784 64],B,G 39845888 64,P 159363487 12 [G 39845888 64]],P 33554167 32 [G 26788352 64]]]],P 1674271 16 [G 1048574 64,M 1988197 63622304 24 [16,0,0,16,5,8,2] [G 1674272 64,P 2411593 24 [G 1988198 64,P 2411593 32 [P 4194271 24 [G 2411594 64]],G 2096894 64]]]],L 524288 33554432 24 [31,0,0,49,0,31,19,7]]]
private theorem valid133 : Valid 35 63463 147573952589676412928 [63463,11,19,4327,8191,52321] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert133 35 63463 147573952589676412928 [63463,11,19,4327,8191,52321] (by decide +kernel)

private def cert134 : Cert := P 131071 12 [P 190387 16 [P 428023 8 [P 26788351 16 [P 35446783 12 [P 214306783 2 [G 35446784 64]],B,B,B,G 6848384 64,B,B,B],P 524287 24 [G 524222 64,P 524287 32 [P 1015423 32 [G 524288 64]]],P 1015423 8 [P 1015423 16 [P 1674271 16 [P 4194271 12 [G 4194271 24],P 6848383 4 [B,B,G 6697088 64,P 35446783 3 [P 274608727 12 [P 1073733343 2 [G 274608728 64,G 463014962 64,B],B,B,U 35446784 64],P 35446783 12 [P 67108351 16 [G 35446784 64]],G 16777184 64],P 16777183 12 [P 16777183 24 [G 6848384 64],G 6848384 64]]],P 1674271 16 [P 4194271 12 [P 8123383 12 [G 4194272 64]],P 6697087 64 [B,B,P 33554167 8 [G 26788352 64,P 214306783 2 [G 35446784 64,P 214306783 8 [P 2147483647 24 [B,P 4537188223 12 [G 2147483648 64]]]]],B],P 16777183 32 [B,B,G 6697088 64,B,P 33554167 8 [G 26788352 64,P 214306783 2 [P 3704111041 24 [B,B,B,B,G 2147483648 64],G 35446784 64,P 214306783 8 [P 2147483647 24 [B,G 1073733344 64]]],P 33554167 32 [P 35446783 32 [G 33554168 64]]]]],P 1674271 16 [P 4194271 16 [G 1674272 64],P 4194271 12 [P 6848383 12 [G 4194272 64],P 6848383 8 [P 8123383 32 [P 26788351 16 [G 8123384 64],P 8123383 32 [P 33554167 12 [G 8123384 64]]],G 6697088 64,P 35446783 3 [G 35446783 12,P 67108351 6 [G 35446784 64,B],P 463014961 32 [B,B,B,B]]]]]],P 1015423 24 [P 1048573 32 [P 1674271 32 [P 2096893 32 [G 1674272 64]],P 1674271 32 [P 2096893 32 [P 4194271 16 [P 8123383 12 [P 35446783 3 [G 8123384 64,N 2147477503 1 [P 1073733343 2 [P 4537188223 32 [P 4537188223 24 [N 1795036865077 1 [M 1795036865077 114882359364928 48 [0,4,0,0,0,304,0,0] [B]]],P 1795036865077 8 [B,P 5733011969863 16 [B,G 1795036865078 64],B],G 2147483648 64]],G 35446784 64,B]],G 4194272 64],P 6697087 16 [P 8123383 32 [G 6697088 64]]],P 4194271 24 [G 2096894 64]],G 1048574 64]]],P 1048447 32 [P 1048573 32 [P 1674271 32 [G 1048574 64]]]]],C 0,P 262111 32 [G 190388 64]],P 190387 16 [G 131072 64],P 262111 12 [P 428023 8 [G 262112 64,P 524287 16 [G 428024 64,P 524287 24 [P 4194271 6 [G 524288 64],P 4194271 6 [P 4194271 6 [P 4194271 8 [G 4194271 16]],G 524288 64]]]],G 131072 64]]
private def cuts134 : List State := [(35,63463,147573952589676412928,[63463,11,19,4327,8191,52321])]
private theorem valid134 : Valid 37 26161 9223372036854775808 [26161,7933,11,19,4327,8191] := by
  refine checkTree_sound (cuts := cuts134) ?_ cert134 37 26161 9223372036854775808 [26161,7933,11,19,4327,8191] (by decide +kernel)
  intro s hs
  simp only [cuts134, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid133

private def cert135 : Cert := P 428605663 2 [B,B,G 274608728 64,B,B,B,P 2147483647 32 [B,B,B,B],B,B,P 1429716991 3 [G 536866808 64,P 2147477503 8 [P 2147483647 12 [P 5099621887 6 [B,P 5099621887 24 [P 18858649171 6 [P 6047296648447 12 [U 18858649172 64]]],G 2147483648 64],L 2147477504 137438560256 36 [0,0,5,51,0,0,0],P 2550117337 16 [P 2550117337 32 [P 5099621887 24 [U 2550117338 64]],G 2147483648 64]],G 738197504 64,P 2147477503 12 [P 2147483647 16 [P 5099621887 24 [G 2147483648 64]]]],G 738197504 64,P 738197503 32 [P 1429716991 24 [G 738197504 64]]]]
private theorem valid135 : Valid 31 13393927 41538374868278621028243970633760768 [13393927,7933,11,19,4327,131071,524221,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert135 31 13393927 41538374868278621028243970633760768 [13393927,7933,11,19,4327,131071,524221,1048573] (by decide +kernel)

private def cert136 : Cert := P 274608727 3 [P 274608727 24 [G 128958848 64],G 128958848 64,B,B,B,P 536866807 8 [P 2130434143 8 [G 536866808 64],P 4126683103 2 [G 2147477504 64,P 4126683103 8 [P 29205934591 4 [G 4126683104 64,P 29205934591 64 [B]],P 29205934591 4 [G 4126683104 64]],G 2147483648 64],P 4261412863 24 [N 53545338367 1 [G 7012875704 64,B,B,B,G 29205934592 64,P 29205934591 8 [P 55286443543 64 [G 274842779647 6,G 53545338368 64]],B],B,B,N 53545338367 1 [P 53545338367 2 [B],G 2147483648 64],P 29205934591 4 [P 29205934591 4 [P 53545338367 2 [U 29205934592 64]],G 2147483648 64],P 4261412863 32 [P 29205934591 4 [G 4261412864 64]],B,G 2147483648 64]]]
private theorem valid136 : Valid 31 13697023 340282366920938463463374607431768211456 [13697023,13183,7933,127,4327,131071,524221,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert136 31 13697023 340282366920938463463374607431768211456 [13697023,13183,7933,127,4327,131071,524221,1048573] (by decide +kernel)

private def cert137 : Cert := P 67108351 16 [P 1125435391 2 [G 67108352 64],P 1125435391 2 [G 67108352 64,P 1125435391 32 [B]],P 2147477503 12 [B,B,P 5099621887 16 [P 5099621887 24 [P 27164621023 4 [G 5099621888 64]],G 2147483648 64]],N 2130434143 1 [G 536866807 8,P 8522760703 32 [B,P 68718952447 32 [B,B,B],P 55286443543 4 [N 274842779647 1 [G 55286443544 64,G 68718952448 64]],B,P 68718952447 32 [B,L 55286443544 3538332386816 42 [0,0,0,49,126,0,0],B,B,B],P 55286443543 4 [G 8522760704 64],P 68718952447 32 [B,L 55286443544 3538332386816 42 [0,0,0,49,126,0,0,0],B,B]],P 2147483647 24 [P 2147483647 32 [G 2147477504 64],B,G 2147477504 64]]]
private theorem valid137 : Valid 31 22339327 1329227995784915872903807060280344576 [22339327,13183,19,127,4327,131071,524221,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert137 31 22339327 1329227995784915872903807060280344576 [22339327,13183,19,127,4327,131071,524221,1048573] (by decide +kernel)

private def cert138 : Cert := P 16777183 8 [P 17584927 12 [G 16777184 64]]
private theorem valid138 : Valid 32 2320207 41538374868278621028243970633760768 [2320207,524221,131071,4327,127,19,7933,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert138 32 2320207 41538374868278621028243970633760768 [2320207,524221,131071,4327,127,19,7933,524287] (by decide +kernel)

private def cert139 : Cert := P 13697023 12 [L 4194272 268433408 30 [56,120,0,140,45,52,0,0]]
private theorem valid139 : Valid 32 3348481 5192296858534827628530496329220096 [3348481,524221,131071,4327,19,11,7933,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert139 32 3348481 5192296858534827628530496329220096 [3348481,524221,131071,4327,19,11,7933,524287] (by decide +kernel)

private def cert140 : Cert := P 17584927 4 [P 39845887 64 [P 39845887 32 [P 1073733343 2 [G 39845888 64]],N 637532953 1 [B,N 2130434143 1 [G 637532954 64,B],G 39845888 64,P 1073733343 32 [G 637532954 64,B,B]],P 428605663 2 [B,B,B,B],P 1275065983 12 [U 39845888 64,P 1073733343 2 [B]],G 35446784 64],P 35446783 24 [G 16777184 64],P 1275065983 3 [B,N 1714422271 1 [B],N 2147483647 1 [B,G 1275065984 64,B,G 1714422272 64],G 67108352 64,B],G 16777184 64]
private theorem valid140 : Valid 32 1396207 41538374868278621028243970633760768 [1396207,524221,131071,4327,127,19,13183,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert140 32 1396207 41538374868278621028243970633760768 [1396207,524221,131071,4327,127,19,13183,524287] (by decide +kernel)

private def cert141 : Cert := P 67108351 32 [G 44678612 64,B,P 257917441 4 [B,B,B,P 876497473 4 [G 536866808 64,P 876497473 16 [P 1275065983 24 [G 876497474 64]]]],P 178714447 8 [G 44678612 64,P 714857791 3 [G 178714448 64,B],N 2147483647 1 [G 714857792 64,P 2147483647 4 [G 1275065984 64],B,G 1753215728 64,G 1275065984 64,B,G 1476392192 64,G 738197504 64]],B,P 714857791 24 [B,G 178714448 64,B,B,B],B,B,P 108720127 16 [P 1275065983 2 [M 2550117337 81603754784 42 [0,1831,0,0,3234,1957,0,277] [P 55286443543 24 [P 262643669797 32 [B,U 55286443544 64],G 22875448832 64,B,B,B,P 55286443543 16 [P 274842779647 4 [P 11712229801471 6 [P 70368206127103 16 [B,P 93697838411767 64 [P 2305825378372911103 8 [U 93697838411768 64]]]]]],B,B,B],P 4261412863 16 [P 4537188223 24 [P 22875448831 6 [P 366007181311 12 [B]]],P 11348367193 12 [G 4537188224 64,P 22875448831 8 [G 4537188224 64]]],P 2550117337 32 [P 4537188223 24 [G 4537188223 32]],M 4261412863 136365211616 42 [0,320,0,2000,1596,30,0,1874,0] [G 4261412863 32]]],P 366215167 6 [G 257917442 64,G 178714448 64,B,B],P 257917441 16 [G 178714448 64,P 536866807 12 [G 217440254 64]]],B,B,B,B,B,B,B,P 178714447 12 [P 1125435391 2 [N 4261412863 1 [P 2130434143 16 [G 1125435392 64],G 1125435392 64,G 2130434144 64,G 2147483648 64]],G 178714447 24],B,P 714857791 24 [G 637532954 64,U 459406244 64,B,P 2147483647 8 [U 637532954 64],B,P 4261412863 2 [G 2130434144 64,P 5099621887 12 [G 2147483648 64],P 8522760703 4 [B,P 29205934591 4 [B],G 4261412864 64,P 29205934591 4 [L 8522760704 545456685056 42 [0,0,269,0,16,0,0],P 16809193838797 12 [B,B,B,B,B,B]]],G 2147483648 64],B,B,B,B,P 2147483647 6 [N 2147483647 16 [N 29205934591 1 [G 2147483648 64]],G 738196052 64,G 738197504 64],B,B],B]
private theorem valid141 : Valid 32 1015423 332306998946228968225951765070086144 [1015423,524221,131071,4327,127,19,11,13183,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert141 32 1015423 332306998946228968225951765070086144 [1015423,524221,131071,4327,127,19,11,13183,524287] (by decide +kernel)

private def cert142 : Cert := P 16777183 6 [P 33554167 8 [G 16777184 64]]
private theorem valid142 : Valid 32 1698751 166153499473114484112975882535043072 [1698751,524221,131071,4327,7933,13183,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert142 32 1698751 166153499473114484112975882535043072 [1698751,524221,131071,4327,7933,13183,524287] (by decide +kernel)

private def cert143 : Cert := P 26527951 32 [G 23065724 64,B,P 67108351 64 [B],P 67108351 12 [N 2147483647 8 [B,P 53545338367 4 [B,G 53545338367 2]]],P 44678653 32 [P 67108351 32 [G 44678654 64]],B,B,P 67108351 16 [G 26527952 64,P 167056663 8 [P 637532953 4 [U 167056664 64,P 5099621887 32 [G 2550117338 64,B,B,B,P 27164621023 4 [U 5099621888 64,B]]],L 67108352 4294934528 36 [224,0,0,758,0,0,0],N 2147483647 1 [B,B]],P 167056663 8 [L 67108352 4294934528 36 [224,0,0,0,758,0,0],N 2147483647 1 [B]],G 39845888 64]]
private theorem valid143 : Valid 32 1099057 5192296858534827628530496329220096 [1099057,524221,131071,19,11,7933,13183,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert143 32 1099057 5192296858534827628530496329220096 [1099057,524221,131071,19,11,7933,13183,524287] (by decide +kernel)

private def cert144 : Cert := M 6795007 217440224 30 [55,0,51,287,166,77,0,0,119] [G 5722112 64]
private theorem valid144 : Valid 32 4194271 83076749736557242056487941267521536 [4194271,524221,4327,127,19,11,7933,13183,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert144 32 4194271 83076749736557242056487941267521536 [4194271,524221,4327,127,19,11,7933,13183,524287] (by decide +kernel)

private def cert145 : Cert := P 5722111 4 [P 67108351 24 [L 46137212 2952781568 36 [1443,0,973,0,29,0,2002,0],P 128958847 8 [N 2147477503 1 [G 76569314 64,P 536866807 8 [P 9800872063 12 [P 9800872063 12 [P 29205934591 4 [G 9800872064 64]],B,G 2147483648 64]]],P 128958847 16 [P 536866807 8 [P 2147477503 3 [G 536866808 64],G 274608728 64]],P 274608727 6 [B,M 29205934591 934589906912 42 [0,25,282,0,0,0,0] [B,B,B]],P 128958847 16 [P 536866807 8 [P 2147477503 4 [G 536866808 64],P 2147483647 3 [G 2147477504 64,P 2147483647 24 [G 2147477504 64],P 4126683103 8 [P 4126683103 12 [P 4537188223 24 [G 4126683104 64,P 13600515840007 2 [N 56620553836801 1 [B],U 4537188224 64]],P 4537188223 24 [G 4126683104 64]],P 4126683103 32 [G 2147483648 64],G 2147483648 64]]],P 4537188223 32 [B,B,P 68718952447 2 [G 4537188224 64,B],P 68718952447 2 [G 4537188224 64]],P 4261412863 16 [B,B,P 4261412863 32 [P 4537188223 24 [G 4261412864 64]],G 2147483648 64]],G 67108352 64],P 46137211 32 [P 274608727 8 [P 274608727 8 [N 2147483647 2 [U 274608728 64]]],P 738197503 3 [N 2147483647 1 [G 92274422 64],P 738197503 3 [B]]],B,N 738197503 1 [P 2147477503 16 [B],B,B,N 2147483647 1 [U 92274422 64,N 3974068081 1 [G 2550117338 64,G 536866808 64,B,G 2147483648 64]],P 738197503 3 [B,P 3094947151 24 [B,N 55286443543 1 [P 55286443543 2 [G 55286443543 32],G 2147483648 64],P 53545338367 12 [B,B],P 3094947151 32 [P 5718867967 24 [G 3094947152 64]],G 2147483648 64]],G 67108352 64],B,P 128958847 64 [B,P 536866807 8 [P 2147477503 3 [G 536866808 64]]],P 67108351 32 [P 76569313 32 [N 2147483647 1 [G 92274422 64,P 536866807 8 [B,B],N 2147483647 2 [B]],P 536866807 8 [G 76569314 64]],P 92274421 32 [P 128958847 32 [P 153138631 32 [G 128958848 64]]],P 128958847 16 [N 2130434143 1 [P 2130434143 2 [G 128958848 64],G 128958848 64,P 536866807 8 [P 4537188223 32 [G 4126683104 64,B,P 55286443543 2 [G 4537188224 64,P 55286443543 4 [P 94489008127 32 [P 580760092543 6 [G 94489008128 64]]]]],B]],G 67108352 64]],B,B,P 67108351 32 [P 92274421 32 [P 92274421 32 [P 536866807 8 [G 92274422 64]],G 76569314 64]],B,C 0,B,P 67108351 24 [P 2147477503 12 [P 2147483647 24 [G 2147477504 64]],N 2130434143 1 [G 67108352 64]],P 1125435391 16 [P 68718952447 16 [B,B,B],G 274608728 64,B,B,B,B],C 1,P 67108351 32 [P 92274421 32 [P 128958847 32 [G 92274422 64]]],C 2,B,B],C 3,C 4,C 5,C 6,C 7,B,C 8,C 9]
private def cuts145 : List State := [(31,13393927,41538374868278621028243970633760768,[13393927,7933,11,19,4327,131071,524221,1048573]),(31,13697023,340282366920938463463374607431768211456,[13697023,13183,7933,127,4327,131071,524221,1048573]),(31,22339327,1329227995784915872903807060280344576,[22339327,13183,19,127,4327,131071,524221,1048573]),(32,2320207,41538374868278621028243970633760768,[2320207,524221,131071,4327,127,19,7933,524287]),(32,3348481,5192296858534827628530496329220096,[3348481,524221,131071,4327,19,11,7933,524287]),(32,1396207,41538374868278621028243970633760768,[1396207,524221,131071,4327,127,19,13183,524287]),(32,1015423,332306998946228968225951765070086144,[1015423,524221,131071,4327,127,19,11,13183,524287]),(32,1698751,166153499473114484112975882535043072,[1698751,524221,131071,4327,7933,13183,524287]),(32,1099057,5192296858534827628530496329220096,[1099057,524221,131071,19,11,7933,13183,524287]),(32,4194271,83076749736557242056487941267521536,[4194271,524221,4327,127,19,11,7933,13183,524287])]
private theorem valid145 : Valid 33 524287 2596148429267413814265248164610048 [524287,13183,7933,11,19,127,4327,131071,524221] := by
  refine checkTree_sound (cuts := cuts145) ?_ cert145 33 524287 2596148429267413814265248164610048 [524287,13183,7933,11,19,127,4327,131071,524221] (by decide +kernel)
  intro s hs
  simp only [cuts145, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid135
  · exact valid136
  · exact valid137
  · exact valid138
  · exact valid139
  · exact valid140
  · exact valid141
  · exact valid142
  · exact valid143
  · exact valid144

private def cert146 : Cert := M 1396207 22339312 30 [439,416,0,0,1345,0,0] [P 4007623 16 [G 1396208 64],P 4007623 16 [P 4194271 16 [P 8123383 24 [G 4194272 64]]],P 5722111 4 [P 33292033 2 [B,P 1125435391 16 [B,B,B,B],G 17584928 64],B,P 88167727 32 [N 2147483647 8 [B],P 512975863 8 [G 67108352 64],B,G 67108352 64,B,N 2147483647 8 [B,B,B],B,N 2147483647 8 [B,B]],L 4194272 268433408 30 [56,81,52,359,80,0,0],P 5722111 32 [P 17584927 12 [G 5722112 64]],B],P 5722111 4 [P 738197503 16 [B,B,B,B,B,B,B,B,B,B,P 738197503 16 [G 366215168 64],B,G 366215168 64,B,P 4126683103 2 [P 4126683103 8 [P 68718952447 2 [G 4126683104 64,B],P 68718952447 2 [G 4126683104 64]],P 4126683103 32 [G 2147483648 64],G 2147483648 64],B,B],P 35446783 2 [B,G 33292034 64,P 1125435391 16 [B,B,B,B,B],G 17584928 64,P 33292033 32 [G 17584928 64]],B,P 88167727 32 [N 2147483647 8 [B],P 512975863 8 [G 67108352 64],B,G 67108352 64,B,N 2147483647 8 [B,B,B],B,B],P 16777183 12 [G 5722112 64],M 5722111 183107552 30 [0,21,49,352,73,0,0,117] [P 16777183 12 [G 5722112 64]]]]
private theorem valid146 : Valid 34 500953 4951760157141521099596496896 [500953,131071,4327,127,11,7933,262111] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert146 34 500953 4951760157141521099596496896 [500953,131071,4327,127,11,7933,262111] (by decide +kernel)

private def cert147 : Cert := P 67108351 24 [P 159363487 6 [P 637453951 4 [G 159363488 64,B],P 714856447 32 [N 2147483647 16 [U 714856448 64],B,P 29205934591 8 [G 29205934591 64],N 2147483647 16 [U 714856448 64],B,B,B],P 536866807 8 [G 159363488 64,G 212223008 64],B,P 714856447 32 [G 637453952 64,P 4537188223 32 [B,G 4261412864 64,P 8522760703 16 [P 22696692223 12 [U 8522760704 64],P 68718952447 3 [B]]],P 4261412863 3 [G 2147483648 64],G 637532954 64,B,B,B],P 1125435391 2 [B,G 714856448 64,B]],B,B,M 212223007 13582272448 36 [310,627,0,10,195,0,0] [B,P 1275065983 32 [P 1275065983 24 [P 2147483647 16 [P 549686607871 2 [U 2147483648 64]],P 4537179697 8 [P 4537179697 64 [P 81594105727 24 [B]],G 2147483648 64]],P 2147483647 16 [G 714856448 64],B,P 4537179697 32 [B,B,P 274842779713 8 [P 2199006445567 16 [G 549686607872 64]]],G 714856448 64,P 2147483647 12 [P 2550117337 16 [P 549686607871 2 [U 2147483648 64],P 4537179697 24 [G 2550117338 64]],P 4537179697 8 [P 81594105727 16 [B,B],G 2147483648 64],U 1275065984 64,P 4537179697 6 [P 549686607871 2 [B],B,B,G 2147483648 64]]],B,G 159363488 64,B,B],B,B,P 67108351 32 [G 44678528 64],P 159363487 6 [P 637453951 4 [U 159363488 64,P 20401055743 8 [G 2550117338 64,B,B,B,P 549686607871 8 [B,B],P 20401055743 6 [B]]],L 159363487 3824723688 36 [221,0,0,0,791,157,0],P 714856447 3 [B,B]],B,P 159363487 12 [G 44678528 64,P 159363487 12 [P 714856447 3 [B],P 637453951 4 [G 159363488 64]],P 714856447 3 [U 44678528 64]],P 67108351 32 [P 159363487 16 [G 67108352 64],P 714856447 3 [G 67108352 64,N 2147483647 1 [N 4261412863 1 [P 4261412863 8 [G 2147483648 64],G 2147483648 64]]]],B,G 44678528 64]
private theorem valid147 : Valid 33 524287 5192296858534827628530496329220096 [524287,262111,13183,19,127,4327,131071,349051] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert147 33 524287 5192296858534827628530496329220096 [524287,262111,13183,19,127,4327,131071,349051] (by decide +kernel)

private def cert148 : Cert := P 3348481 6 [G 1099058 64,P 13393927 3 [L 13393927 321454248 36 [2838,2649,1621,9406,0,0],P 44678527 4 [B,B],P 33554167 8 [G 13393928 64,P 44678527 64 [P 336743863 8 [P 2147483647 16 [G 336743864 64]],B,P 714856447 3 [P 4261412863 32 [P 22875405823 3 [G 21383235872 64,P 549686607871 6 [P 7076678273023 8 [U 549686607872 64]],B],G 2147483648 64],B]]]],P 1125435391 24 [B,B,B,B,B,B,B,B,B,G 714856448 64,B,B],P 44678527 32 [P 428605663 2 [G 212223008 64,B,N 2550117337 1 [P 2147483647 12 [P 5099621887 8 [G 2147483648 64]],N 274842779647 1 [B,B,B],G 714856448 64,P 2147483647 12 [P 2550117337 16 [L 2147483648 137438953472 42 [0,0,0,3321,0,0,0]],P 5099621887 6 [B,G 5099621887 64]],G 2147483648 64],B,B],B,B,P 67108351 32 [G 44678528 64],P 212223007 4 [N 2147483647 1 [P 5099621887 32 [G 22875405823 6,B,P 55286443543 32 [G 22875405824 64,B,B]]],G 67108352 64,P 714856447 3 [B,B]],B,P 44678527 32 [P 212223007 8 [P 714856447 3 [B],U 44678528 64],P 714856447 3 [U 44678528 64]],P 67108351 32 [G 44678528 64,P 67108351 32 [N 2130434143 1 [N 4261412863 1 [P 4261412863 8 [P 4537188223 24 [G 2147483648 64],G 2147483648 64],G 2130434144 64,G 2147483648 64]]]],B,B],C 0]
private def cuts148 : List State := [(33,524287,5192296858534827628530496329220096,[524287,262111,13183,19,127,4327,131071,349051])]
private theorem valid148 : Valid 34 349051 9903520314283042199192993792 [349051,131071,4327,127,19,13183,262111] := by
  refine checkTree_sound (cuts := cuts148) ?_ cert148 34 349051 9903520314283042199192993792 [349051,131071,4327,127,19,13183,262111] (by decide +kernel)
  intro s hs
  simp only [cuts148, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid147

private def cert149 : Cert := P 13393927 4 [P 22339327 12 [P 128958847 32 [P 128958847 16 [N 2147483647 1 [P 4261412863 32 [B,B,P 53545338367 2 [G 4261412864 64]],P 2147483647 3 [P 4126683103 64 [G 4126683103 32]],G 336743864 64]],P 128958847 16 [G 92274422 64],B,B,P 2147477503 8 [B,B,B],P 231511411 8 [G 128958848 64,P 1073733343 32 [B,B],P 2147477503 16 [P 5718867967 32 [B,P 183003774847 16 [B,B,B,B],B,B,L 4261412864 272730423296 42 [0,0,1473,100,0,0,0,0],P 14816729971 8 [P 53545338367 8 [G 14816729972 64],P 91501887487 32 [B,P 549686607871 6 [G 94488534272 64],B],P 549686607871 8 [B],B],P 14816729971 8 [P 53545338367 8 [G 14816729972 64],P 91501887487 32 [B,P 549686607871 6 [G 94488534272 64],B],N 272729643007 1 [B]]],B,P 53545338367 6 [P 53545338367 32 [B,B],P 53545338367 2 [G 53545338367 32],G 2147483648 64],B,G 1429716992 64,P 2147483647 16 [P 4261412863 16 [P 4261412863 32 [P 53545338367 2 [G 4261412864 64]],G 2147483648 64],P 4261412863 32 [G 2147483648 64]],P 2147483647 24 [P 2147483647 32 [P 4261412863 32 [G 2147483648 64]],L 2147477504 137438560256 42 [0,0,2000,1410,36,0,0,0]]]]],L 22339327 714858464 36 [128,0,5768,0,0,0,3904],G 33554167 64],G 5722112 64,M 22339327 178714616 30 [0,0,0,0,72,20,0] [B,B],B,P 67108351 32 [B,G 33292034 64,B],P 22339327 12 [L 13393928 857211392 30 [3,0,30,91,0,0,49],G 42092983 8]]
private theorem valid149 : Valid 32 1048573 20769187434139310514121985316880384 [1048573,131071,127,11,7933,13183,262111,657703] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert149 32 1048573 20769187434139310514121985316880384 [1048573,131071,127,11,7933,13183,262111,657703] (by decide +kernel)

private def cert150 : Cert := P 3348481 16 [G 2320208 64,G 1698752 64,P 8123383 8 [G 4194272 64,P 9960217 12 [G 8123384 64,P 16777183 12 [G 9960218 64,P 16777183 24 [P 33554167 16 [G 16777184 64]]]]],M 5722111 45776888 30 [0,0,14,282,122,0,0,0,218] [M 8123383 259948256 36 [3568,16390,0,0,0,12742,9204,3349,1922] [G 6795008 64,G 8123383 32],M 44678611 1429715552 30 [0,0,0,0,45,10,31,0] [B,P 714857791 16 [B,B,G 178714448 64,B],P 2147477503 4 [P 2147477503 24 [G 536866808 64]],B,P 109576183 8 [P 536866807 8 [G 109576184 64]],L 39845888 2550136832 36 [0,11,1995,2969,0,0,0,0],B],P 35446783 3 [G 8123384 64,P 33554167 8 [P 35446783 64 [P 1073733343 2 [G 35446784 64]]]],P 8123383 24 [P 9960217 24 [P 13697023 32 [G 9960218 64]]],P 9960217 12 [G 8123384 64,P 17584927 12 [G 9960218 64,P 33554167 12 [P 35446783 16 [G 33554168 64,G 33554167 64],G 17584928 64]]]]]
private theorem valid150 : Valid 33 1015423 166153499473114484112975882535043072 [1015423,262111,13183,11,19,127,4327,131071,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert150 33 1015423 166153499473114484112975882535043072 [1015423,262111,13183,11,19,127,4327,131071,524287] (by decide +kernel)

private def cert151 : Cert := P 1698751 16 [P 3348481 16 [G 2320208 64,P 4194271 16 [G 3348482 64],G 1698752 64,P 4194271 16 [P 9960217 8 [P 39845887 6 [G 33554168 64,P 2147477503 4 [G 1073733343 2]]],P 9960217 12 [G 4194272 64]]],P 2320207 24 [G 1396208 64],P 5261623 8 [P 5261623 24 [G 4194272 64],G 3348482 64,P 13393927 6 [P 13393927 16 [P 16777183 16 [P 33554167 24 [G 16777184 64]]],P 16777183 12 [G 16777183 16,P 33554167 8 [G 16777184 64,B]],G 5261624 64],P 16777183 3 [L 13393927 428605664 36 [0,0,0,0,0,9620,1728,7872],B,P 33554167 8 [P 178714447 32 [P 2147483647 32 [B,B,P 4126679071 16 [G 2147483648 64],P 4261412863 8 [N 137437872127 1 [G 4261412864 64]],B,B,P 4126679071 8 [N 137437872127 1 [G 4126679072 64,G 4261412864 64]],B],G 2147483647 16,B,B,B,B,B],P 33554167 24 [P 44678611 24 [P 178714447 12 [G 44678612 64]]],P 1346975743 4 [B,B,G 1073733343 2],G 16777184 64,N 366215167 1 [P 366215167 2 [M 1429715407 45750893024 36 [0,90,29,0,0,0,0,0] [P 2063339281 32 [P 2147483647 32 [G 2063339282 64,P 4261412863 16 [G 2147483648 64]],G 1429715408 64],P 549686607871 8 [P 549686607871 2 [B],P 549686607871 8 [B,B],U 2147483648 64],P 2147483647 16 [P 4261412863 16 [P 66026856991 2 [G 2147483648 64],G 2147483648 64],G 2063339282 64,P 4261412863 16 [P 66026856991 2 [G 2147483648 64],P 8253357127 8 [P 66026856991 2 [B],U 4261412864 64,N 132053714047 1 [U 8253357128 64,B]],G 2147483648 64]],P 2147483647 16 [P 4261412863 16 [P 66026856991 2 [G 2147483648 64],G 2147483648 64],G 2063339282 64,P 4261412863 16 [P 66026856991 2 [G 2147483648 64],P 8253357127 8 [P 66026856991 2 [B],U 4261412864 64,N 132053714047 1 [U 8253357128 64,B]],G 2147483648 64]],P 2063339281 32 [G 1429715408 64]]],P 428605663 32 [B,B],G 33554168 64]],P 16777183 16 [P 67108351 6 [G 16777184 64]],G 13393928 64,P 44678611 4 [B,B,G 16777184 64,P 738197503 8 [B,G 67108352 64]],P 257917441 24 [B,B,P 1346975743 3 [G 536866808 64,P 1346975743 12 [N 2147483647 12 [U 1346975744 64]]],B,B,B],P 33292033 8 [P 42092983 16 [P 44678611 24 [G 42092984 64]],P 67108351 4 [B,P 2147483647 6 [P 2147483647 16 [G 336743864 64,B],G 67108352 64],G 42092984 64],G 16777184 64,P 33292033 12 [P 67108351 16 [G 42092984 64,P 231511411 8 [G 42092984 64]],P 67108351 12 [P 336743863 8 [G 67108352 64],P 738196051 32 [B,N 2147483647 6 [P 29633460607 12 [P 68718952447 32 [G 29633460608 64]]],B,G 428605664 64]]]]],G 4194272 64,C 0],G 1396208 64,C 1]
private def cuts151 : List State := [(32,1048573,20769187434139310514121985316880384,[1048573,131071,127,11,7933,13183,262111,657703]),(33,1015423,166153499473114484112975882535043072,[1015423,262111,13183,11,19,127,4327,131071,524287])]
private theorem valid151 : Valid 34 524287 1298074214633706907132624082305024 [524287,131071,4327,127,19,11,7933,13183,262111] := by
  refine checkTree_sound (cuts := cuts151) ?_ cert151 34 524287 1298074214633706907132624082305024 [524287,131071,4327,127,19,11,7933,13183,262111] (by decide +kernel)
  intro s hs
  simp only [cuts151, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid149
  · exact valid150

private def cert152 : Cert := P 13393927 4 [G 8123384 64,P 39845887 4 [G 16777184 64,P 7408338943 24 [B,B,B,B,B,B,B,B,M 20401055743 1305667567552 42 [0,0,0,418,0,0,58] [P 14044547244031 3 [B],U 10200467072 64,B],P 20401055743 6 [G 7408338944 64,G 10200467072 64]],P 67108351 64 [B,B],P 39845887 12 [P 79682047 12 [L 67108352 4294934528 30 [4,0,0,26,0,1,0],N 1714422271 1 [G 67108352 64]]]],P 16777183 16 [G 13393928 64,P 16777183 24 [P 67108351 12 [G 16777184 64]]],B,P 16777183 12 [N 257917441 1 [B,P 428605663 2 [B,B],P 257917441 4 [P 1073733343 2 [G 257917442 64]],G 33554168 64],P 33554167 24 [G 16777184 64],P 33554167 12 [P 39845887 16 [G 33554168 64,M 79682047 956184564 36 [0,0,0,1438,0,0,177] [G 39845888 64,P 637532953 3 [G 428605664 64,B,G 463021184 64,G 308688554 64,B]]],P 39845887 24 [G 33554168 64]]],B]
private theorem valid152 : Valid 33 1015423 20769187434139310514121985316880384 [1015423,190387,13183,19,127,8191,131071,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert152 33 1015423 20769187434139310514121985316880384 [1015423,190387,13183,19,127,8191,131071,524287] (by decide +kernel)

private def cert153 : Cert := P 4194271 8 [P 13393927 4 [P 39845887 4 [M 79682047 5099651008 36 [0,38,0,0,1671,0,54] [P 2469209713 32 [P 7408338943 8 [P 7408338943 16 [G 2469209714 64,N 118533423103 1 [G 7408338944 64,B,G 81604145114 64]],G 2469209714 64,P 7408338943 12 [G 19753677703 64,P 65148046297 32 [B,B,B],P 65148046297 32 [B,B]],P 7408338943 16 [G 2469209714 64]],P 2469209713 32 [M 2469209713 79014710816 42 [0,0,0,3228,0,0,0] [P 7408338943 16 [G 19753677703 64]],L 2147483648 137438953472 42 [0,0,0,3370,0,0,0,0]],B,B,B,P 2469209713 32 [L 2147483648 137438953472 36 [0,0,0,0,52,0,0,0]],G 2147483648 64],B,G 1714422271 16],G 67108351 64],G 4980128 64,P 13393927 16 [P 33554167 8 [P 428605663 2 [G 33554168 64]]]],P 13393927 4 [P 67108351 24 [P 128958847 8 [N 2147483647 16 [B,B],P 532610821 64 [B,B],P 2147483647 32 [N 53545338367 1 [G 2147483648 64],P 53545338367 24 [B],P 53545338367 12 [G 2147483648 64],B],M 463021183 3704169464 36 [219,183,0,222,0,0,0,0] [G 153138632 64,P 637532953 12 [G 463021184 64,G 536866808 64]]],P 463021183 4 [U 39845888 64],B,G 38284658 64,P 428605663 32 [B,M 2147483647 68719476704 36 [0,0,0,49,0,0,0] [N 33273350167 1 [G 7408338944 64,U 20401055744 64,B,G 20398575104 64,B,P 326377201663 24 [B,U 158048413298 64,B,B,G 118533423104 64,B]],G 1274910944 64,U 1275065984 64,P 33273350167 24 [B,B],M 326377201663 10444070453216 42 [0,1,15,26,0,0,4] [P 2199006445567 3 [G 532373602688 64],B,B,G 158048413298 64,B,B,B,B,B,B,B,B]],B],B,G 39845888 64],P 16777183 12 [P 159363943 32 [P 2549823103 32 [P 7408338943 8 [G 2549823104 64,P 137422045183 8 [B,G 8588877824 64,B],P 20401055743 4 [P 33273350167 12 [G 8588877824 64],P 532373602687 8 [G 14044547244031 4],G 8588877824 64,B],P 8588877823 16 [G 7408338944 64,G 33273350167 4]],P 2549823103 32 [P 7408338943 16 [G 2549823104 64]],P 8588877823 8 [P 8588877823 12 [P 137422045183 16 [B]],G 2147483648 64],B,B,B,G 2147483648 64],G 1714422271 16,B]],P 16777183 12 [G 13393928 64],B],G 3348482 64,C 0]
private def cuts153 : List State := [(33,1015423,20769187434139310514121985316880384,[1015423,190387,13183,19,127,8191,131071,524287])]
private theorem valid153 : Valid 34 524287 162259276829213363391578010288128 [524287,131071,8191,127,19,7933,13183,190387] := by
  refine checkTree_sound (cuts := cuts153) ?_ cert153 34 524287 162259276829213363391578010288128 [524287,131071,8191,127,19,7933,13183,190387] (by decide +kernel)
  intro s hs
  simp only [cuts153, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid152

private def cert154 : Cert := P 1048447 24 [G 1015424 64,P 1099057 24 [P 1396207 32 [L 1099058 70339712 24 [0,8,0,23,0,8,0]],M 1396207 44678624 30 [976,487,0,1442,0,26,464,80] [P 2096893 32 [G 2096893 32],P 2096893 32 [P 4007623 16 [G 2096894 64,P 4007623 16 [P 4194271 24 [P 67108351 3 [G 4194272 64]]]],P 4007623 16 [G 2096894 64]]],M 1099057 35169824 30 [203,474,250,1831,0,0,451,67] [P 2096893 32 [P 4007623 16 [P 4194271 16 [P 8123383 16 [P 44678611 4 [P 714857791 16 [B,N 137437872127 1 [B,N 137437872127 1 [G 137437872127 16],G 2147483648 64],B,G 178714448 64,B,B],G 8123384 64],P 22041931 12 [P 46137211 8 [G 22041932 64,G 33554168 64]]],P 8123383 24 [G 4194272 64]],P 4194271 24 [P 5722111 32 [G 4194272 64]]],P 4007623 16 [G 4007623 32]],P 4007623 16 [G 1099058 64]]]]
private theorem valid154 : Valid 35 500953 154742504910672534362390528 [500953,7933,11,127,4327,8191,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert154 35 500953 154742504910672534362390528 [500953,7933,11,127,4327,8191,131071] (by decide +kernel)

private def cert155 : Cert := P 1048447 16 [P 1099057 24 [P 2096893 32 [P 4007623 16 [G 2096894 64]],P 4007623 8 [P 4194271 16 [G 4007624 64,P 67108351 32 [N 2147205121 1 [P 512975863 8 [B],G 67108352 64],B,P 512975863 8 [G 67108352 64],B]],P 4194271 16 [G 4007624 64],P 4194271 12 [P 16777183 6 [P 33554167 8 [G 17584928 64,P 35446783 24 [P 44678527 24 [G 33554168 64],G 33554168 64]],P 33292033 6 [B,G 17584928 64,P 33292033 32 [G 17584928 64]]],P 16777183 12 [G 4194272 64],P 67108351 32 [B,N 2147483647 1 [P 512975863 8 [B],G 67108352 64],B,P 512975863 8 [G 67108352 64],B,B],P 1125435391 16 [G 714856448 64,B,B,B,B,B,B,B,B,B,B]]]],G 657704 64,P 1099057 24 [P 3348481 16 [G 1099058 64],P 2096893 32 [G 1099058 64,P 3348481 16 [P 4194271 16 [P 39845887 3 [G 4194272 64]],G 2096894 64]],P 3348481 12 [P 4194271 12 [P 5261623 24 [P 5261623 32 [P 16777183 12 [P 33554167 8 [G 16777184 64]]],P 13393927 16 [G 5261624 64]],P 13393927 4 [P 33292033 8 [G 13393928 64],P 44678527 4 [B,B],P 33554167 8 [G 13393928 64,P 714856447 6 [P 336743863 8 [P 2147477503 16 [G 336743864 64]],G 44678528 64,B,P 714856447 3 [P 4260888607 24 [P 4260888607 32 [M 8522758417 136364134672 48 [0,20481,0,0,57796,61416,0,0] [G 4260888608 64,G 8588877823 24]],P 8588877823 8 [G 4260888608 64,G 4261412864 64,N 110573414407 1 [G 22875405824 64,P 27643353601 32 [P 110573414407 12 [G 27643353602 64]],G 27643353602 64,B,B,P 877784465407 8 [N 35184094183423 1 [B],G 877784465407 24],B],N 110573414407 1 [G 22875405824 64,P 27643353601 32 [P 110573414407 12 [G 27643353602 64]],G 27643353602 64,B,B,P 272729643007 2 [P 7077548983807 4 [B],P 877784465407 24 [U 272729643008 64]]]],G 2147483648 64],P 22696692223 32 [B,B,B,B,B,P 110573414407 4 [G 27643353602 64,B],B,P 272729643007 2 [U 22696692224 64],B,B]]]],P 1346975743 16 [P 2147477503 12 [G 1346975744 64,P 2147483647 16 [P 17043546271 4 [P 17043546271 8 [G 2147483648 64],G 2147483648 64],G 2147477504 64]],B,B,B,B,B,P 2147477503 16 [G 1346975744 64],B,B]],G 3348482 64],P 4194271 16 [G 3348482 64]]]]
private theorem valid155 : Valid 35 349051 309485009821345068724781056 [349051,13183,19,127,4327,8191,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert155 35 349051 309485009821345068724781056 [349051,13183,19,127,4327,8191,131071] (by decide +kernel)

private def cert156 : Cert := M 1048573 33554336 30 [1984,0,0,1410,0,513,1825,303,448] [P 1099057 32 [M 1099057 35169824 30 [963,67,803,34,0,1831,0,451,203] [M 1698751 54360032 30 [0,225,473,21,43,14,1146,562,985] [G 1099058 64]],L 1048574 67108736 24 [0,13,5,6,30,0,0,8,4]],M 1048573 33554336 30 [344,448,0,513,1410,0,0,1984] [P 1396207 32 [P 2096893 32 [G 1396208 64]],P 2320207 24 [G 1048574 64,P 2320207 24 [G 2096894 64,P 3348481 16 [G 2320208 64,M 3348481 107151392 30 [0,388,492,601,6,0,244,0] [G 2320208 64]]]]],M 1099057 35169824 30 [963,451,1831,519,0,1416,0,0,67] [P 1396207 32 [L 1099058 70339712 24 [0,16,8,0,23,0,0,0]]]]
private theorem valid156 : Valid 35 524287 40564819207303340847894502572032 [524287,13183,7933,11,19,127,4327,8191,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert156 35 524287 40564819207303340847894502572032 [524287,13183,7933,11,19,127,4327,8191,131071] (by decide +kernel)

private def cert157 : Cert := P 1015423 8 [M 1099057 13188684 24 [0,0,0,19,0,5,25,6] [M 1396207 33508968 30 [0,448,0,513,0,1409,0,0] [P 2320207 24 [G 1396208 64],P 4194271 8 [G 2320208 64,G 3348482 64,P 5261623 16 [P 13393927 16 [G 13393927 24],P 67108351 3 [G 5261624 64,P 33554167 8 [B]]],P 13393927 4 [G 8123384 64,M 23065723 184525784 30 [53,0,0,70,0,0,0] [P 178714447 32 [P 4126679071 16 [B,B,P 4261412863 64 [P 137437872127 12 [B],P 55286443543 2 [P 137437872127 24 [G 55286443544 64]]],B,B,P 4126679071 64 [P 137437872127 12 [B],P 55286443543 2 [P 132053730271 2 [P 137437872127 12 [G 55286443544 64],G 55286443544 64],G 55286443543 64]],G 2130434144 64,B,G 2147483648 64],G 2130434143 16,B,B,B,B,B],P 33554167 24 [G 23065724 64],P 1346975743 4 [B,G 1073733343 2],N 366215167 1 [N 1346975743 1 [G 33554168 64],P 428605663 32 [B,B],G 33554168 64]],P 67108351 4 [G 8123384 64],P 44678611 4 [B,G 23065724 64,B,P 738197503 8 [B,G 67108352 64]],P 257917441 24 [B,B,P 1346975743 3 [G 536866808 64,P 1346975743 12 [N 2147483647 12 [U 1346975744 64]]],B,B],P 23065723 12 [G 13393928 64,P 67108351 4 [B,G 42092984 64],P 33292033 12 [P 42092983 32 [G 33292034 64],P 67108351 12 [P 336743863 8 [G 67108352 64],P 428605663 3 [P 536866807 8 [G 428605664 64],B]]]]]],P 3348481 16 [G 2320208 64,G 1698752 64,P 4194271 16 [P 8123383 16 [P 33554167 8 [G 8123384 64]]]],C 0],C 1,C 2,L 1015424 32493568 30 [198,446,0,1821,0,24,793,83],P 4194271 6 [G 1015424 64,P 4194271 64 [B,B],P 16777183 2 [B,B,G 4194272 64]],M 1396207 33508968 30 [344,448,513,1409,0,0,0] [P 3348481 16 [G 2320208 64]],C 3],G 657704 64,P 3348481 3 [P 4007623 8 [P 33292033 2 [P 2147483647 24 [P 17043546271 2 [G 2147483648 64],B,B,B,B,B,B],G 4194272 64,P 33292033 6 [B]],P 8123383 8 [B,P 33554167 8 [P 64121983 8 [G 33554168 64]],P 33292033 6 [B,P 67108351 6 [U 33292034 64]]],B],P 3348481 16 [P 4194271 12 [P 4194271 24 [P 8123383 24 [G 4194272 64]],G 3348482 64]],G 1048448 64,B,C 4],P 1015423 24 [P 1048573 32 [P 2096893 32 [G 1048574 64],P 1048573 32 [P 2096893 32 [P 4194271 16 [G 2096894 64]]]]],C 5,C 6,C 7]
private def cuts157 : List State := [(33,524287,2596148429267413814265248164610048,[524287,13183,7933,11,19,127,4327,131071,524221]),(34,500953,4951760157141521099596496896,[500953,131071,4327,127,11,7933,262111]),(34,349051,9903520314283042199192993792,[349051,131071,4327,127,19,13183,262111]),(34,524287,1298074214633706907132624082305024,[524287,131071,4327,127,19,11,7933,13183,262111]),(34,524287,162259276829213363391578010288128,[524287,131071,8191,127,19,7933,13183,190387]),(35,500953,154742504910672534362390528,[500953,7933,11,127,4327,8191,131071]),(35,349051,309485009821345068724781056,[349051,13183,19,127,4327,8191,131071]),(35,524287,40564819207303340847894502572032,[524287,13183,7933,11,19,127,4327,8191,131071])]
private theorem valid157 : Valid 36 131071 77371252455336267181195264 [131071,8191,4327,127,19,11,7933,13183] := by
  refine checkTree_sound (cuts := cuts157) ?_ cert157 36 131071 77371252455336267181195264 [131071,8191,4327,127,19,11,7933,13183] (by decide +kernel)
  intro s hs
  simp only [cuts157, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid145
  · exact valid146
  · exact valid148
  · exact valid151
  · exact valid153
  · exact valid154
  · exact valid155
  · exact valid156

private def cert158 : Cert := M 500953 12022872 30 [0,1936,568,3930,284,1597,1870] [P 524287 32 [G 500954 64],M 6795007 217440224 30 [0,0,51,150,166,0,0] [P 35446783 4 [P 428605663 2 [G 35446784 64],B,B,B,G 17584928 64],P 13393927 16 [G 5722112 64],G 5766464 64,B,B,B,B,B,B,B,G 5722112 64,P 13697023 12 [P 39845887 8 [P 219125593 8 [G 39845888 64]],P 738197503 6 [G 35446784 64]],B,P 35446783 64 [B,B,G 39845887 24],B,B],G 424688 64,B,P 524287 16 [P 1015423 16 [P 1015423 32 [P 1048573 32 [P 3348481 16 [G 1048574 64]]],P 1015423 24 [P 1015423 32 [P 4007623 8 [N 64121983 1 [U 4007624 64],P 16777183 3 [G 8123384 64,P 16777183 12 [P 2063339281 4 [G 2063339281 8]],B]]],P 1048573 32 [P 4007623 16 [G 1048574 64]]],G 524288 64],P 1015423 24 [G 524288 64]],M 524287 12582888 30 [0,2924,752,0,584,1944,0] [P 657703 32 [L 657703 21046496 30 [1946,3061,437,0,721,2012,0,0]],P 524287 32 [G 524222 64],P 524287 32 [P 1015423 32 [L 524288 33554432 30 [1984,471,2050,0,1825,0,0]]],P 524287 32 [P 1099057 24 [P 1099057 24 [P 1099057 24 [G 1048574 64]],G 524288 64],P 657703 32 [P 1048573 32 [G 657704 64]]]],B,C 0]
private def cuts158 : List State := [(36,131071,77371252455336267181195264,[131071,8191,4327,127,19,11,7933,13183])]
private theorem valid158 : Valid 37 13183 590295810358705651712 [13183,7933,11,19,127,4327,8191] := by
  refine checkTree_sound (cuts := cuts158) ?_ cert158 37 13183 590295810358705651712 [13183,7933,11,19,127,4327,8191] (by decide +kernel)
  intro s hs
  simp only [cuts158, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid157

private def cert159 : Cert := P 8191 24 [P 13183 32 [P 18127 24 [G 16382 64,G 13184 64]],P 13183 16 [M 18127 435048 20 [29,106,30,0,0,0] [G 13184 64,P 63463 8 [P 210943 4 [M 424687 3397496 24 [0,11,0,35,27,0,0] [P 524287 16 [P 622477 16 [P 1048573 32 [P 16777183 2 [G 1244954 64,N 632436631 1 [G 159353983 8]]]]],P 580093 32 [M 622477 19919264 24 [31,0,27,0,51,0,0] [L 580094 37126016 24 [0,1,53,0,29,0,32]]],P 622477 16 [U 424688 64,P 720763 32 [G 657704 64,G 622478 64]],C 0],B,B,P 524287 6 [G 428024 64,P 1015423 12 [P 1015423 24 [P 1099057 24 [G 1048574 64,P 8123383 8 [G 1099058 64,P 8123383 8 [G 1099058 64]]]],P 1048573 32 [G 1015424 64]],B,P 1099057 6 [G 1015424 64,P 67108351 32 [B,B,B,P 2147483647 32 [B,P 28050980863 2 [G 2147483648 64],B],B,P 128958847 16 [P 536866807 8 [G 128958848 64],N 2147483647 1 [P 4537188223 24 [B,G 2147483648 64]]],L 66572384 4260632576 36 [0,2016,0,436,0,0],P 274608727 6 [B,P 4537188223 32 [P 28050980863 32 [B,B],P 28050980863 4 [G 4537188224 64]]],B,M 128958847 2063341552 36 [0,0,933,0,164,0,0] [P 463014961 8 [G 274608728 64,P 2147483647 3 [P 2147483647 12 [G 536866808 64],G 536866808 64]],P 3478979071 32 [B,B,P 8522760703 16 [G 3478979072 64,G 4261412864 64,G 4537188224 64]]],B,B],P 3565447 6 [G 1099058 64,P 3565447 16 [P 8123383 8 [P 33548287 8 [G 8123384 64]]],N 33292033 1 [G 16777184 64,B,P 17584927 12 [P 33548287 32 [G 17584928 64]],B,P 33292033 6 [P 128958847 32 [P 1039603783 32 [B,B,B],B,N 2147483647 1 [U 114094304 64],P 2147483647 12 [B,B,B],G 114094304 64],G 16777184 64],G 17584928 64,B]],P 3565447 8 [P 3565447 16 [G 4194271 16],G 1099058 64,P 3565447 16 [P 6848383 8 [P 8123383 32 [G 6848384 64]],P 6848383 8 [P 67108351 32 [B,B,P 905622967 2 [B,B],B,N 2147477503 1 [G 67108352 64],B],P 8123383 24 [P 13589761 16 [P 33548287 12 [G 33548287 12],G 13589761 32],G 6848384 64],P 11021617 24 [G 8123384 64,G 6848384 64]]]]]],G 190388 64,M 290047 6961128 24 [4,21,0,45,106,0,29,0] [P 524287 16 [G 210944 64],M 424687 10192488 30 [0,0,1904,2558,3029,4425,0,302] [G 349052 64]]],C 1,P 131071 24 [G 63464 64],P 262111 4 [P 262111 12 [P 524287 16 [P 657703 24 [P 657703 32 [P 1048573 32 [G 657704 64]],G 524288 64]]],G 131072 64],C 2]],M 18127 435048 20 [4,12,106,30,0,0,0] [P 26161 32 [G 18128 64],P 53503 12 [P 126943 8 [G 53504 64]]]]]
private def cuts159 : List State := [(35,131071,9671406556917033397649408,[131071,16381,103,11,19,127,4327,63463]),(37,26161,9223372036854775808,[26161,7933,11,19,4327,8191]),(37,13183,590295810358705651712,[13183,7933,11,19,127,4327,8191])]
private theorem valid159 : Valid 41 3967 35184372088832 [3967,103,11,19,127,541] := by
  refine checkTree_sound (cuts := cuts159) ?_ cert159 41 3967 35184372088832 [3967,103,11,19,127,541] (by decide +kernel)
  intro s hs
  simp only [cuts159, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid132
  · exact valid134
  · exact valid158

private def cert160 : Cert := P 4194271 2 [P 4194271 12 [P 14264881 8 [G 4194272 64,P 14264881 12 [P 54001663 4 [G 33554168 64,P 1825904767 8 [G 33554168 64]]],P 33292033 4 [B,B]],P 4194271 32 [P 54001663 4 [G 33554167 8]],G 3396488 64],B,G 3396488 64,N 33292033 1 [P 33292033 4 [B],B,B,G 4194272 64],B,P 6749383 8 [P 8123383 16 [P 8123383 32 [P 33554167 12 [G 8123384 64]],G 6749384 64,P 54001663 4 [G 8123384 64,P 53995063 8 [P 67108351 6 [G 53995064 64]],P 54001663 4 [G 33554168 64,B,B]]],P 6749383 32 [P 8123383 32 [G 6749384 64]],P 33292033 32 [B,B,B,P 67108351 12 [G 33292034 64],B,P 228238111 32 [B,P 2063339281 24 [B,G 2147483647 8,G 462985442 64],B,P 536866807 8 [G 536866807 32,P 2063339281 6 [P 2063339281 12 [P 4260888607 8 [P 8588877823 12 [G 8588877823 16],G 4260888607 32]],G 536866808 64],G 462985442 64]]],G 4194272 64],G 2215904 64,B,P 33292033 24 [P 54001663 16 [G 33292034 64],B,P 33292033 24 [P 128958847 8 [G 33292034 64,G 67108352 64]],B,B,B,B,P 128958847 32 [M 281419807 3377037684 36 [0,0,407,0,0,0,0] [P 2147483647 3 [P 3703883527 8 [G 2147483648 64]],B],P 7407767071 24 [B,B,P 14021531527 8 [P 33273350167 12 [G 14815534142 64],L 9076342784 580885938176 42 [0,0,597,10,0,0,0]]],M 281419807 3377037684 36 [216,0,407,0,0,0,0] [P 536866807 12 [P 2147483647 12 [G 536866808 64]]],B],B,B]]
private theorem valid160 : Valid 36 131071 154742504910672534362390528 [131071,8191,127,103,3343,7933,69247] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert160 36 131071 154742504910672534362390528 [131071,8191,127,103,3343,7933,69247] (by decide +kernel)

private def cert161 : Cert := P 688657 4 [P 1048447 12 [B,P 3396487 8 [P 4431871 12 [P 912961303 3 [G 4431872 64]],P 4431871 12 [P 16777183 6 [P 567278533 8 [B,B],P 141819871 2 [G 141819871 6]],P 16777183 12 [G 4431872 64],B]]],P 6749383 16 [P 54001663 16 [B],B,B,B,B],B,P 688657 24 [P 3396487 8 [G 688658 64,P 14153641 2 [B,G 4431872 64,P 16777183 12 [G 4431872 64],B]],P 3396487 8 [G 1048574 64,P 4431871 8 [P 2147477503 8 [G 141819871 32]]]],P 1048447 32 [G 688658 64],P 6749383 32 [P 6749383 32 [P 33554167 8 [G 6749384 64]],B,B,B,G 4431872 64,P 6749383 32 [P 54001663 4 [G 53995063 8],P 33554167 8 [P 53995063 8 [G 33554168 64],P 2147483647 6 [P 2147483647 4 [B],G 209174048 64,B,B,B]]],B,B,B]]
private theorem valid161 : Valid 37 63463 73786976294838206464 [63463,3343,103,127,541,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert161 37 63463 73786976294838206464 [63463,3343,103,127,541,8191] (by decide +kernel)

private def cert162 : Cert := P 524287 16 [P 524287 24 [P 1015423 16 [P 1015423 32 [P 1048573 32 [P 3396487 16 [G 1048574 64]]],G 524288 64]],P 688657 12 [P 1015423 16 [P 1015423 32 [P 4194271 8 [G 1015424 64],P 4194271 8 [N 54001663 1 [G 4194272 64],P 8123383 8 [P 16777183 12 [G 8123384 64],B],P 67108351 12 [B,B,G 16777184 64,B]]],G 688658 64,P 1048573 32 [P 4194271 8 [P 4194271 12 [P 67108351 16 [B,P 281421823 32 [B]]],G 1048574 64],P 4194271 12 [G 1048574 64]]],P 1048447 12 [G 1015424 64,P 4194271 32 [B,B,B],P 4194271 8 [G 1048574 64,P 4194271 12 [G 2096894 64,N 67108351 1 [G 4194272 64,P 67108351 24 [B]]],P 4194271 12 [P 8123383 8 [P 16777183 64 [N 281421823 1 [P 2147483647 16 [B,U 918743318 64,P 68718952447 8 [P 68718952447 4 [P 1099503239167 8 [G 9221630296063 24]],B]],G 67108352 64],B],B,P 16777183 12 [G 8123384 64]],P 8123383 8 [G 4194272 64]]]],P 1015423 32 [P 1048447 32 [G 1015424 64]]],P 524287 24 [P 688657 32 [G 524288 64]]]
private theorem valid162 : Valid 37 131071 1208925819614629174706176 [131071,7933,3343,103,127,541,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert162 37 131071 1208925819614629174706176 [131071,7933,3343,103,127,541,8191] (by decide +kernel)

private def cert163 : Cert := P 69247 6 [P 69247 12 [P 126943 12 [P 131071 24 [G 126944 64,P 524287 8 [G 138494 64,P 524287 12 [N 6697087 1 [G 1674272 64,P 16777183 32 [B,G 16248704 64,P 16777183 24 [P 33548287 24 [G 16777184 64]],B]],P 4194271 2 [G 2215904 64,B,P 4194271 24 [G 2215904 64],B]],P 524287 16 [P 4194271 2 [G 2031104 64,G 1674272 64,P 16777183 2 [B,P 16777183 12 [P 33548287 12 [G 16777184 64]],G 6697088 64,P 519962623 8 [B,B,G 519962623 8,B,B],P 33548287 32 [P 67108351 12 [P 2147483647 6 [B,B,B],P 2147483647 12 [P 2147483647 16 [B],G 67108352 64],G 67108351 24],P 67108351 24 [G 33548288 64],B,B,P 67108351 16 [P 2147483647 12 [P 2147483647 12 [B],G 67108352 64],G 33548288 64]]]]]]],P 138493 32 [P 138493 32 [P 524287 16 [G 138494 64]],G 131072 64]]],P 69247 24 [G 52322 64],P 126943 6 [P 131071 32 [G 126944 64],P 524287 24 [P 2031103 4 [G 524288 64],B,P 3348481 2 [B,L 524288 33554432 36 [126976,0,0,32853,26915,0,4362],B],P 2031103 4 [B,P 2031103 16 [L 1048574 67108736 30 [0,480,0,1025,452,577,0,32]]]]]]
private theorem valid163 : Valid 39 8191 4611686018427387904 [8191,3343,103,127,541,3967] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert163 39 8191 4611686018427387904 [8191,3343,103,127,541,3967] (by decide +kernel)

private def cert164 : Cert := P 13183 16 [P 62983 8 [G 13184 64,P 210943 2 [B,B,P 210943 16 [P 262111 32 [G 210944 64]],G 131072 64]],P 26161 16 [P 63487 16 [P 63487 24 [P 131071 24 [G 63488 64]]],P 63487 12 [P 253951 4 [P 524287 6 [G 131072 64],G 131072 64]]]]
private theorem valid164 : Valid 40 4327 35184372088832 [4327,127,31,103,3343] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert164 40 4327 35184372088832 [4327,127,31,103,3343] (by decide +kernel)

private def cert165 : Cert := P 3967 12 [P 11923 4 [P 11923 32 [P 34687 12 [G 16382 64,P 95383 8 [G 16382 64]]],P 34687 6 [P 524287 12 [B,G 131072 64,B],P 262111 32 [B,B,G 131072 64]],P 16381 32 [G 11924 64]],G 3344 64]
private theorem valid165 : Valid 42 823 1099511627776 [823,127,31,19,11,271] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert165 42 823 1099511627776 [823,127,31,19,11,271] (by decide +kernel)

private def cert166 : Cert := P 2523963391 6 [P 2523963391 24 [G 2147483648 64],P 2523963391 24 [G 2147483648 64],P 2523963391 32 [P 3657942823 32 [G 2523963392 64]],P 3657942823 12 [P 133143444991 6 [P 66571722487 8 [U 16642930622 64,P 2199006445567 4 [G 66571722488 64,B]],G 10095853568 64,B,B],G 2523963392 64,P 8321465311 16 [P 8321465311 16 [N 133143444991 1 [P 66571722487 8 [G 468216681343 2]]],G 3657942824 64]],P 2952249343 16 [P 8321465311 8 [G 2523963392 64,P 10095853567 12 [P 133143444991 16 [B],P 16642930621 32 [G 10095853568 64]]],G 2523963392 64,P 8321465311 16 [P 8321465311 16 [G 2952249344 64],G 2952249344 64]],P 8321465311 4 [P 55287578623 24 [P 55287578623 8 [G 16642930622 64,N 468302429383 1 [N 2199006445567 1 [G 2199006445567 24],G 66571722488 64,B]],G 10095853568 64,B,B],G 2952249344 64,P 133143444991 12 [B,B,B,B],B,P 8321465311 16 [N 133143444991 1 [P 66571722487 8 [P 468302429383 2 [G 377887915904 64]]]],P 11442014803 12 [P 16642930621 32 [G 10095853568 64],G 10095853568 64,P 55287578623 32 [B,B,B],N 133143444991 1 [G 133143444991 64,P 468302429383 32 [B,B,B,P 1769526525127 12 [G 468302429384 64]]]]],P 8321465311 4 [G 6251598188 64,P 36366344191 32 [P 145465376767 32 [P 646016317567 6 [U 145465376768 64],B,P 6856887416263 6 [B],P 70368206127103 12 [B],B],P 133143444991 4 [G 36366344192 64,G 55287578624 64],B,B,B],G 3657942824 64,P 10095853567 16 [G 8321465312 64],P 133143444991 32 [B,B,B,B],B,B,B,B,P 8321465311 16 [P 55287578623 6 [P 55287578623 8 [G 16642930622 64]],P 133143444991 16 [B],N 133143444991 1 [G 11442014804 64,P 160949484211 3 [G 66571722488 64,B]]],P 11442014803 12 [M 16642930621 532573779872 42 [512,0,0,209,0,0,125,0,0] [P 36366344191 16 [L 16642930622 1065147559808 42 [0,0,0,225,0,0,0,0,0]]],L 10095853568 646134628352 42 [0,0,0,215,0,0,0,742,0],B,P 55287578623 6 [G 10095853568 64,P 66571722487 8 [N 646016317567 1 [U 51213092347903 1],B,G 55287578624 64]],P 133143444991 32 [B,B],P 55527194623 64 [P 70368206127103 12 [B,G 70368206127103 6],B,B]]],L 2147483648 137438953472 42 [0,113,1215,2851,0,0,0,3421,993]]
private theorem valid166 : Valid 32 260045791 85070591730234615865843651857942052864 [260045791,308101,11,103,271,16381,524287,67108351] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert166 32 260045791 85070591730234615865843651857942052864 [260045791,308101,11,103,271,16381,524287,67108351] (by decide +kernel)

private def cert167 : Cert := P 260045791 32 [N 2952249343 1 [G 2080366304 64,B,G 1476392192 64,B,G 1257648128 64,P 2080366303 24 [G 1476392192 64],P 2080366303 16 [P 2147483647 32 [G 2080366304 64],P 2147483647 32 [G 2080366304 64],P 2147483647 16 [P 2523963391 32 [G 2147483648 64]]],G 1188036608 64,M 4294148101 12882444303 36 [0,11,0,0,0,0,0] [G 3657942824 64,P 33285860863 24 [B,G 33285860863 8,B],B,P 4294148101 24 [G 3657942824 64,P 27648641023 4 [G 4546590848 64,G 4294148102 64,G 3657942824 64]],P 4294148101 32 [G 3657942824 64]],P 2080366303 16 [P 2147483647 24 [G 2080366304 64]],B,G 2523963392 64,G 2147483648 64],B,G 216903104 64,B,P 1257648127 3 [M 1188036607 28512878568 36 [0,0,50,106,23,0,0,0] [P 2147483647 16 [P 2523963391 16 [G 2147483648 64]],P 2147483647 24 [G 1476392192 64],P 2523963391 12 [P 2523963391 32 [G 2147483648 64],P 2523963391 24 [G 2147483648 64],P 2523963391 16 [G 2147483648 64],G 2147483648 64]],B,B,G 914653184 64,M 1188036607 28512878568 36 [0,0,50,106,0,0,0,0] [G 738197504 64],G 1188036608 64,P 3657942823 3 [B,P 266286891007 3 [U 2147483648 64],P 55287578623 16 [B],M 55287578623 1769202515936 42 [0,0,150,9,0,29,0] [B,G 36366344192 64,B,P 7078051983487 3 [B],B,B],G 2147483648 64],G 738197504 64,C 0],B,P 568328191 8 [P 2147483647 6 [P 2523963391 12 [G 2147483648 64]]],B,P 568328191 12 [P 568328191 24 [P 2147483647 6 [P 4294148101 8 [G 2147483648 64]]],P 738197503 16 [G 568328192 64]],P 2523963391 16 [P 2523963391 32 [G 2147483648 64],P 5721007423 6 [P 5721007423 24 [G 2952249344 64,G 4294148102 64],G 4294148102 64,G 2952249344 64,P 10095853567 8 [P 137412739231 2 [G 10095853568 64],P 68718952447 32 [B],P 266286891007 32 [P 1064952529687 4 [G 2584518794911 6],B,B,B,P 1064952529687 64 [P 4260590256127 8 [G 1065147564032 64],B]]],B,P 5721007423 24 [G 2952249344 64,P 10095853567 24 [G 5721007424 64],P 68718952447 2 [G 5721007424 64,N 266286891007 1 [G 137412739232 64,G 152068683008 64,B],B]]],B,P 4294148101 8 [G 2523963392 64,P 4294148101 32 [P 4546590847 32 [G 4294148102 64]]],B,B,B,L 2147483648 137438953472 36 [0,5,53,30,44,1,0,0,0]],B,B]
private def cuts167 : List State := [(32,260045791,85070591730234615865843651857942052864,[260045791,308101,11,103,271,16381,524287,67108351])]
private theorem valid167 : Valid 34 8126431 5192296858534827628530496329220096 [8126431,308101,131071,11,103,271,16381,524287] := by
  refine checkTree_sound (cuts := cuts167) ?_ cert167 34 8126431 5192296858534827628530496329220096 [8126431,308101,131071,11,103,271,16381,524287] (by decide +kernel)
  intro s hs
  simp only [cuts167, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid166

private def cert168 : Cert := P 54001663 16 [P 67108351 16 [P 2147483647 8 [P 2147483647 24 [B,B],P 2147483647 16 [B],G 67108352 64],P 148504567 8 [P 17618104033 32 [P 36366344191 16 [G 17618104034 64],B,P 646016317567 6 [B],P 137412739231 32 [B,B,B],B,P 68718952447 8 [G 68718952447 8],B,B,B,B,B],P 4546590847 24 [G 2523963392 64,B,B,P 4546590847 32 [P 33285865471 4 [G 4546590848 64]],B,P 10061184481 12 [P 33285865471 4 [G 10095853568 64,B,P 33285865471 64 [P 5169077026303 6 [B]]],G 4546590848 64,P 33285865471 4 [G 33285865471 8,G 10061184482 64]]],P 536866807 8 [P 568328191 16 [P 2147483647 8 [P 2147483647 12 [P 2523963391 12 [G 2147483648 64]],G 568328192 64],G 536866808 64]]],G 54001664 64,P 67108351 24 [P 216903103 12 [G 216903103 16]],P 74238691 24 [P 216903103 8 [P 914653183 4 [P 738196051 32 [G 568328192 64],G 568328192 64,P 914653183 12 [U 568328192 64,N 2147483647 12 [U 914653184 64,N 26784719047 1 [G 2147483648 64]]],G 738196052 64,G 738197504 64],P 738196051 64 [P 2147483647 16 [G 738196052 64,G 738197504 64],P 4546590847 32 [B,G 2147483648 64],B]],P 216903103 12 [P 536866807 8 [G 216903104 64]],P 216903103 16 [G 74238692 64]]],B,P 54001663 32 [P 67108351 24 [G 54001664 64]],C 0,B,G 33548288 64,P 67108351 16 [G 33548288 64,P 67108351 24 [P 2147483647 12 [G 67108352 64]]],P 67108351 16 [G 33548288 64,P 67108351 24 [P 148504567 12 [P 536866807 8 [P 568328191 16 [P 2147483647 8 [P 2147483647 12 [P 2523963391 12 [P 10095853567 12 [U 2523963392 64]]],G 568328192 64],G 536866808 64]]]]],B,P 315495391 2 [P 315495391 12 [P 536866807 12 [G 315495392 64],P 536866807 8 [G 315495392 64]],B,G 74238692 64,B,G 108003122 64,P 315495391 8 [P 738197503 4 [P 738197503 32 [G 568328192 64],P 738197503 24 [G 568328192 64,P 1476392191 16 [G 738197504 64,P 2147483647 16 [G 1476392192 64,N 33285865471 1 [G 2147483648 64]]]],G 568328192 64]],P 914653183 2 [N 2147483647 3 [P 5904498511 32 [G 4546590848 64,B,B,P 25006249663 4 [P 33285865471 8 [B],P 47235988087 8 [G 33285865472 64]]],G 738197504 64,P 2147483647 16 [P 20191705087 2 [G 2147483648 64]]],G 568328192 64,B,G 738197504 64,B,G 315495392 64],P 914653183 2 [P 2952249343 2 [B,P 4294148101 8 [G 2147483648 64],M 2952249343 35426992116 36 [0,0,39,0,0,3,0] [B,P 4294148101 32 [G 2952249344 64]],G 2147483648 64],B,B,G 568328192 64,B,G 738197504 64,B,G 315495392 64],B]]
private def cuts168 : List State := [(34,8126431,5192296858534827628530496329220096,[8126431,308101,131071,11,103,271,16381,524287])]
private theorem valid168 : Valid 35 524287 162259276829213363391578010288128 [524287,253951,16381,271,103,11,131071,308101] := by
  refine checkTree_sound (cuts := cuts168) ?_ cert168 35 524287 162259276829213363391578010288128 [524287,253951,16381,271,103,11,131071,308101] (by decide +kernel)
  intro s hs
  simp only [cuts168, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid167

private def cert169 : Cert := P 4194271 4 [P 9859231 4 [G 8126432 64,P 9859231 24 [P 16252861 32 [P 33554167 16 [G 16252862 64]]]],P 67108351 24 [B,P 67108351 24 [P 216903103 12 [P 536866807 8 [G 216903104 64]]],P 2147483647 8 [G 67108352 64,P 2147483647 32 [B]],P 148504567 8 [P 536866807 8 [P 568328191 16 [P 2147483647 8 [P 2523963391 12 [P 10095853567 32 [G 266286399487 8,B],G 2147483648 64],P 2523963391 12 [G 2147483648 64]],P 2147483647 12 [G 568328192 64]]],B],G 54001664 64,B,B,B],C 0]
private def cuts169 : List State := [(35,524287,162259276829213363391578010288128,[524287,253951,16381,271,103,11,131071,308101])]
private theorem valid169 : Valid 36 308101 309485009821345068724781056 [308101,131071,11,103,271,16381,253951] := by
  refine checkTree_sound (cuts := cuts169) ?_ cert169 36 308101 309485009821345068724781056 [308101,131071,11,103,271,16381,253951] (by decide +kernel)
  intro s hs
  simp only [cuts169, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid168

private def cert170 : Cert := P 4194271 4 [P 33548287 32 [P 66572383 24 [P 568328191 3 [G 33548288 64],G 33548288 64],P 2147483647 24 [G 2064113474 64,B,B,B,B,B,B,B,P 4294148101 8 [B,P 4294148101 24 [P 68718952447 2 [B]],G 4261412864 64,M 5047943167 121150636008 36 [0,0,1,25,0,0,0,0] [P 9429991807 24 [G 5047943168 64],P 68718952447 3 [G 4294148102 64]]],P 4261412863 8 [M 4294148101 103059554424 36 [0,29,1,0,0,0] [P 36366344191 3 [G 4294148102 64,U 4546590848 64]],M 4546590847 109118180328 42 [0,338,1774,772,81,0,0,0] [G 4294148102 64,M 4546590847 145490907104 36 [0,0,0,0,29,2,0,0] [G 4294148102 64]]],B],G 33292034 64,B],B,B,B]
private theorem valid170 : Valid 36 290047 39614081257132168796771975168 [290047,131071,127,271,1213,16381,253951] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert170 36 290047 39614081257132168796771975168 [290047,131071,127,271,1213,16381,253951] (by decide +kernel)

private def cert171 : Cert := P 720763 16 [P 4194271 6 [G 720764 64,P 4194271 8 [M 13663231 54652924 30 [0,0,0,0,78,0,0,0,25] [P 33554167 8 [G 33548288 64,P 33554167 24 [P 54001663 32 [P 57855241 32 [L 54001664 3456106496 30 [0,37,0,31,0,1,2]],P 54001663 32 [P 57855241 32 [P 129006853 24 [P 129006853 24 [P 1073733343 6 [G 129006854 64]]]]]],G 33548288 64],P 33554167 24 [P 33554167 32 [P 56719213 32 [G 33554168 64]],G 33548288 64],G 19650752 64,P 33554167 32 [G 33548288 64],P 63968767 6 [G 54001664 64,P 635961343 3 [P 1073733343 32 [B,B,P 2147477503 16 [N 2147483647 24 [U 2147477504 64]]],G 63968768 64,G 54001664 64],P 635961343 3 [G 63968768 64,G 54001664 64]],G 18563072 64,P 54001663 64 [P 568328191 3 [B,G 67716938 64,N 2147477503 1 [G 568328192 64],N 2929720831 1 [G 2147477504 64,P 2147477503 16 [P 2147483647 16 [G 2147477504 64]],G 635961344 64,G 2147483648 64]],P 568328191 3 [G 67716938 64,P 1073733343 3 [G 568328192 64],N 2929720831 1 [G 2147477504 64,P 2147477503 16 [G 1073733344 64,P 2147483647 16 [G 2147477504 64,P 2929720831 16 [P 2929720831 32 [G 2147483648 64],G 2147483648 64]]],P 2147477503 16 [G 1073733344 64],G 1073733344 64,G 2147483648 64]]]],G 6057392 64,G 5722112 64],P 148477177 32 [G 129006854 64,P 2147483647 16 [B,B,B,N 2147483647 16 [P 266286399487 3 [U 2147483648 64]],U 914653184 64,N 2147483647 16 [N 38010157567 1 [P 107138668543 32 [P 532571783173 4 [G 266286399488 64]]]],B,B],P 333982567 12 [P 635961343 8 [P 2147483647 32 [P 55297597951 24 [G 25001826944 64,B,B,B],N 36372726241 1 [G 25001826944 64,B],P 55297597951 12 [B,B]],G 333982568 64,G 568328192 64,P 635961343 32 [G 568328192 64]],P 2166941983 2 [B,P 2166941983 12 [G 2147483648 64],G 2147483648 64],P 568328191 16 [G 333982568 64,G 536866808 64],P 568328191 12 [N 2147483647 4 [N 2147483647 12 [N 325611587071 1 [B,U 2147483648 64],P 80474629933 8 [U 2147483648 64]],U 635961344 64,N 2147483647 16 [P 2199006445567 4 [U 2147483648 64]]],G 536866808 64]],B,B,P 2147483647 2 [G 129006854 64],P 568328191 6 [G 129006854 64,P 2147483647 24 [P 2929180831 8 [B,G 2147483648 64],B,P 2929180831 12 [G 2147483648 64]]],P 333982567 16 [G 129006854 64],P 333982567 8 [P 635961343 12 [G 568328192 64],P 25001826943 12 [B,N 172345524223 1 [B,G 36372726242 64],B,G 5343721088 64,B,G 5047943168 64,G 4261412864 64,B,B,B]],B,B]]],C 0,C 1,M 1048573 33554336 30 [1984,448,0,247,0,0,0,0,200] [P 4194271 8 [G 4194271 16]]]
private def cuts171 : List State := [(36,308101,309485009821345068724781056,[308101,131071,11,103,271,16381,253951]),(36,290047,39614081257132168796771975168,[290047,131071,127,271,1213,16381,253951])]
private theorem valid171 : Valid 37 253951 154742504910672534362390528 [253951,16381,1213,271,103,11,127,131071] := by
  refine checkTree_sound (cuts := cuts171) ?_ cert171 37 253951 154742504910672534362390528 [253951,16381,1213,271,103,11,127,131071] (by decide +kernel)
  intro s hs
  simp only [cuts171, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid169
  · exact valid170

private def cert172 : Cert := P 4194271 8 [P 4194271 16 [M 7746217 92954604 30 [0,18,0,218,16,0,41,0] [P 33548287 8 [G 16249952 64,G 30984872 64,P 66572383 6 [G 33548288 64,G 33554168 64],P 314410177 16 [P 1714552831 16 [P 2147483647 12 [G 2147477504 64],B,P 4261412863 4 [P 4261412863 32 [G 2147483648 64],G 2147483648 64],B],G 66572384 64,N 2147477503 1 [B],P 3125786623 32 [B,P 4261412863 32 [G 3125786624 64,P 5030562847 24 [P 50012585983 4 [G 5030562848 64],N 110575153951 1 [G 110575153951 32]]],P 3429105661 32 [N 137437872127 1 [G 3429105662 64],P 50012585983 2 [N 137437872127 1 [B],G 3429105662 64,P 70368542818303 2 [B,B,B,U 137437872128 64]],P 50012585983 2 [N 137437872127 1 [B],G 3429105662 64]],B,N 50012585983 1 [N 137437872127 1 [B],G 4261412864 64,P 137437872127 16 [B,G 50012585984 64,B,B],P 137437872127 16 [B,G 50012585984 64,B]],B,B,P 4261412863 32 [G 3125786624 64]],P 3125786623 32 [P 17042530303 4 [G 5030562848 64,P 17042530303 8 [G 55287578623 64],P 8796067856383 12 [B,B,G 8796067856383 8,B,B],P 50012585983 4 [U 5030562848 64],P 55287578623 2 [G 17042530304 64,B,B,G 50012585984 64,B,B],P 50012585983 32 [G 17042530304 64,B,B,B]],P 4261412863 32 [G 3125786624 64,P 8522758417 16 [G 5030562848 64,P 50012585983 4 [U 5030562848 64],P 17042530303 8 [G 8522758418 64,G 55287578623 64]]],B,B,P 3429105661 32 [P 8796067856383 4 [U 3429105662 64],P 50012585983 2 [P 70368542818303 8 [B],G 3429105662 64,P 51203510687743 2 [B,U 70368542818303 1,B]],P 50012585983 2 [P 8796067856383 4 [B],G 3429105662 64]],B,P 8522758417 6 [P 17042530303 8 [U 8522758418 64,B],G 4261412864 64,P 50012585983 32 [B,P 70368542818303 8 [B],B,B,B],B,P 50012585983 32 [B,P 8796067856383 4 [B],B,B]],B,B,P 4261412863 32 [G 3125786624 64]]],P 66572383 6 [G 52314104 64,P 52314103 32 [P 635961343 3 [N 3125786623 1 [G 2147477504 64,G 635961344 64,G 1073733344 64,G 2147483648 64]]],P 66572383 32 [P 635961343 4 [G 66572384 64]]],G 32251904 64],G 6539264 64,G 4813184 64]],G 1526264 64]
private theorem valid172 : Valid 36 524287 633825300114114700748351602688 [524287,131071,127,31,103,1213,16381,190783] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert172 36 524287 633825300114114700748351602688 [524287,131071,127,31,103,1213,16381,190783] (by decide +kernel)

private def cert173 : Cert := P 1526263 8 [P 4194271 64 [P 33292033 4 [P 428559721 24 [B,P 126913561087 2 [B,N 137437872127 1 [G 126913561088 64]],B,B]],P 314410177 32 [B,B,B,B,P 4294148101 24 [B,G 3125786624 64,P 5030562847 24 [P 9780357247 16 [P 137412739231 2 [G 9780357248 64]],P 9780357247 24 [G 5030562848 64]]],B,B,B],B],M 6539263 209256416 30 [207,22,308,29,54,0] [P 9859231 24 [P 33548287 12 [G 9859232 64]],B,P 54001663 32 [P 314410177 3 [G 67108352 64,N 2147483647 1 [B]],P 67108351 24 [G 54001664 64],B,B,B,B],B],P 4194271 6 [G 1526264 64,B],B,P 67108351 32 [P 428559721 4 [P 628820767 6 [B],B,N 2147483647 1 [B,B],P 635961343 64 [B,B],B,P 628820767 6 [P 635961343 32 [G 628820768 64],P 635961343 32 [G 536866808 64]]],B,B,P 628820767 3 [B,U 63968768 64,N 2147483647 1 [G 635961344 64]],B,B,G 66572384 64,P 67108351 32 [N 2147483647 1 [G 67108352 64]],P 635961343 4 [P 635961343 6 [P 635961343 6 [G 536866808 64]],G 67108352 64],P 628820767 3 [N 2147483647 1 [B],P 635961343 64 [B],P 628820767 6 [G 536866808 64]],B,B],C 0]
private def cuts173 : List State := [(36,524287,633825300114114700748351602688,[524287,131071,127,31,103,1213,16381,190783])]
private theorem valid173 : Valid 37 190783 1208925819614629174706176 [190783,16381,1213,103,31,127,131071] := by
  refine checkTree_sound (cuts := cuts173) ?_ cert173 37 190783 1208925819614629174706176 [190783,16381,1213,103,31,127,131071] (by decide +kernel)
  intro s hs
  simp only [cuts173, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid172

private def cert174 : Cert := P 1654531 16 [P 4194271 16 [G 1654532 64],P 4813183 8 [G 4194272 64,M 17205247 550567904 30 [0,57,0,117,0,0,0,0] [N 333982567 1 [G 16252802 64],P 635961343 32 [B,G 333982568 64,P 25001826943 6 [B,P 25001826943 4 [G 2147483648 64],B,G 2147483648 64],B,B,B,P 2147477503 16 [G 635961344 64],B,P 2147477503 6 [P 137437872127 2 [N 137437872127 1 [G 137437872127 24],G 2147483648 64],P 2929180831 12 [P 4261412863 64 [N 137437872127 1 [B,B,B],N 137437872127 1 [G 5858361662 64],N 137437872127 1 [B,B]],P 2929180831 32 [G 2147483648 64],G 2147483648 64],P 2147483647 16 [P 2929180831 32 [G 2147483648 64]]]],P 568328191 8 [P 568328191 4 [B],P 568328191 32 [B],G 67108352 64]]]]
private theorem valid174 : Valid 36 524287 20282409603651670423947251286016 [524287,131071,127,31,11,271,1213,16381,210943] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert174 36 524287 20282409603651670423947251286016 [524287,131071,127,31,11,271,1213,16381,210943] (by decide +kernel)

private def cert175 : Cert := M 720763 11532208 30 [0,0,0,0,2607,73,0,326] [P 5722111 3 [P 5722111 24 [M 6057391 193836512 30 [53,0,321,0,53,0,0] [G 5722112 64]],G 4194272 64,B,B],P 5586943 3 [G 4194272 64,B,B,B],P 4194271 4 [B],M 9281491 297007712 30 [59,50,0,217,0,0,57,0] [P 13663231 32 [G 9281492 64],B,P 32505727 8 [G 32505727 16,P 32505727 24 [P 33548287 32 [G 32505728 64]],G 13663232 64,P 33554167 8 [P 33554167 32 [G 33548288 64],P 260045791 2 [G 65011448 64,B,P 81402409141 3 [B,B,B,B,G 81402409141 24],P 137437872127 2 [B,B,B,B,G 137437872127 16]],G 33548288 64],P 33554167 8 [P 33554167 32 [G 33548288 64],P 260045791 32 [N 2929720831 1 [G 2080366304 64,P 2080366303 16 [P 2929720831 12 [P 2929720831 32 [G 2147483648 64],G 2147483648 64]],G 635961344 64,G 2147483648 64],B,B,B],G 33548288 64],M 33554167 402650004 30 [28,21,47,0,0,0,0,59] [P 37125967 24 [L 33554168 2147466752 36 [64,1936,3573,177,152,0,0,0],P 37125967 32 [L 33554168 2147466752 36 [64,0,0,152,177,3573,0,0]]],P 65011447 12 [P 65011447 24 [P 66572383 32 [G 65011448 64],P 65011447 32 [P 260045791 8 [P 260045791 12 [P 1073733343 6 [P 3702735391 4 [P 3702735391 16 [P 4261412863 32 [P 8321465311 24 [G 4261412864 64]]],G 2147483648 64]],B],G 65011448 64],P 115710481 32 [G 65011448 64]],P 66572383 32 [G 65011448 64,P 115710481 32 [P 115710481 32 [P 1073733343 3 [G 1073733343 6]],P 260045791 16 [G 115710482 64]]]],G 33554168 64,P 65011447 32 [G 33554168 64],P 66572383 12 [N 1851367807 1 [G 1073733343 32],P 1073733343 2 [G 66572384 64],P 2147483647 12 [N 2147483647 1 [G 2147483647 3,B],P 8522758417 32 [B,B,U 4261412864 64,B,B],U 66572384 64,P 137437872127 3 [G 4261412864 64,B,B,B]]]],P 65011447 12 [G 33554168 64,P 65011447 32 [G 33554168 64],P 66572383 12 [P 568328191 3 [P 4261412863 32 [P 35236202647 24 [B,B],B,P 8522758417 16 [G 4261412864 64]]],P 568328191 3 [G 66572384 64]]],P 65011447 8 [P 66572383 32 [P 333982567 12 [G 66572384 64]],P 65011447 32 [P 260045791 8 [P 635961343 6 [G 333982568 64,G 568328192 64]]],P 333982567 3 [G 568328191 6,B,B]],L 33548288 2147090432 36 [0,4032,0,152,177,3573,219,2050]]],G 6057392 64,P 32505727 8 [G 8126432 64],B,B,B],C 0]
private def cuts175 : List State := [(36,524287,20282409603651670423947251286016,[524287,131071,127,31,11,271,1213,16381,210943])]
private theorem valid175 : Valid 37 210943 38685626227668133590597632 [210943,16381,1213,271,11,31,127,131071] := by
  refine checkTree_sound (cuts := cuts175) ?_ cert175 37 210943 38685626227668133590597632 [210943,16381,1213,271,11,31,127,131071] (by decide +kernel)
  intro s hs
  simp only [cuts175, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid174

private def cert176 : Cert := P 720763 8 [P 720763 24 [P 4194271 6 [G 720764 64,P 4194271 8 [P 9859231 6 [P 17982931 12 [G 9859232 64]],P 16777183 32 [P 568328191 24 [B,B,B],P 67108351 8 [G 16777184 64],B]]],P 4194271 4 [P 4194271 8 [P 33548287 2 [P 568328191 8 [B,B,B,P 568328191 8 [P 2147477503 4 [G 568328192 64]],N 2523963391 1 [G 2147477504 64,G 757028744 64,G 568328192 64,G 2147483648 64]],G 9859232 64]]],P 1048573 32 [P 4194271 8 [G 1048574 64]]],P 4194271 4 [G 524288 64],P 720763 32 [P 1048573 32 [G 720764 64]],P 720763 24 [P 1048573 32 [P 2406583 16 [G 1048574 64]]],C 0,P 580093 32 [P 2406583 8 [N 33292033 1 [G 4194272 64,P 33292033 4 [P 66572383 4 [G 33554168 64,P 568328191 3 [G 33554168 64]]]],P 16777183 2 [B,B,G 16777183 12,P 66572383 2 [G 33292034 64,B,G 33548288 64,P 67108351 16 [G 66572384 64,P 148504063 12 [G 67108352 64],P 148504063 12 [P 568328191 3 [G 148504064 64]]]]]],P 4194271 4 [P 8126401 4 [G 4194272 64],P 16249951 2 [B,B,P 16252801 32 [G 9859232 64],M 16249951 259999216 36 [3568,0,7401,0,3568,397,7664] [P 17205247 32 [P 33548287 32 [G 17205248 64],G 16249952 64]],G 9859232 64]],P 1048573 32 [P 4194271 8 [L 4194271 67108336 30 [0,480,0,382,0,0,32,0]]]],C 1,M 720763 11532208 24 [0,0,0,41,2,0,6] [P 4194271 4 [G 2406584 64,P 76409041 32 [U 33292034 64,P 536866807 8 [G 76409042 64],B,B],B],P 4194271 4 [B,P 67108351 16 [N 10095853567 1 [B,G 2523963392 64,B,G 7317192704 64,P 10095853567 12 [G 7317192704 64,P 117075083263 24 [B]]],B,P 315495391 2 [P 886066303 4 [G 536866808 64,P 2147483647 6 [P 7317192703 32 [B,N 117075083263 1 [G 377887391743 16]],G 2147483647 12],P 886066303 16 [P 2147483647 12 [U 2147483647 24]]],G 260046848 64]],B],P 4194271 4 [B],M 5722111 183107552 30 [253,21,41,352,0,53,0] [B,P 8126431 32 [P 32505727 8 [G 8126432 64]],B,B,B],P 1654531 16 [P 4194271 16 [G 1654532 64],P 4194271 8 [P 8126401 8 [P 32251903 8 [P 38505463 64 [P 1073733343 2 [G 1073733343 32]]],G 4813184 64]]]],C 2,G 524288 64]
private def cuts176 : List State := [(37,253951,154742504910672534362390528,[253951,16381,1213,271,103,11,127,131071]),(37,190783,1208925819614629174706176,[190783,16381,1213,103,31,127,131071]),(37,210943,38685626227668133590597632,[210943,16381,1213,271,11,31,127,131071])]
private theorem valid176 : Valid 38 131071 18889465931478580854784 [131071,127,31,11,103,271,1213,16381] := by
  refine checkTree_sound (cuts := cuts176) ?_ cert176 38 131071 18889465931478580854784 [131071,127,31,11,103,271,1213,16381] (by decide +kernel)
  intro s hs
  simp only [cuts176, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid171
  · exact valid173
  · exact valid175

private def cert177 : Cert := P 6697087 8 [P 16777183 6 [P 16777183 24 [P 65011447 8 [P 67108351 12 [P 214306783 4 [P 536866807 8 [G 214306784 64]]],G 16777184 64]],P 32505727 8 [P 65011447 8 [P 2147483647 24 [B,P 137437872127 3 [G 2147483648 64],P 6857818111 4 [G 2147483648 64],B,B],P 2147483647 16 [B,U 507722984 64,G 635961344 64,B,P 7405432927 32 [P 8321465311 32 [G 6857818112 64],B,G 6857818112 64,B,P 27431272447 4 [P 27431272447 16 [P 109725089791 4 [G 66571722488 64,P 14043076947583 8 [B,B,B,B],P 137437872127 12 [P 14044811492863 4 [G 14044811492863 8]]]],P 109725089791 2 [B,G 27431272448 64,B],P 133143444991 3 [P 162805783831 3 [P 162805783831 24 [G 137437872128 64],B,G 137437872128 64],P 137437872127 32 [G 133143444992 64,B]],P 27431272447 16 [G 16642930622 64]]],B],P 260045791 6 [B,G 65011448 64],P 260045791 8 [G 65011448 64]],G 26788352 64,P 214306783 32 [B,P 635961343 32 [B,P 2147483647 6 [N 27431268223 1 [G 2147483648 64]]],B,P 635961343 32 [P 2147483647 6 [P 2147483647 16 [P 27431268223 2 [G 2147483648 64]],G 1073733344 64]]],P 33554167 32 [P 33554167 32 [P 635961343 3 [G 33554168 64]],G 32505728 64]],P 16777183 24 [P 26788351 32 [G 16777184 64]]],P 8126431 32 [G 6697088 64],P 16777183 6 [P 635961343 6 [G 33554168 64,P 635961343 3 [P 1073733343 32 [G 635961344 64]],B,P 635961343 32 [B,B]],P 65011447 8 [P 67108351 12 [G 16777184 64],G 16777184 64],B],P 32505727 3 [G 16777184 64,G 26788352 64,P 67108351 6 [G 32505728 64,B,P 214306783 4 [G 67108352 64,P 635961343 32 [P 2147483647 6 [P 3125786623 12 [P 8588877823 16 [G 3125786624 64]]],B]]],B,P 507722983 32 [B,B,B,B,B,B],P 65011447 8 [P 67108351 12 [P 2147483647 24 [B,P 3125786623 8 [P 8588877823 16 [G 3125786624 64]],P 3125786623 12 [P 6857818111 16 [G 3125786624 64]],B],P 635961343 2 [P 635961343 6 [G 536866808 64]]],G 26788352 64,P 67108351 16 [P 260045791 6 [P 635961343 6 [B],P 536866807 8 [P 635961343 24 [G 536866808 64]]],G 65011448 64]],B],B]
private theorem valid177 : Valid 33 1048447 1329227995784915872903807060280344576 [1048447,253951,131071,1213,52321,190783,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert177 33 1048447 1329227995784915872903807060280344576 [1048447,253951,131071,1213,52321,190783,524287] (by decide +kernel)

private def cert178 : Cert := P 1526263 8 [P 4194271 6 [P 4194271 16 [N 67108351 1 [G 4194272 64]],G 1674272 64,P 6697087 8 [P 26788351 4 [G 6697088 64,P 33554167 8 [G 26788352 64,B]],G 4194272 64,N 67108351 1 [P 635961343 32 [B],B],P 26788351 32 [P 214306783 2 [G 67108352 64],B,B,B]],B],P 2096893 32 [P 2096893 32 [P 4194271 24 [G 2096894 64]],G 1674272 64],B,P 4194271 8 [P 6697087 8 [P 8126431 32 [G 6697088 64],P 32505727 3 [P 79485463 32 [G 33554168 64,P 79485463 24 [P 1073733343 32 [B,G 635961344 64]],B],P 65011447 8 [G 16252862 64]],P 32505727 3 [G 26788352 64,P 67108351 6 [P 79485463 24 [G 67108352 64],B],B,P 635961343 24 [B,B,B,B,G 507722984 64,B,B],P 65011447 8 [P 79485463 12 [P 635961343 2 [P 635961343 6 [G 536866808 64,B],G 79485464 64],G 67108352 64],P 67108351 24 [G 65011448 64]]]],P 6697087 12 [G 4194272 64,P 8126431 12 [P 16777183 12 [P 33554167 12 [P 33554167 24 [G 16777184 64],G 16777184 64]]]],G 1674272 64,C 0]]
private def cuts178 : List State := [(33,1048447,1329227995784915872903807060280344576,[1048447,253951,131071,1213,52321,190783,524287])]
private theorem valid178 : Valid 35 253951 19807040628566084398385987584 [253951,131071,1213,8191,52321,190783] := by
  refine checkTree_sound (cuts := cuts178) ?_ cert178 35 253951 19807040628566084398385987584 [253951,131071,1213,8191,52321,190783] (by decide +kernel)
  intro s hs
  simp only [cuts178, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid177

private def cert179 : Cert := P 260045791 2 [G 65011448 64,B,P 260045791 8 [G 92274422 64,P 453727711 8 [G 453727711 12]],P 453727711 3 [B,B,G 260045792 64,P 6857818111 16 [P 6857818111 16 [P 27431272447 4 [G 6857818112 64,B],P 27431272447 4 [G 6857818112 64]],P 6857818111 16 [P 27431272447 4 [G 6857818112 64]],B,B,B,B,G 2147483648 64]],P 568328191 3 [B,P 5087040583 32 [B,B,B,B,B,G 3428908928 64,P 13715635711 8 [P 17618102407 12 [P 137437872127 2 [P 9020468432383 2 [P 9020468432383 12 [B],N 28763546548314433 1 [U 48378372161024 64,B,P 57527545712605183 8 [B],B,B],U 137437872128 64],G 94489008128 64,G 109725085664 64]],G 5087040584 64]],G 260045792 64,P 2080366303 2 [G 738197504 64,P 2080366303 16 [P 2147477503 16 [G 2080366304 64,P 2147483647 16 [G 2147477504 64,P 2147483647 32 [P 3428908927 32 [G 2147483648 64]]]],P 2147477503 16 [G 2080366304 64]],P 2080366303 16 [G 738197504 64]]],B,B,P 260045791 8 [N 2147483647 1 [B,P 1073733343 12 [P 2147483647 12 [P 8321465311 4 [P 133143444991 24 [G 94489008128 64,B,B],G 2147483648 64],G 1073733344 64],P 2147483647 16 [G 1073733344 64],P 3629821687 8 [P 8321465311 4 [B,G 3629821688 64,P 8321465311 16 [P 94489008127 2 [P 94489008127 4 [G 66571722488 64,P 70359751589887 6 [U 274842779648 64,B]]]]],P 3629821687 16 [P 5087040583 24 [G 3629821688 64]],G 2147483648 64],P 2147483647 16 [P 6857818111 4 [P 27431272447 2 [P 94489008127 4 [P 66571722487 8 [G 16642930622 64]],G 8321465312 64,B],G 2147483648 64],P 5087040583 12 [G 2147483648 64]]],B,P 1073733343 24 [G 635961344 64],P 1073733343 24 [G 568328192 64],P 1073733343 32 [G 635961344 64],G 635961344 64,G 1073733344 64],P 635961343 6 [G 453727712 64,G 507722984 64,G 568328192 64]]]
private theorem valid179 : Valid 30 8126431 21267647932558653966460912964485513216 [8126431,1048573,524221,52321,11,271,1213,4194271] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert179 30 8126431 21267647932558653966460912964485513216 [8126431,1048573,524221,52321,11,271,1213,4194271] (by decide +kernel)

private def cert180 : Cert := P 33554167 8 [P 33554167 24 [P 57855241 32 [G 33554168 64,P 57855241 32 [P 1073733343 2 [P 6857818111 16 [B,P 6857818111 16 [G 2147483648 64],P 6857818111 8 [N 109725089791 1 [G 27431272448 64,B,B],P 27431272447 64 [B]],G 2147483648 64]]]],G 32505728 64,P 33554167 32 [N 1851367807 1 [G 33554168 64],P 57855241 64 [P 2147477503 12 [B,B],P 1073733343 2 [B]]]],P 33554167 24 [G 32505728 64,P 568328191 3 [G 33554168 64,P 568328191 3 [P 1073733343 2 [G 568328192 64]]]],P 33554167 32 [G 32505728 64,P 33554167 32 [P 568328191 3 [G 33554168 64]]],P 33554167 32 [P 46137211 32 [G 33554168 64]],P 214306783 32 [P 635961343 4 [P 5087040583 24 [B,B,B,G 2147483648 64],G 568328192 64,P 635961343 16 [G 568328192 64]],B,P 2147477503 24 [B,P 17618104033 2 [P 17618104033 6 [G 2147483648 64],P 137437872127 16 [P 274842779647 64 [P 2255117316223 3 [G 274842779648 64]],B,B],G 2147483648 64],P 5087040583 6 [P 5087040583 24 [P 64988532247 2 [G 5087040584 64]],B,B,G 2147483648 64],B,B,P 5087040583 8 [P 5087040583 24 [G 2147483648 64],G 2147483648 64],B],B,B,B,P 2147477503 16 [G 1073733344 64,P 2147483647 16 [G 2147477504 64,P 18186358513 2 [P 33285865471 32 [B,B],P 18186358513 6 [P 33285865471 64 [P 274842779647 4 [G 274842779647 64]]],G 2147483648 64],P 33285865471 2 [P 33285865471 4 [G 2147483648 64],G 2147483648 64]],P 2147483647 16 [P 5087040583 24 [G 2147483648 64],P 5087040583 8 [B,P 33285865471 4 [G 5087040584 64,B],P 33285865471 4 [G 5087040584 64]],N 33285865471 1 [B,B,P 33285865471 64 [B],G 33285865471 64],P 5087040583 12 [P 5087040583 24 [P 33285865471 4 [G 5087040584 64]],G 2147483648 64]],B,P 18186358513 16 [M 33285865471 2130295390144 48 [0,0,6387,0,16648,1784,0] [P 274842779647 4 [G 39429448064 64,G 274842779647 6],B,B],G 5087040584 64,B,B,B,P 39429448063 32 [P 274842779647 4 [G 39429448064 64,G 274842779647 64],B,G 33285865472 64]],P 2147483647 16 [G 2147477504 64,P 5087040583 12 [P 5087040583 24 [G 2147483648 64],G 2147483648 64]],B]],G 32505728 64,C 0]
private def cuts180 : List State := [(30,8126431,21267647932558653966460912964485513216,[8126431,1048573,524221,52321,11,271,1213,4194271])]
private theorem valid180 : Valid 31 4194271 664613997892457936451903530140172288 [4194271,1213,271,11,52321,253951,524221,1048573] := by
  refine checkTree_sound (cuts := cuts180) ?_ cert180 31 4194271 664613997892457936451903530140172288 [4194271,1213,271,11,52321,253951,524221,1048573] (by decide +kernel)
  intro s hs
  simp only [cuts180, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid179

private def cert181 : Cert := P 1048447 12 [P 1048447 24 [P 1048573 32 [P 1674271 32 [G 1048574 64]]],P 1674271 8 [P 1674271 16 [P 6697087 4 [P 14463811 4 [P 23065723 16 [G 16252862 64,P 26788351 32 [P 28927621 32 [G 26788352 64]],P 26788351 32 [G 16252862 64]],M 14463811 347131464 30 [4,26,0,0,130,60,0,0] [G 13663232 64,P 46137211 8 [P 67108351 12 [P 214306783 6 [G 67108352 64],P 92274421 32 [G 67108352 64]],G 23065724 64,P 67108351 12 [P 214306783 8 [P 214306783 16 [P 260045791 24 [G 214306784 64],P 536866807 8 [G 260045792 64,P 536866807 24 [P 2147477503 6 [G 2147477503 12]],P 2147477503 3 [B,P 8321465311 32 [B,N 133143444991 1 [P 532573779967 24 [P 2199006445567 3 [B],B,G 274842779648 64],G 16642930621 32,B],G 3702735392 64,N 133143444991 1 [P 532573779967 24 [P 2199006445567 3 [B],B,G 274842779648 64],G 16642930621 32]],P 2147483647 12 [G 2147477504 64]]],P 2080366303 2 [B,G 214306784 64,P 2147477503 3 [B,G 2080366304 64]]],P 214306783 16 [P 536866807 8 [G 214306784 64]],G 67108352 64],G 65011448 64,P 214306783 64 [P 1851367807 32 [N 29621884927 1 [P 29621884927 4 [G 2147483648 64],P 3702735613 32 [P 3702735613 32 [P 274842779647 8 [B]],G 3702735613 32],G 2147483648 64],B],B]],P 67108351 12 [G 65011448 64,P 568328191 24 [B,G 214306784 64]]]],B,G 13663232 64,C 0],G 4194272 64,P 8126431 12 [P 13663231 16 [P 16252861 32 [P 16777183 32 [G 16252862 64],G 13663232 64]]]]],P 1674271 16 [P 4194271 6 [P 13663231 6 [G 4194272 64],B],P 4194271 8 [P 26788351 2 [M 14463811 347131464 36 [246,0,1653,0,176,8315,0,0] [G 13663232 64],B,G 14463812 64,G 13663232 64,P 46137211 4 [G 33554168 64,P 1851367807 8 [P 2147477503 12 [P 6857818111 24 [B,P 27431272447 4 [G 6857818112 64,B],P 27431272447 4 [G 6857818112 64]],B],P 1851367807 12 [B,B],G 33554168 64],P 142064161 6 [P 568328191 32 [B,G 2147477503 4],P 453727711 4 [G 142064162 64]],P 46137211 32 [P 142064161 12 [P 142064161 16 [P 568328191 8 [G 142064162 64]]]],B]],P 13663231 6 [G 4194272 64]]],P 1674271 16 [G 1048574 64]],G 524288 64]
private def cuts181 : List State := [(31,4194271,664613997892457936451903530140172288,[4194271,1213,271,11,52321,253951,524221,1048573])]
private theorem valid181 : Valid 36 253951 309485009821345068724781056 [253951,52321,8191,11,271,1213,131071] := by
  refine checkTree_sound (cuts := cuts181) ?_ cert181 36 253951 309485009821345068724781056 [253951,52321,8191,11,271,1213,131071] (by decide +kernel)
  intro s hs
  simp only [cuts181, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid180

private def cert182 : Cert := P 524287 24 [P 1654531 16 [G 524288 64],P 1674271 12 [P 1674271 16 [P 1674271 16 [P 4194271 16 [G 1674272 64]]],G 524288 64],P 1674271 8 [P 1674271 16 [P 4194271 8 [P 4194271 16 [P 23065723 4 [P 568328191 12 [P 4546590847 64 [B,B,B,P 68718952447 32 [B]],B,P 738197503 64 [P 2147477503 12 [G 738197504 64,P 2147477503 16 [N 2147483647 16 [U 2147477504 64]]],G 568328192 64],B],L 23065723 184525784 36 [3352,0,0,4469,0,0,0]],P 6697087 16 [P 23065723 8 [G 6697088 64]]],G 2406584 64,P 4194271 24 [G 2406584 64]]],P 1674271 16 [G 1048574 64]]]
private theorem valid182 : Valid 36 262111 1208925819614629174706176 [262111,52321,31,11,271,1213,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert182 36 262111 1208925819614629174706176 [262111,52321,31,11,271,1213,131071] (by decide +kernel)

private def cert183 : Cert := P 524287 16 [P 1048447 16 [G 524288 64],P 1048447 8 [P 1526263 8 [P 4194271 6 [P 4194271 16 [M 4813183 77010928 30 [0,0,391,0,5,0] [P 33554167 8 [G 4813184 64]]],G 1674272 64,P 67108351 32 [P 507722983 4 [G 67108352 64],P 507722983 32 [B,G 260046848 64,B],B,B,B,B,P 260046847 6 [P 2147483647 24 [B,P 3428908927 8 [G 2147483648 64]],G 260046847 16],B,B,B]],P 6697087 32 [P 67108351 2 [B,G 26788352 64,B],B,B,P 26788351 8 [G 6697088 64],B,B],P 4194271 8 [P 4813183 12 [P 6697087 32 [G 4813184 64],P 8126401 12 [G 4813184 64,P 33554167 8 [B]],P 26788351 3 [P 67108351 6 [P 214306783 2 [G 16252802 64]],B,P 38505463 8 [G 26788352 64,P 2147477503 6 [G 214306784 64,B,B]],G 8126402 64,P 33554167 8 [B,G 26788352 64,B]]],P 4813183 16 [G 4194272 64,M 4813183 77010928 30 [0,101,391,0,5,0,0] [P 16777183 12 [G 16777183 16]]],G 1674272 64]],P 1526263 12 [P 2096893 32 [P 2096893 32 [P 2406583 32 [G 2096894 64]],G 1674272 64],P 2406583 12 [P 4194271 16 [G 2406584 64,P 4194271 24 [P 67108351 2 [G 4194272 64]],P 6697087 12 [N 67108351 1 [B,P 2147477503 3 [B]],G 4194272 64,P 6697087 16 [P 26788351 8 [P 214306783 2 [G 33554168 64]]]]],P 4194271 16 [G 2406584 64,P 4194271 24 [G 2406584 64]],G 1674272 64,P 4194271 12 [P 4194271 24 [P 6697087 16 [P 16777183 12 [G 6697088 64]]],G 2406584 64,P 4194271 24 [P 16777183 8 [G 4194272 64],P 16777183 6 [N 2147483647 3 [B,G 67108352 64,B],P 33554167 8 [G 16777184 64]]],P 6697087 12 [P 16777183 6 [B,B,P 2147483647 3 [B,B]],G 4194272 64,P 16777183 8 [P 26788351 8 [P 33554167 32 [G 26788352 64],P 214306783 2 [B,G 33554168 64]],G 6697088 64],P 16777183 6 [B,P 33554167 8 [P 33554167 32 [P 2147483647 12 [G 33554168 64]],G 26788352 64,B],G 6697088 64]],P 6697087 8 [B,B,P 26788351 8 [G 6697088 64],P 67108351 2 [B,G 26788352 64,B],P 67108351 24 [B,B,G 26788352 64,B]]]]],C 0,P 1048573 32 [P 1526263 32 [P 1674271 32 [G 1526264 64]]]],G 349184 64,C 1,C 2]
private def cuts183 : List State := [(35,253951,19807040628566084398385987584,[253951,131071,1213,8191,52321,190783]),(36,253951,309485009821345068724781056,[253951,52321,8191,11,271,1213,131071]),(36,262111,1208925819614629174706176,[262111,52321,31,11,271,1213,131071])]
private theorem valid183 : Valid 37 131071 37778931862957161709568 [131071,1213,271,11,31,8191,52321] := by
  refine checkTree_sound (cuts := cuts183) ?_ cert183 37 131071 37778931862957161709568 [131071,1213,271,11,31,8191,52321] (by decide +kernel)
  intro s hs
  simp only [cuts183, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid178
  · exact valid181
  · exact valid182

private def cert184 : Cert := P 25951711 12 [G 17759744 64,P 635961343 12 [P 635961343 32 [B],B,G 635961343 24],P 67108351 12 [G 17759744 64]]
private theorem valid184 : Valid 34 5766463 162259276829213363391578010288128 [5766463,34687,31,1213,26161,131071,1048573] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert184 34 5766463 162259276829213363391578010288128 [5766463,34687,31,1213,26161,131071,1048573] (by decide +kernel)

private def cert185 : Cert := P 8126401 12 [P 13394431 16 [P 33554167 8 [P 33554167 24 [P 38505463 24 [P 1073733343 2 [G 38505464 64]]],G 16777184 64]],G 4813184 64]
private theorem valid185 : Valid 35 1526227 5070602400912917605986812821504 [1526227,131071,26161,1213,31,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert185 35 1526227 5070602400912917605986812821504 [1526227,131071,26161,1213,31,8191,524287] (by decide +kernel)

private def cert186 : Cert := P 38505463 8 [P 46131667 16 [N 738196051 1 [P 738196051 3 [B,P 8588877823 16 [B,B,B,G 2147483648 64]],N 2147483647 1 [N 2147483647 24 [U 536866808 64]],G 67108352 64],P 67108351 32 [G 46131668 64]],P 46131667 24 [P 67108351 32 [G 46131668 64]],P 67108351 12 [G 46131668 64,N 738197503 1 [P 8588877823 16 [B,B,N 68718952447 1 [G 8588877824 64,B],B,G 8588877823 16],N 2147483647 16 [B],G 536866807 8],N 738196051 1 [B,B,P 2147483647 32 [B],P 738196051 4 [G 536866808 64]],P 67108351 32 [N 2147483647 1 [G 67108352 64]]]]
private theorem valid186 : Valid 34 4813183 20769187434139310514121985316880384 [4813183,524287,34687,11,26161,131071,1048447] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert186 34 4813183 20769187434139310514121985316880384 [4813183,524287,34687,11,26161,131071,1048447] (by decide +kernel)

private def cert187 : Cert := P 25951711 2 [B,P 17759743 24 [P 17759743 32 [P 46131667 16 [G 17759744 64]],G 16777184 64,P 17759743 32 [P 2147483647 6 [U 17759744 64],P 2147483647 6 [P 2147483647 6 [B],U 17759744 64]],P 46131667 16 [P 2147483647 6 [P 2147483647 6 [B,B],P 2147483647 6 [B],U 17759744 64],G 17759744 64,P 46131667 16 [N 635961343 1 [G 46131668 64]],P 46131667 16 [N 635961343 1 [G 46131668 64,B],N 635961343 1 [G 46131668 64]]]],P 46131667 4 [G 33554168 64,P 46131667 32 [G 33554168 64],P 65003713 16 [G 46131668 64,P 635961343 2 [B,N 2147483647 1 [U 635961344 64]],P 570937663 24 [B,G 2147483647 32,P 137422045183 6 [G 10174129688 64,P 162805783831 3 [G 137437872128 64],B,B],B,B,P 738196051 16 [G 635961344 64],B],P 89391103 24 [G 65003714 64,P 550552063 4 [G 260046848 64]]],P 65003713 16 [G 46131668 64,P 635961343 2 [P 2147483647 24 [P 8588877823 8 [P 8588877823 8 [G 2147483648 64],G 2147483648 64],B,P 8588877823 4 [P 8588877823 64 [B],B,P 137422045183 8 [P 137422045183 64 [G 100022872568 64],B,B,B],G 2147483648 64],G 1476392192 64,P 8588877823 4 [P 8588877823 64 [B],G 2147483648 64]],G 635961343 4],P 635961343 3 [P 1073733343 2 [B,G 635961344 64,G 738197504 64],G 46131668 64],P 89391103 24 [G 65003714 64,G 260046847 8]],B,B,B,P 46131667 32 [G 33554168 64],P 65003713 12 [P 2147483647 12 [B],P 2147483647 12 [B],B,B,P 260046847 8 [G 65003714 64]],P 65003713 12 [G 46131668 64,B,P 635961343 3 [B,P 137437872127 6 [B,B]],B,B,P 260046847 8 [G 105890048 64,G 89391104 64,P 1073733343 3 [P 1073733343 32 [G 738197504 64],G 738197504 64],P 2860163353 32 [B,B,B,P 36371886337 24 [B,B],P 36371886337 3 [G 2860163354 64]]]]],B,P 17759743 32 [L 16777184 1073739776 36 [0,2723,1920,88,1281,400,7610,0],P 32505793 24 [G 17759744 64,P 65003713 16 [G 17759744 64]]],P 17759743 16 [P 67108351 16 [G 17759744 64],P 67108351 12 [G 17759744 64,P 67108351 16 [P 2147483647 8 [G 536866807 8]]]],B,M 17759743 568311776 30 [0,0,117,75,0,29,0] [P 25951711 32 [G 17759744 64]],C 0,P 67108351 4 [P 67108351 16 [G 17759744 64],G 17759744 64,P 67108351 12 [G 17759744 64,P 67108351 16 [B]]],B,G 17759744 64,G 16777184 64,B]
private def cuts187 : List State := [(34,4813183,20769187434139310514121985316880384,[4813183,524287,34687,11,26161,131071,1048447])]
private theorem valid187 : Valid 35 1048447 162259276829213363391578010288128 [1048447,131071,26161,1213,11,31,34687,524287] := by
  refine checkTree_sound (cuts := cuts187) ?_ cert187 35 1048447 162259276829213363391578010288128 [1048447,131071,26161,1213,11,31,34687,524287] (by decide +kernel)
  intro s hs
  simp only [cuts187, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid186

private def cert188 : Cert := P 13394431 6 [G 13394431 16]
private theorem valid188 : Valid 35 1654531 5070602400912917605986812821504 [1654531,131071,26161,8191,34687,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert188 35 1654531 5070602400912917605986812821504 [1654531,131071,26161,8191,34687,524287] (by decide +kernel)

private def cert189 : Cert := P 16777183 4 [P 16777183 24 [P 17759743 32 [G 16777184 64]],P 32505793 8 [P 33554167 32 [P 79485463 12 [G 33554168 64]],P 33554167 32 [G 32505794 64],N 2147483647 16 [B,B,B,B,B]],P 17759743 16 [P 38505463 24 [G 17759744 64]]]
private theorem valid189 : Valid 35 1151083 5070602400912917605986812821504 [1151083,131071,1213,31,8191,34687,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert189 35 1151083 5070602400912917605986812821504 [1151083,131071,1213,31,8191,34687,524287] (by decide +kernel)

private def cert190 : Cert := M 5586943 178782176 30 [52,148,3,360,0,0,108,116] [G 5766463 32]
private theorem valid190 : Valid 35 4194271 40564819207303340847894502572032 [4194271,26161,1213,11,31,8191,34687,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert190 35 4194271 40564819207303340847894502572032 [4194271,26161,1213,11,31,8191,34687,524287] (by decide +kernel)

private def cert191 : Cert := M 4813183 28879098 30 [54,46,224,297,8,0,86,0] [P 25951711 2 [P 17759743 24 [P 46137211 16 [G 17759744 64],P 17759743 32 [P 2147477503 6 [U 17759744 64]],P 46137211 16 [P 2147477503 6 [P 2147477503 6 [B],U 17759744 64],G 17759744 64,P 46137211 16 [P 79485463 12 [P 635961343 4 [G 92274422 64,N 2147483647 2 [U 92274422 64]]]]]],P 46137211 4 [L 33554168 2147466752 30 [1,0,0,2,44,7,25,0],P 79485463 12 [P 92274421 32 [G 79485464 64],P 635961343 2 [P 2147477503 24 [P 2147483647 24 [P 12502859071 6 [P 12502859071 8 [P 800182980607 2 [P 1600365961087 32 [B]]],G 2147483648 64],P 12502859071 8 [G 2147483648 64]],B,P 2147483647 32 [P 12502859071 8 [G 2147483648 64]],B,P 12502859071 3 [B,P 12502859071 8 [P 23619436543 4 [G 12502859072 64]],M 12502859071 800182980544 42 [0,0,0,682,0,0,0] [B,B],G 2147483648 64],P 81402409141 8 [P 2604579682303 8 [P 2604579682303 12 [B],G 2604579682303 12],N 81402409141 1 [U 2147483648 64],P 251835403543 4 [B,B,B],U 2147483648 64]],G 79485464 64,P 635961343 4 [P 251835403543 24 [G 137437872128 64,B,B,B],B]],P 89391103 24 [P 260046847 16 [G 89391104 64],P 260046847 8 [P 635961343 8 [P 1271767423 12 [N 2147483647 16 [U 1073733344 64],G 1073733344 64]],P 1073733343 4 [N 2147483647 6 [U 1073733344 64],B]]]],B,B,B,B,P 46137211 32 [P 79485463 24 [P 92274421 32 [P 1073733343 4 [G 92274422 64]]]],P 260046847 3 [P 2147477503 12 [B],B,G 33554168 64],P 89391103 8 [P 260046847 8 [G 92274422 64,P 260046847 16 [P 550552063 8 [U 260046848 64]]],B,G 79485464 64,B,P 260046847 8 [P 738197503 6 [B,G 550552064 64,P 1073733343 12 [G 738197504 64]],G 105890048 64,G 89391104 64,P 41738728351 3 [B,P 94489008127 12 [B],B,B,B,B,P 41738728351 24 [B,B],G 2147483648 64]]]],B,P 17759743 32 [G 13663232 64],P 17759743 16 [P 67108351 12 [G 17759744 64]],B,G 13663232 64,P 38505463 8 [P 46137211 24 [P 67108351 32 [P 92274421 32 [G 67108352 64]]],B,P 67108351 12 [G 46137212 64,N 738197503 1 [P 12502859071 12 [B,P 12502859071 8 [P 68718952447 2 [G 23619436544 64,G 12502859072 64]],P 12502859071 8 [P 274842255487 8 [G 12502859072 64,B],P 274842255487 8 [G 12502859072 64]],B,B,G 2147483648 64],P 2147205121 16 [B,B],G 536866807 8],P 67108351 32 [P 92274421 32 [P 536866807 8 [G 92274422 64]]]]],P 67108351 4 [G 17759744 64,P 67108351 12 [P 79485463 12 [G 67108352 64]]],C 0,B,G 17759744 64],C 1,C 2,C 3,C 4,C 5]
private def cuts191 : List State := [(34,5766463,162259276829213363391578010288128,[5766463,34687,31,1213,26161,131071,1048573]),(35,1526227,5070602400912917605986812821504,[1526227,131071,26161,1213,31,8191,524287]),(35,1048447,162259276829213363391578010288128,[1048447,131071,26161,1213,11,31,34687,524287]),(35,1654531,5070602400912917605986812821504,[1654531,131071,26161,8191,34687,524287]),(35,1151083,5070602400912917605986812821504,[1151083,131071,1213,31,8191,34687,524287]),(35,4194271,40564819207303340847894502572032,[4194271,26161,1213,11,31,8191,34687,524287])]
private theorem valid191 : Valid 36 524287 1267650600228229401496703205376 [524287,34687,8191,31,11,1213,26161,131071] := by
  refine checkTree_sound (cuts := cuts191) ?_ cert191 36 524287 1267650600228229401496703205376 [524287,34687,8191,31,11,1213,26161,131071] (by decide +kernel)
  intro s hs
  simp only [cuts191, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid184
  · exact valid185
  · exact valid187
  · exact valid188
  · exact valid189
  · exact valid190

private def cert192 : Cert := P 1048447 2 [P 1151083 12 [P 1151083 24 [M 1151083 27625992 24 [1,1,0,26,4,0,0] [M 1526227 48839264 30 [0,0,77,0,1320,359,117] [G 1151084 64]]],M 1151083 18417328 24 [12,0,26,1,0] [P 2406583 12 [P 17759743 4 [G 2406584 64],G 1526228 64,B],P 2406583 12 [P 13394431 4 [G 2406584 64,P 13394431 64 [B],B],P 16777183 4 [G 2406584 64],P 13394431 6 [G 2406584 64]]],N 13394431 1 [P 13394431 2 [P 16777183 32 [B,G 13394432 64]],P 13394431 2 [G 1048574 64]],L 524288 33554432 24 [31,0,4,27,0,1,0]],G 349184 64,P 1048447 16 [M 1048573 33554336 24 [31,0,0,27,1,12] [M 1151083 36834656 24 [16,13,2,28,1,2] [P 1526227 32 [G 1151084 64]]]],P 1048447 12 [M 1048447 25162728 24 [0,0,31,26,0,1] [M 1151083 27625992 24 [1,1,0,26,0,0,0] [P 1526227 32 [G 1151084 64],P 2096893 32 [G 1526228 64,P 16777183 4 [G 2096894 64],P 13394431 4 [P 17759743 64 [B],P 13394431 6 [P 2147483647 24 [G 2147477504 64,B,P 200045625343 3 [P 200045625343 8 [G 200045625343 8],U 2147483648 64]]],G 2096894 64]]]],M 1151083 13812996 24 [0,0,24,0,0,2] [P 8126431 4 [P 17759743 4 [P 17759743 24 [P 147338623 6 [G 17759744 64]]],G 8126431 12,B],P 13394431 2 [G 17759743 4,G 1526228 64,B,B],P 8126431 4 [P 17759743 32 [B,P 32505727 24 [G 17759744 64],B,P 32505727 24 [P 32505727 24 [P 2147477503 8 [G 2147477503 12]],P 46137211 24 [G 32505728 64]],P 46137211 8 [N 635961343 1 [G 46137212 64,P 2543525143 32 [B,B,P 549686607871 6 [B,B,B],P 5585059567 24 [G 2543525144 64,M 5585059567 134041429608 42 [0,0,0,0,1378,0,0,0] [P 183072226303 12 [B]]],P 5585059567 24 [G 2543525144 64]]],P 260045791 3 [P 260045791 8 [P 635961343 8 [G 260045792 64],P 2080366303 2 [G 635961344 64,B]],B,B,G 65011448 64,B],P 260045791 3 [B,G 65011448 64,B],P 65011447 16 [P 92274421 32 [P 635961343 6 [G 92274422 64]]]]],P 17759743 4 [P 17759743 24 [P 147338623 6 [G 17759744 64,P 147338623 6 [N 635961343 1 [G 147338624 64]]],P 65011447 16 [G 17759744 64]],G 16777184 64],P 13394431 6 [P 16252861 32 [G 13394432 64]]]],M 1048573 33554336 24 [31,0,0,27,0,1,3] [M 1151083 36834656 24 [16,4,2,0,28,1,2] [P 1526227 32 [G 1151084 64]]]],B,B,G 524288 64,P 1654531 4 [G 1151084 64,B,P 13394431 32 [B,P 33554167 8 [P 79485463 8 [B,P 635961343 3 [G 79485464 64]],P 79485463 12 [G 33554168 64]],B],G 1526228 64,B,M 2096893 25162716 30 [939,35,275,0,0,75,427] [P 4194271 16 [G 4194271 24],P 4194271 24 [G 2096894 64],P 4194271 16 [P 4813183 24 [G 4194272 64]]],B,C 0]]
private def cuts192 : List State := [(36,524287,1267650600228229401496703205376,[524287,34687,8191,31,11,1213,26161,131071])]
private theorem valid192 : Valid 38 34687 18446744073709551616 [34687,8191,31,11,1213,26161] := by
  refine checkTree_sound (cuts := cuts192) ?_ cert192 38 34687 18446744073709551616 [34687,8191,31,11,1213,26161] (by decide +kernel)
  intro s hs
  simp only [cuts192, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid191

private def cert193 : Cert := P 190783 8 [M 300823 2406584 20 [1,2,6,0,0,0] [P 349183 32 [G 300824 64],P 507901 32 [P 524221 32 [G 507902 64]],P 1674271 2 [B,G 1048448 64,N 13663231 1 [B,G 6697088 64,G 1674272 64,G 11173712 64,B],P 1674271 16 [G 1048574 64,P 2096893 32 [P 11173711 8 [G 2096894 64],P 6697087 8 [P 11173711 8 [B],P 11173711 12 [L 6697088 428613632 30 [5,0,182,0,3,0,0]]]]],B],P 524287 16 [G 300824 64,P 524287 24 [P 1048447 24 [G 524288 64],P 1526263 8 [P 1526263 16 [P 1526263 16 [P 1674271 32 [G 1526264 64]]],P 1526263 16 [P 1526263 16 [P 1674271 16 [P 6697087 8 [P 26788351 32 [G 214306783 32,B],U 1674272 64],P 6697087 12 [G 1674272 64]]],P 1526263 16 [P 1674271 32 [G 1526264 64]]],G 524288 64]],P 524287 24 [G 524222 64,P 1526263 12 [P 1526263 16 [P 1526263 16 [P 1674271 32 [G 1526264 64]]],G 524288 64]]],C 0],C 1,P 262111 12 [G 190784 64,P 262111 32 [P 524287 16 [P 1526263 8 [P 1526263 16 [P 1526263 16 [G 1048574 64]],G 524288 64]]]],P 253951 32 [G 190784 64]]
private def cuts193 : List State := [(37,131071,37778931862957161709568,[131071,1213,271,11,31,8191,52321]),(38,34687,18446744073709551616,[34687,8191,31,11,1213,26161])]
private theorem valid193 : Valid 39 26161 144115188075855872 [26161,1213,271,11,31,8191] := by
  refine checkTree_sound (cuts := cuts193) ?_ cert193 39 26161 144115188075855872 [26161,1213,271,11,31,8191] (by decide +kernel)
  intro s hs
  simp only [cuts193, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid183
  · exact valid192

private def cert194 : Cert := M 300823 902469 24 [0,37,0,0,0,0] [B,P 308101 32 [P 507901 32 [P 524221 32 [G 507902 64]]],P 1048447 3 [P 18417031 12 [N 18417031 1 [B],B,P 16777183 2 [G 18417031 3]],P 1048447 16 [P 9859231 3 [G 1048574 64,P 9859231 6 [G 9859231 12,B]]],G 524288 64,B],G 262112 64,P 524287 16 [P 524287 24 [G 524222 64,P 524287 32 [P 2406583 12 [G 524288 64]],P 1123873 16 [P 1123873 24 [P 1123873 24 [G 1048574 64]],G 524288 64]],G 308102 64,G 300824 64,P 524287 24 [G 507902 64,P 1048447 16 [P 1048447 24 [P 1048573 32 [P 2096893 32 [G 1048574 64]]],G 524288 64],P 524287 24 [P 4194271 6 [G 524288 64],P 4194271 4 [P 4194271 6 [P 67108351 8 [G 9859232 64,P 2523963391 32 [B,B,B,P 10095853567 12 [G 2523963392 64]],B],P 16777183 32 [B,P 67108351 8 [G 16777184 64],P 2523963391 32 [B,B,B,B,B,G 2147483648 64]]],P 4194271 6 [P 16777183 32 [B,P 32505727 16 [G 16777184 64],P 65011447 8 [P 67108351 12 [G 16777184 64],P 67108351 8 [P 315495391 32 [G 260045792 64,P 4546590847 16 [P 4546590847 24 [G 2147483648 64],B,P 33285860863 24 [B,P 38015074303 32 [P 68718952447 24 [G 38015074304 64]],B,B],B,G 2147483648 64],P 2147483647 32 [P 17618102407 24 [B,P 38015074303 32 [P 266286891007 4 [P 1065147564031 2 [P 1065147564031 16 [G 683994009824 64],P 683994009823 24 [P 8521180512223 2 [B]],G 683994009824 64]],P 266286891007 4 [P 1065147564031 32 [G 274842779648 64,P 8521180512223 2 [B]],P 1065147564031 32 [G 581966923904 64,P 4260590256127 4 [P 70368206127103 8 [P 70368206127103 3 [G 8521180512254 64],B],U 1065147564032 64],P 4655149580287 3 [P 70359751589887 8 [G 8521180512224 64],B]]],P 274842779647 4 [B,B]]],B,P 20191705087 24 [P 38015074303 3 [G 20191705088 64]],B]],G 65011448 64,P 315495391 32 [P 20191705087 16 [B,B,B,P 274842779647 24 [B,B,B,B,B,B]],B]],G 16777184 64],P 568328191 6 [G 33554168 64,P 568328191 3 [M 2147483647 68719476704 42 [0,0,243,103,3357,0,0] [P 2523963391 24 [P 10095853567 12 [G 2523963392 64]],P 10095853567 3 [G 2523963392 64,B,P 38015074303 3 [G 38015074303 16,B]]]],B,B,P 2147483647 16 [B,P 2523963391 12 [G 2147483648 64],B]]]],P 4194271 8 [G 1048574 64]],P 4194271 6 [P 4194271 6 [P 4194271 8 [P 18417031 3 [G 4194272 64]]],G 524288 64]]]]]
private theorem valid194 : Valid 39 18127 1152921504606846976 [18127,1213,271,31,127,8191] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert194 39 18127 1152921504606846976 [18127,1213,271,31,127,8191] (by decide +kernel)

private def cert195 : Cert := M 34141663 819399912 36 [0,0,74,3448,0,0,0] [G 550567903 2,P 260046847 4 [B,B,P 4261412863 32 [P 55527370783 2 [U 4261412864 64]]],G 32251904 64,G 32505794 64,P 260046847 64 [G 137625182 64,B,B,B,B,B]]
private theorem valid195 : Valid 37 13663231 4951760157141521099596496896 [13663231,13183,271,31,127,8191,524287] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert195 37 13663231 4951760157141521099596496896 [13663231,13183,271,31,127,8191,524287] (by decide +kernel)

private def cert196 : Cert := P 32251903 32 [P 71926447 12 [G 52310144 64,G 34141664 64,P 366215167 3 [G 79485464 64],P 105890047 8 [P 2147483647 24 [P 2604897665023 4 [U 2147483648 64],P 12501693247 3 [B,B,G 2147483648 64],P 162805783831 4 [U 2147483648 64]],P 635961343 6 [G 143852894 64],G 89391104 64,G 366215167 8],L 32251904 2064121856 30 [0,24,10,2,2,0,0]],B,B,L 17758088 1136517632 30 [0,0,2,2,63,0,0],B,B,B,P 79485463 8 [P 1851367807 16 [B,B,B,P 2147483647 64 [B,P 3702735613 32 [G 2147483648 64]],G 428605664 64],P 3388481287 24 [P 27107850271 2 [B],B,B,B,B,B,B,B,B,G 2147483648 64],P 428605663 32 [N 2147483647 2 [N 2147483647 12 [B,P 666772390805503 8 [U 2147483648 64],P 281474439839743 8 [B]],U 1476392192 64,U 738197504 64,N 2147483647 16 [U 1476392192 64,P 281474439839743 8 [U 2147483648 64]]]],P 428605663 32 [B,G 105890048 64,P 635961343 8 [N 2147483647 12 [U 635961344 64]],G 260046848 64],L 79485463 1907651112 36 [0,1585,114,169,144,248],P 568328191 24 [P 738196051 8 [P 738196051 32 [N 2147483647 16 [U 738196052 64,U 738197504 64]],G 635961344 64],N 2147483647 2 [G 781355864 64,P 2147483647 12 [P 4160741383 8 [B,P 12501693823 8 [G 4160741384 64]],P 4160741383 12 [G 2147483648 64]],P 2147483647 16 [G 781355864 64],N 12501693823 1 [B,B,B,G 2147483648 64]],B,P 2147483647 32 [P 18858649171 32 [P 172324483783 32 [B],B,B,B,B],P 4160741383 8 [B,B,N 73077265711 1 [U 4160741384 64]],B,N 45768155161 1 [G 2147483648 64],P 4160741383 8 [G 2147483648 64],B],N 2147483647 3 [N 2147483647 12 [U 2147483647 16],U 568328192 64],P 1271767423 64 [N 2147483647 64 [P 581966923903 2 [U 2147483648 64],B,P 581966923903 3 [B]],U 635961344 64,N 2147483647 16 [U 2147483647 64,P 1125762467889151 2 [U 2147483648 64]]],B,P 635961343 24 [P 635961343 32 [P 738196051 32 [G 635961344 64]],G 568328192 64],G 428605664 64]],B,B,B,B,B,G 17205248 64,B,M 32251903 774045672 30 [0,0,61,0,0,0] [P 260046847 6 [P 260046847 12 [G 115710482 64],P 2147483647 12 [B],N 2147483647 12 [B],N 2147483647 1 [N 2147483647 1 [P 4261412863 32 [N 136348565503 1 [U 4261412864 64],P 29390462173 4 [B,B]]]]],P 260046847 4 [B,P 4261412863 24 [P 4261412863 24 [G 3702735614 64,N 136348565503 1 [U 4261412864 64,N 136348565503 1 [G 1125762467889151 12]]],G 2147483648 64],B]],C 0,B]
private def cuts196 : List State := [(37,13663231,4951760157141521099596496896,[13663231,13183,271,31,127,8191,524287])]
private theorem valid196 : Valid 38 524287 4835703278458516698824704 [524287,8191,127,31,11,271,1213,13183] := by
  refine checkTree_sound (cuts := cuts196) ?_ cert196 38 524287 4835703278458516698824704 [524287,8191,127,31,11,271,1213,13183] (by decide +kernel)
  intro s hs
  simp only [cuts196, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid195

private def cert197 : Cert := M 2320207 74246624 24 [14,6,1,5,0,0,0] [G 1654532 64,B,B,B,B,B,B,B,P 4813183 12 [P 6618127 16 [M 17205247 137641976 30 [0,0,94,0,0,0] [B],P 13663231 12 [U 5914304 64,U 6618128 64,U 5586944 64,G 38505463 8],P 13393927 16 [G 6057392 64,G 5722112 64],G 5914304 64,G 6057392 64,G 5586944 64,G 5722112 64],G 3348482 64,P 13393927 6 [U 3348482 64,P 532610821 12 [B,B]],G 2320208 64],B,B,C 0,B]
private def cuts197 : List State := [(38,524287,4835703278458516698824704,[524287,8191,127,31,11,271,1213,13183])]
private theorem valid197 : Valid 39 13183 9223372036854775808 [13183,1213,271,11,31,127,8191] := by
  refine checkTree_sound (cuts := cuts197) ?_ cert197 39 13183 9223372036854775808 [13183,1213,271,11,31,127,8191] (by decide +kernel)
  intro s hs
  simp only [cuts197, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid196

private def cert198 : Cert := P 131071 4 [P 349183 32 [G 300824 64,P 408703 32 [G 349184 64],M 349183 11173856 24 [0,0,0,90,0,0] [P 524287 32 [G 349184 64],P 720763 24 [G 524288 64],P 720763 16 [P 720763 32 [P 1048573 32 [G 720764 64]],P 720763 24 [P 9859231 3 [G 720764 64,P 9859231 3 [P 33548287 2 [G 9859232 64],B]],P 1048573 32 [P 8126431 4 [G 1048574 64]]],G 524288 64]],P 524287 16 [P 524287 32 [P 1526263 16 [G 524288 64]],G 408704 64,G 300824 64,P 524287 24 [P 1526263 16 [G 1048573 32],P 1526263 12 [P 1526263 16 [P 16777183 2 [B,G 9859232 64,B]],P 1526263 16 [P 8126431 8 [G 1526264 64]]]],P 1526263 8 [P 1526263 12 [P 2406583 12 [P 33548287 2 [G 2406584 64,M 66572383 2130316256 36 [0,0,0,1935,0,0] [P 2147477503 12 [B],B]],P 16777183 4 [G 2406584 64]]],P 1526263 12 [P 9859231 3 [P 9859231 6 [P 33548287 32 [U 16249952 64,P 260046847 32 [B,B]]],G 1526264 64]],P 1526263 8 [P 33548287 12 [G 1526264 64,B],B,P 8126431 4 [P 33548287 32 [P 66572383 24 [G 33548288 64],B,B],P 16777183 4 [P 16777183 24 [P 33548287 24 [G 16777184 64]]]]],G 524288 64]],B,P 524287 32 [G 308102 64,G 524287 32],B,B,P 524287 24 [P 524287 32 [P 9859231 2 [G 524288 64]],U 349184 64,P 720763 24 [G 524288 64],P 720763 16 [P 720763 32 [P 1048573 32 [G 720764 64]],P 720763 24 [P 9281491 3 [G 720764 64,P 9281491 3 [M 37125967 1188030944 30 [0,0,0,2,55,0,0] [L 33548288 2147090432 30 [0,0,0,55,2,0,0],P 2147483647 24 [B,P 2523963391 12 [P 10095853567 12 [U 2523963392 64,P 10095853567 12 [B]],P 10095853567 12 [U 2523963392 64]],B,G 2147477504 64],P 568328191 32 [P 738197503 24 [P 2147477503 16 [G 738197504 64]],B,B,B]],B]],P 1048573 32 [P 8126431 4 [G 8126431 8]]],G 524288 64]],P 507901 32 [P 524287 32 [P 720763 32 [G 524288 64]],P 580093 32 [P 580093 32 [P 580093 32 [P 9859231 3 [G 1048574 64,P 9859231 3 [B]]],P 1048573 32 [P 8126431 4 [G 1048574 64]]],P 580093 32 [P 1048573 32 [G 580094 64]],G 524288 64]],P 5722111 24 [B,B,B,B,B,B,B,B],C 0],C 1,G 63488 64,C 2,B,C 3,P 210943 8 [P 210943 16 [P 290047 24 [P 308101 32 [P 524221 32 [G 308102 64]],P 308101 32 [P 524221 32 [G 308102 64]]]],G 131072 64]]
private def cuts198 : List State := [(38,131071,18889465931478580854784,[131071,127,31,11,103,271,1213,16381]),(39,26161,144115188075855872,[26161,1213,271,11,31,8191]),(39,18127,1152921504606846976,[18127,1213,271,31,127,8191]),(39,13183,9223372036854775808,[13183,1213,271,11,31,127,8191])]
private theorem valid198 : Valid 40 8191 72057594037927936 [8191,127,31,11,103,271,1213] := by
  refine checkTree_sound (cuts := cuts198) ?_ cert198 40 8191 72057594037927936 [8191,127,31,11,103,271,1213] (by decide +kernel)
  intro s hs
  simp only [cuts198, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact valid176
  · exact valid193
  · exact valid194
  · exact valid197

private def cert199 : Cert := P 2029567 6 [P 8593951 3 [G 4194272 64,P 33292033 3 [P 568328191 8 [P 1073733343 32 [B,P 2147483647 16 [G 1073733344 64]],G 64946144 64]],B],P 5722111 4 [M 22150831 708826592 30 [0,0,0,0,80,7,0,58] [G 9281492 64,M 37125967 445511604 30 [0,28,4,0,49,0,0] [G 33292034 64,G 27348992 64,P 157878271 32 [B,P 1272971263 3 [P 2147477503 12 [G 1272971264 64],P 70401646591 8 [G 70401646591 4,B,B,B]]]],B,G 67108351 4,P 67108351 64 [B],P 1024339207 16 [B,N 2147483647 6 [G 2147477504 64,N 33252180487 1 [P 33252180487 4 [B],G 2147483648 64]],G 611161592 64,P 5052104671 32 [P 33252180487 4 [G 6946643924 64,G 5052104672 64,B],B,B,P 33252180487 4 [G 6946643924 64,G 5052104672 64]],B,B,B,B,B,B,P 1272971263 16 [G 1024339208 64,P 2147483647 16 [N 2147483647 24 [P 33252180487 3 [P 33252180487 4 [G 2147483648 64],G 2147483648 64],P 33252180487 4 [G 2147483648 64]],P 2147483647 32 [P 33252180487 4 [G 2147483648 64]],G 2147477504 64]],B,B,B,B,G 738197504 64,B,P 1417653247 24 [P 2048678413 32 [P 2147477503 32 [G 2048678414 64]],P 2147477503 16 [N 2147483647 16 [G 2147477504 64]],P 2147477503 16 [P 2147477503 24 [P 2147483647 32 [G 2147477504 64]],G 1272971264 64],G 1272971264 64]]],L 4194272 268433408 30 [56,0,233,0,359,0,0,120],M 5722111 91553776 30 [10,0,0,328,18,0,9,105] [P 16777183 12 [G 6057392 64,G 5722112 64,G 9281492 64]]]]
private theorem valid199 : Valid 39 210943 37778931862957161709568 [210943,991,271,11,127,607,131071] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert199 39 210943 37778931862957161709568 [210943,991,271,11,127,607,131071] (by decide +kernel)

private def cert200 : Cert := P 427327 24 [B,P 524287 24 [G 427328 64],P 524287 16 [P 1000333 32 [P 1048573 32 [G 1000334 64]],P 1526263 8 [P 1526263 16 [G 1048574 64]]],B,B,G 290048 64,B,B,P 524287 24 [G 427328 64],B,B,B,P 2000671 4 [P 2029567 12 [P 2029567 16 [G 1048574 64]],P 1000333 32 [P 2029567 16 [G 1048574 64,P 2029567 24 [P 4194271 16 [G 2029568 64]]]],P 2029567 8 [G 580094 64,P 2029567 16 [P 4194271 16 [G 2029568 64],P 8593951 4 [P 33292033 3 [G 16777184 64,P 157878271 24 [P 636484417 32 [B,P 5052104671 32 [B,P 304135798783 4 [B,B],P 18186358513 6 [G 5052104672 64]],P 1073733343 32 [G 636484418 64]],B,G 157878271 24]],G 4194272 64,B]]],P 2029567 6 [P 2029567 32 [P 4194271 24 [G 2029568 64]],G 2000672 64,P 4194271 64 [B,P 33292033 32 [B],B,B],B,P 16777183 2 [B,G 4194272 64,P 33292033 3 [B,B,G 16777184 64],P 33292033 3 [B,P 54001663 16 [G 33292034 64]],M 103706167 3318597344 30 [0,0,19,0,12,0,0] [P 1272971263 24 [G 636484418 64,B],B,B,P 157878271 16 [P 611161591 6 [G 536866808 64,P 2147483647 4 [P 3125786623 8 [P 5052104671 24 [G 3125786624 64]]]]],P 636484417 3 [P 2147483647 3 [G 1272971264 64],G 314410178 64,B],P 157878271 24 [P 536866807 12 [G 157878272 64],G 103706168 64],B,B]]],P 2029567 6 [P 4194271 6 [P 33292033 3 [G 4194272 64],B],P 4194271 8 [P 22150831 3 [P 217082623 32 [B,B,P 10061139967 32 [B,B,U 5963976524 64,B,B,G 7317192704 64,N 117075083263 1 [B],B,B,B,B,B,P 28005287683 8 [B,G 20367540224 64,P 1303512609823 6 [G 2199006445567 12],M 216822701743 6938326455776 42 [0,4,0,37,1,0,0] [B,B]],B,B],B,G 157878272 64,B,B,P 1272971263 6 [P 5052104671 2 [G 2147477504 64,G 2147483648 64]],B],G 5722112 64,P 22150831 12 [G 33554167 64]],P 5722111 16 [G 4194272 64]]],C 0,G 524288 64],B]
private def cuts200 : List State := [(39,210943,37778931862957161709568,[210943,991,271,11,127,607,131071])]
private theorem valid200 : Valid 41 991 140737488355328 [991,271,103,11,127,607] := by
  refine checkTree_sound (cuts := cuts200) ?_ cert200 41 991 140737488355328 [991,271,103,11,127,607] (by decide +kernel)
  intro s hs
  simp only [cuts200, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s
  exact valid199

private def cert201 : Cert := P 7873 4 [P 26161 32 [P 63487 12 [P 63487 24 [P 95383 32 [P 131071 24 [G 95384 64]]],P 253951 3 [P 308101 12 [P 308101 16 [P 3348481 2 [P 4194271 4 [P 4194271 8 [N 67108351 1 [P 67108351 8 [G 12209024 64],G 12209024 64,N 2147477503 1 [G 33554168 64,B,B]]]],G 524288 64]],G 131072 64],P 253951 24 [G 131072 64],G 131072 64]],G 18128 64,G 13184 64,P 131071 3 [G 62984 64,N 524287 2 [B,P 136547143 8 [P 136547143 32 [B,B],B],G 131072 64],B,B,P 131071 16 [P 210943 16 [G 131072 64]],B],B,C 0],P 11923 16 [P 11923 32 [P 13183 32 [P 16381 32 [G 13184 64]]],G 8192 64],C 1,B]
private def cuts201 : List State := [(40,8191,72057594037927936,[8191,127,31,11,103,271,1213]),(41,991,140737488355328,[991,271,103,11,127,607])]
private theorem valid201 : Valid 42 607 4398046511104 [607,127,31,11,103,271] := by
  refine checkTree_sound (cuts := cuts201) ?_ cert201 42 607 4398046511104 [607,127,31,11,103,271] (by decide +kernel)
  intro s hs
  simp only [cuts201, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid198
  · exact valid200

private def cert202 : Cert := P 3343 4 [P 8191 4 [P 8191 32 [P 13183 32 [P 16381 32 [G 13184 64]]],G 7874 64,C 0,B,P 13183 16 [P 13183 32 [P 16381 32 [P 62983 12 [G 16382 64]]],P 13183 16 [P 63463 8 [P 63463 24 [G 52322 64],P 69247 12 [G 63464 64],P 262111 32 [B,P 524287 16 [P 524287 24 [P 524287 24 [P 1015423 32 [G 524288 64]]],P 524287 24 [G 524222 64]],P 688657 6 [P 3396487 2 [P 3396487 16 [G 2096894 64],B,P 128958847 4 [P 257917441 8 [B,B],P 128958847 12 [B]],B,P 3396487 16 [P 8123383 8 [P 54001663 32 [B,B],P 54001663 4 [G 8123384 64]]],P 16777183 2 [B,B,B,P 16777183 12 [P 53995063 8 [G 16777184 64]],G 6749384 64,B]],P 1048447 12 [P 3396487 64 [B,N 128958847 1 [U 3396488 64],P 257917441 4 [U 8123384 64,B,B],B],G 1015424 64,P 2215903 12 [G 1048574 64,P 2215903 24 [P 3396487 16 [P 8123383 16 [P 16777183 12 [G 8123384 64],P 16777183 64 [B,P 532610821 12 [G 532610821 2]]],P 257917441 4 [U 8123384 64,B,B,B],P 8123383 16 [P 16777183 12 [G 8123384 64]]],P 3396487 16 [P 8123383 16 [G 3396488 64]]],P 2215903 24 [P 3396487 32 [G 2215904 64],P 3396487 16 [N 128958847 1 [U 3396488 64],N 128958847 1 [U 3396488 64,N 128958847 1 [B]]]]]],P 1015423 16 [P 1015423 32 [P 2215903 16 [G 1015424 64],P 2215903 12 [P 3396487 16 [P 54001663 2 [G 3396488 64]],P 16777183 2 [N 128958847 1 [G 16777184 64],B,B],P 8123383 8 [P 8123383 16 [P 16777183 12 [G 8123384 64]],G 3396488 64,P 54001663 16 [B,G 14264882 64,B,P 228238111 32 [B,P 2063339281 24 [P 2147483647 64 [U 2147477504 64],P 2147483647 12 [G 2063339282 64,G 2130434144 64,G 2147477504 64]]]]]]],G 688658 64,P 1048573 32 [P 2215903 24 [G 1048574 64],P 2215903 16 [P 2215903 24 [P 8123383 8 [P 257917441 8 [G 2063339281 4]]],G 1048574 64]]],P 1015423 32 [P 1048447 32 [G 1015424 64]],C 1],B,G 210944 64,B,C 2,C 3]],P 131071 32 [P 2031103 24 [B,B,P 13394431 2 [P 35446783 32 [N 519962623 1 [G 35446784 64],B],G 2031104 64],B],B,G 126944 64,B,B],C 4],C 5,G 8192 64],B,B],C 6,C 7,G 992 64]
private def cuts202 : List State := [(41,3967,35184372088832,[3967,103,11,19,127,541]),(36,131071,154742504910672534362390528,[131071,8191,127,103,3343,7933,69247]),(37,63463,73786976294838206464,[63463,3343,103,127,541,8191]),(37,131071,1208925819614629174706176,[131071,7933,3343,103,127,541,8191]),(39,8191,4611686018427387904,[8191,3343,103,127,541,3967]),(40,4327,35184372088832,[4327,127,31,103,3343]),(42,823,1099511627776,[823,127,31,19,11,271]),(42,607,4398046511104,[607,127,31,11,103,271])]
private theorem valid202 : Valid 43 271 137438953472 [271,103,11,19,31,127] := by
  refine checkTree_sound (cuts := cuts202) ?_ cert202 43 271 137438953472 [271,103,11,19,31,127] (by decide +kernel)
  intro s hs
  simp only [cuts202, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid159
  · exact valid160
  · exact valid161
  · exact valid162
  · exact valid163
  · exact valid164
  · exact valid165
  · exact valid201

private def cert203 : Cert := P 373 16 [P 607 24 [G 542 64],P 823 8 [P 991 24 [G 824 64],P 991 16 [P 3967 8 [P 7927 8 [P 8191 32 [G 7928 64],P 7927 32 [P 9661 32 [P 9661 32 [P 13183 32 [P 18127 32 [G 13184 64,G 16382 64]]],P 13183 32 [G 9662 64]]]],N 8191 6 [P 8191 24 [G 7934 64,P 106303 2 [P 126943 2 [G 9662 64,P 190387 2 [P 190387 16 [P 524287 16 [P 1236727 8 [G 524288 64]],N 524287 16 [P 1236727 8 [G 524288 64]],P 524287 16 [P 1685503 6 [G 524288 64],P 4194271 2 [B,G 524288 64],P 1236727 8 [P 67108351 6 [G 33554167 64,B,B,B],P 1685503 16 [P 1685503 32 [P 2473453 32 [P 4194271 24 [G 2473454 64]]],G 1236728 64]]]],G 144848 64,G 154592 64,B,P 190387 32 [G 154592 64,P 524287 16 [G 154592 64]],B],P 262111 2 [B,G 190388 64,G 144848 64,P 190387 32 [P 262111 32 [G 190388 64],P 262111 32 [G 154592 64],P 262111 32 [G 190388 64,P 262111 32 [P 524287 16 [P 1236727 12 [P 1236727 24 [P 1236727 24 [P 4194271 16 [P 4194271 16 [P 16248703 8 [G 4194272 64]]]]],G 524288 64]]],P 262111 32 [P 524287 16 [P 1236727 12 [P 1236727 24 [P 1236727 24 [P 1685503 32 [P 2473453 32 [G 1685504 64]]]],G 524288 64]]]]],G 154592 64,B,P 190387 32 [P 262111 32 [G 190388 64],P 262111 32 [G 154592 64]]]],P 63463 8 [P 63463 8 [M 106303 850424 24 [0,0,237,153,0,0] [L 63464 4061696 24 [0,0,17,299,0,0]]]],G 8192 64],C 0],B,G 4832 64,P 8191 32 [P 9661 32 [P 16381 32 [P 63487 8 [G 16382 64]]]]]],P 3967 12 [G 992 64]]],P 991 8 [P 1087 32 [P 1213 32 [P 1213 32 [P 7927 8 [G 1214 64]],P 3967 16 [G 1214 64]],P 1213 32 [G 1088 64]],B,P 991 24 [P 3967 12 [G 992 64],P 3967 8 [G 1214 64,P 7927 8 [N 76837 1 [G 26162 64,G 13184 64,G 47744 64,P 76837 6 [G 47744 64,N 131071 12 [P 524287 6 [P 1674271 4 [G 524288 64]],N 524287 4 [G 381944 64,B,P 4194271 2 [P 4194271 4 [B],P 4194271 8 [G 1048574 64]]]],B,B],C 1]],P 7873 6 [P 8191 24 [P 19423 24 [P 19423 24 [G 16382 64]]],B,B]]],C 2,G 824 64]]
private def cuts203 : List State := [(39,4831,562949953421312,[4831,823,11,541,3967]),(39,8191,288230376151711744,[8191,991,373,103,127,1213]),(43,271,137438953472,[271,103,11,19,31,127])]
private theorem valid203 : Valid 45 103 67108864 [103,11,17,19,31] := by
  refine checkTree_sound (cuts := cuts203) ?_ cert203 45 103 67108864 [103,11,17,19,31] (by decide +kernel)
  intro s hs
  simp only [cuts203, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid127
  · exact valid128
  · exact valid202

private def cert204 : Cert := P 63487 8 [G 16382 64,P 131071 4 [P 131071 32 [G 113084 64],G 113084 64,B],N 524287 1 [G 320378 64,G 269792 64,P 524287 8 [P 524287 24 [P 2288287 12 [G 524288 64],P 3405823 6 [P 3405823 8 [P 3405823 8 [G 1048574 64]],G 524288 64]],G 418304 64,P 1048447 8 [P 3405823 6 [P 3405823 16 [P 4194271 24 [P 34532863 6 [G 4194272 64]]],P 16777183 32 [B,P 34532863 6 [G 33554168 64,P 54493183 16 [G 34532864 64,P 54493183 32 [P 1073733343 2 [G 108973064 64,G 1073733343 32]]]],P 67108351 3 [G 34532864 64,B,P 1104916753 12 [G 67108352 64,B]],B]],P 6692863 32 [B,B,P 9960217 12 [P 34532863 6 [G 33554168 64,P 34532863 16 [P 1073733343 2 [G 34532864 64]]]],M 6692863 214171616 30 [0,22,300,72,52,0] [P 23201767 8 [G 9960218 64,G 6692864 64]],L 4194272 268433408 30 [56,31,304,76,54,0],B],P 2288287 12 [M 3405823 54493168 30 [0,473,591,352,14,0,23] [G 2288288 64],P 3405823 16 [P 4194271 24 [G 2288288 64,G 3405824 64],G 2288288 64,P 6692863 8 [P 34532863 4 [P 34532863 6 [G 33554168 64]],P 6692863 32 [P 23201767 8 [G 6692864 64]],G 4194272 64,P 10869367 12 [P 36612607 6 [P 39845887 32 [G 36612608 64,P 54493183 32 [P 73225213 32 [G 73225213 32],G 39845888 64]],P 39845887 32 [P 54493183 32 [G 39845888 64]],G 34532864 64,P 2147477503 4 [G 34532864 64,P 1073733343 2 [B]],B],B,N 214170013 1 [P 67108351 16 [P 742456543 3 [P 742456543 4 [G 536866808 64]]],P 67108351 32 [N 2147477503 1 [G 67108352 64]],B,G 39845888 64,G 67108352 64,B],G 6692864 64]]]]]],G 418304 64,G 262112 64,B,P 320377 24 [P 418303 32 [G 320378 64,P 524221 32 [P 524287 32 [G 524222 64]]],G 269792 64]]]
private theorem valid204 : Valid 43 8191 35184372088832 [8191,43,17,19,31,1663] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert204 43 8191 35184372088832 [8191,43,17,19,31,1663] (by decide +kernel)

private def cert205 : Cert := P 8191 24 [P 14143 32 [G 8192 64],P 10333 32 [P 103141 3 [P 63463 8 [N 572311 1 [P 2289247 24 [P 18313951 2 [G 1144622 64],P 16777183 2 [P 21161983 3 [B],G 2289248 64,B],B],G 524288 64,P 572311 12 [G 524288 64]],B],G 10334 64,P 103141 4 [G 16382 64,N 572311 1 [G 412568 64,P 524287 12 [P 524287 24 [P 1048447 24 [P 1048573 32 [P 2096893 32 [G 1048574 64]]],P 21161983 12 [N 21161983 1 [P 16777183 2 [B]],N 21161983 1 [P 21161983 32 [B],P 21161983 32 [P 113724997 8 [U 21161984 64],B]],G 524288 64]],N 524287 24 [G 524222 64],P 1048447 8 [P 4194271 3 [B,B],P 4194271 32 [B,B,B,B],P 1048573 32 [P 2096893 32 [G 2096893 32]]]],P 524287 12 [P 524287 24 [G 524222 64],P 572311 12 [P 2289247 6 [P 4194271 6 [P 4578493 32 [G 4194272 64],B,B],P 4194271 8 [G 4194271 16],P 4194271 8 [P 13631383 4 [P 21161983 6 [B,B,G 16248704 64],G 4194272 64],P 4578493 32 [G 4194272 64],B]],P 1048573 32 [G 851864 64,P 2096893 32 [G 1048574 64],P 1144621 32 [P 2096893 32 [P 4194271 16 [P 4194271 16 [P 16248703 8 [P 33554167 8 [P 33554167 24 [G 33554167 64],G 21161984 64]]],G 2096894 64],P 4194271 16 [G 2096894 64]],G 1048574 64]]]],G 262112 64,B,G 524288 64,M 412567 6601072 24 [3,27,71,11,0,0] [P 524287 24 [P 572311 32 [G 524288 64],P 524287 32 [G 524222 64]]]]]],P 10333 32 [P 63463 8 [G 16382 64,P 71551 8 [G 63464 64,N 682237 1 [P 1015423 64 [P 16777183 2 [G 1048574 64,P 8123383 8 [B]],B],P 4579327 16 [G 888638 64,B,B,B],G 524288 64,P 682237 12 [L 524288 33554432 30 [1984,0,3019,0,2050,37,448]]]]]],P 16381 32 [G 10334 64]],P 14143 24 [P 14143 32 [P 63463 8 [G 16382 64,P 63463 12 [P 113143 8 [P 131071 24 [G 113144 64]]]]],G 8192 64]]
private theorem valid205 : Valid 44 3967 4294967296 [3967,19,17,13,43] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert205 44 3967 4294967296 [3967,19,17,13,43] (by decide +kernel)

private def cert206 : Cert := P 8191 16 [B,P 8431 32 [G 8192 64],B,N 63487 1 [G 8432 64,G 10664 64,P 418303 24 [P 1114111 6 [P 1114111 24 [P 1114111 24 [P 3405823 16 [P 3405823 16 [G 2228222 64]]]],G 524288 64,P 19450447 32 [P 259979263 24 [B,B,U 174673568 64,B,G 173909888 64,B,P 2147483647 2 [G 259979264 64],B,B,P 2147483647 32 [P 4159668223 24 [G 2147483648 64],B,P 83973302143 8 [G 2147483648 64],B],B,B,B,B,B],P 39845887 16 [P 54493183 16 [G 39845888 64]],P 17825791 32 [P 67108351 12 [P 142606327 8 [G 67108352 64]]],P 54493183 6 [B,P 67108351 12 [B,P 142605247 24 [G 67108352 64]],P 142606327 8 [G 67108352 64,P 142606327 24 [P 259979263 16 [P 536866807 16 [G 259979264 64]]]]],B,B,P 67108351 4 [P 174673567 12 [G 67108352 64,P 174673567 16 [P 536866807 8 [G 174673568 64,G 259979264 64]]],B,P 1743768583 8 [B,B,B,B],P 73225213 32 [P 259979263 16 [P 536866807 8 [G 259979264 64]],P 259979263 8 [N 4159668223 1 [G 536866808 64,B,N 21676158463 1 [B,B],G 2147483648 64],P 2147483647 2 [G 2147483647 64]]],G 54493184 64],P 54493183 8 [P 69056983 8 [P 536866807 8 [G 69056984 64]],P 67108351 32 [G 67108351 32],G 39845888 64],G 17825792 64,B,B,P 19450447 32 [P 39845887 24 [P 67108351 32 [G 39845888 64]]],B]],B,B,B,P 602983 12 [P 904663 24 [P 2031103 16 [G 1048574 64,P 2031103 24 [P 7237303 8 [N 2147477503 1 [G 2147477503 6,B]]]]],B,P 1048573 32 [P 1048573 32 [P 7237303 8 [G 1048574 64]],G 904664 64],B],P 602983 12 [P 1114111 24 [P 2031103 16 [P 2031103 32 [P 3405823 16 [G 2228222 64,P 4194271 24 [G 3405824 64,P 4194271 32 [P 16248823 12 [G 4194272 64]]]]],P 2228221 32 [G 2031104 64]]],P 1114111 24 [G 1048574 64,P 1114111 32 [G 1048574 64]]],B],P 131071 2 [B,B,B,G 63488 64,B],P 63487 4 [B,B],C 0],B,P 10333 32 [P 10333 32 [P 16381 32 [G 10334 64]],G 8192 64],P 63487 24 [N 109051903 1 [B,B,B,B,B],B,B,B,B],B,B,B,B,B,C 1,B,B,B]
private def cuts206 : List State := [(43,8191,35184372088832,[8191,43,17,19,31,1663]),(44,3967,4294967296,[3967,19,17,13,43])]
private theorem valid206 : Valid 45 43 33554432 [43,13,17,19,31] := by
  refine checkTree_sound (cuts := cuts206) ?_ cert206 45 43 33554432 [43,13,17,19,31] (by decide +kernel)
  intro s hs
  simp only [cuts206, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact valid204
  · exact valid205

private def cert207 : Cert := P 373 16 [P 571 24 [G 542 64],P 571 16 [G 374 64,P 991 16 [P 1663 16 [G 992 64,P 4327 8 [P 4567 32 [G 4328 64],P 4831 12 [P 7927 32 [P 8191 32 [P 9133 32 [G 8192 64],P 9133 32 [P 9661 32 [P 73063 8 [G 9662 64],P 16381 32 [P 131071 4 [U 16382 64],P 73063 8 [P 1048447 16 [M 1099057 13188684 24 [0,26,0,25,0,0] [P 2013457 16 [N 705871303 1 [G 1169024 64],G 1169024 64,P 16777183 32 [B,B,B,B]],P 2013457 16 [P 2013457 32 [P 9352183 8 [P 83606293 32 [G 35446784 64,B]],N 705871303 1 [B]],P 16777183 4 [G 1169024 64],P 9352183 8 [G 2013458 64]]],B,B,M 1048573 33554336 24 [31,27,0,28,0,0,0] [M 1099057 35169824 24 [16,0,0,29,0,28,2] [P 1169023 32 [G 1099058 64]]],P 17584927 16 [P 33554167 8 [G 17584928 64],B,B,B,B,B,B]],P 131071 6 [P 154591 24 [G 131072 64]]]]],P 16381 32 [P 16381 32 [P 73063 8 [G 16382 64]],G 9662 64]]],P 8191 32 [G 7928 64]],P 7927 32 [P 9133 32 [P 9133 32 [P 9661 32 [P 16381 32 [G 9662 64]]],P 9661 32 [G 9134 64]]]]]],G 572 64]]]
private theorem valid207 : Valid 45 127 1073741824 [127,11,13,17,19,31] :=
  checkTree_sound (cuts := []) (fun _ h => by cases h) cert207 45 127 1073741824 [127,11,13,17,19,31] (by decide +kernel)

private def cert208 : Cert := P 271 24 [P 883 8 [P 883 32 [P 1213 32 [G 884 64,P 1663 32 [G 1214 64]],P 1087 32 [P 4567 8 [G 1214 64,P 4567 12 [P 15583 4 [P 15583 16 [P 73063 8 [P 524287 24 [N 149633023 1 [U 1994624 64,B,B],P 1169023 6 [P 1169023 24 [G 1048574 64]]]],P 131071 4 [P 1181461 24 [P 1181461 24 [G 1048574 64],B],P 1994623 32 [N 37412863 1 [G 2096894 64,P 37412863 3 [G 37412863 32]],B,B,P 37412863 32 [P 142335121 6 [P 635961343 3 [N 4788846463 1 [G 2147483648 64]],B,G 79485464 64],B,P 142335121 8 [P 635961343 3 [G 142457864 64]],B,B],B],B]],P 16381 32 [G 15584 64]]]]]],P 1087 32 [P 1213 32 [P 1951 32 [G 1214 64]]],P 1663 12 [P 1663 16 [P 1951 32 [G 1664 64]],P 1663 16 [P 8191 4 [P 9697 8 [B,P 16381 32 [P 16381 32 [P 131071 6 [U 16382 64]],G 15584 64]],G 1664 64]]],B,C 0,B,P 1213 32 [G 884 64,G 1088 64],N 10267 1 [P 9151 32 [G 6344 64,P 9661 32 [P 9721 32 [P 16381 32 [P 19441 32 [G 16382 64]]]],L 8192 524288 20 [124,0,221,0,63,213]],G 4862 64,B,B,P 86371 24 [G 42944 64,B,B,M 106303 1700848 24 [0,276,35,0,0] [G 86372 64,N 524287 4 [G 131072 64]],B,G 36608 64,B,B,B,B,B],B,G 9152 64,P 10267 12 [P 9661 32 [P 16381 32 [P 31231 16 [P 131071 6 [G 31232 64]]]],G 8192 64],B,G 6344 64,C 1,M 8191 131056 16 [0,0,10,0] [P 9661 32 [P 16381 32 [G 14144 64,P 16381 32 [P 113143 8 [G 16382 64]]]]],C 2,B,G 8192 64],B],G 152 64,B,C 3,C 4,C 5,C 6]
private def cuts208 : List State := [(44,271,268435456,[271,19,13,11,61]),(43,1663,17179869184,[1663,61,11,17,151]),(43,1951,4294967296,[1951,11,13,17,151]),(45,67,33554432,[67,11,13,19,31]),(45,103,67108864,[103,11,17,19,31]),(45,43,33554432,[43,13,17,19,31]),(45,127,1073741824,[127,11,13,17,19,31])]
private theorem valid208 : Valid 46 31 8388608 [31,19,17,13,11] := by
  refine checkTree_sound (cuts := cuts208) ?_ cert208 46 31 8388608 [31,19,17,13,11] (by decide +kernel)
  intro s hs
  simp only [cuts208, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid44
  · exact valid45
  · exact valid50
  · exact valid125
  · exact valid203
  · exact valid206
  · exact valid207

private def cert209 : Cert := P 127 64 [P 151 32 [P 151 32 [P 607 12 [P 4831 2 [P 5503 24 [P 8191 32 [P 9661 32 [G 8192 64]]],P 20233 2 [P 20233 16 [P 262111 32 [B,P 524287 12 [P 524287 24 [P 882247 32 [G 524288 64]],P 1048447 8 [P 4194271 3 [B,G 3528992 64,P 67108351 12 [B,G 67108351 6],B],G 882248 64,P 3528991 8 [G 1048574 64,P 4194271 12 [P 4194271 12 [P 6647623 16 [P 16777183 12 [G 6647624 64]],N 67108351 1 [B,G 67108351 6,B]],G 1048574 64],P 3528991 16 [G 2096894 64,P 4194271 16 [G 3528992 64,P 6647623 16 [G 4194272 64,P 6647623 32 [P 28231927 8 [G 6647624 64]]]]]]]],B,B,P 441127 16 [P 524287 24 [L 524222 33550208 30 [0,448,54,286,0,2032],P 882253 32 [P 882253 32 [P 1048573 32 [G 882254 64]],G 524288 64]]]]],B,P 34303 8 [M 283111 9059552 24 [0,111,0,0] [P 882247 8 [P 1048573 32 [G 882248 64],B],B,P 1132447 6 [P 882253 32 [P 1048573 32 [P 4194271 12 [G 1048574 64]]],P 4194271 4 [P 4194271 8 [G 1048574 64]],G 524288 64]],B,B],P 20233 24 [G 16382 64]]],P 13183 32 [B,B,B,P 34303 8 [P 52321 32 [P 131071 16 [P 274423 12 [G 131072 64]]],P 131071 6 [P 500953 8 [G 131072 64],N 524287 4 [P 1397761 12 [P 1397761 16 [P 1397761 24 [P 2195383 24 [P 2795521 32 [P 4007623 32 [P 5591041 32 [G 4007624 64]]]]]],G 524288 64],G 500954 64,P 1397761 6 [P 4194271 6 [G 4007624 64,P 44728351 2 [P 89456671 2 [B,P 89456671 32 [G 67108352 64],B,G 67108352 64,B],G 4194272 64,P 44728351 4 [B]],B],B,P 4194271 8 [P 20856223 3 [P 106229911 32 [P 1073733343 2 [G 1073733343 6,G 139407392 64,B,B],B,N 2147477503 1 [P 2885156863 24 [P 2885156863 32 [P 8922072703 12 [G 2885156864 64]],G 2147483648 64],B],N 1431308287 1 [G 139407392 64],B],G 13393928 64,B,B],P 16777183 4 [P 39845887 4 [B,P 67108351 16 [P 89456671 12 [G 67108352 64],G 39845888 64],G 20856224 64,B],P 20856223 12 [G 16777184 64]],G 3348482 64]]]],B],B,C 0]],P 607 12 [P 1741 4 [G 1118 64,G 1664 64]]],P 271 24 [G 152 64,P 271 24 [P 823 8 [P 823 16 [P 4327 8 [G 824 64]]]]],G 128 64],G 104 64,P 127 64 [P 151 32 [G 128 64]],C 1,C 2]
private def cuts209 : List State := [(42,8191,35184372088832,[8191,103,43,19,67,127]),(46,37,524288,[37,17,13,11]),(46,31,8388608,[31,19,17,13,11])]
private theorem valid209 : Valid 47 19 262144 [11,13,17,19] := by
  refine checkTree_sound (cuts := cuts209) ?_ cert209 47 19 262144 [11,13,17,19] (by decide +kernel)
  intro s hs
  simp only [cuts209, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact valid0
  · exact valid9
  · exact valid208


end Erdos1052Cert

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact Erdos1052Cert.valid_implies_H1 Erdos1052Cert.valid209
