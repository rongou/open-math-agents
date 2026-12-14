import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Busy Beaver BB(4) reduction step H3

Proof of `OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3` combining
holeA 0 and holeA 1 branches.
-/

/- Split hole-2 single-hole FAR search by the free blank write bit `a`. -/
-- Credit: @pageman

namespace OMA.BB4HoleS2

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Machine4 := Machine Symbol State

structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move

def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def startPos : Position := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : startPos.view = Machine.init [] := rfl

def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

structure Certificate where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate) := Option (State × Fin cert.dfa.size)

def nodeId (cert : Certificate) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edgeRow (cert : Certificate) (p : Node cert) (a : Symbol) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * nodeId cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

def Certificate.edge (cert : Certificate) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)

theorem edge_none (cert : Certificate) (a : Symbol) (q : Node cert) :
    cert.edge none a q = q.isNone := by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [nodeId]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId, hne]

def Certificate.onBlank (cert : Certificate) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

def unpack (val : ℕ) : Certificate :=
  let extra := val / 2 % 16
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 32 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 32 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : Certificate) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

def checkBlank (cert : Certificate) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (nodes cert).all fun q => !row.testBit (nodeId cert q) || cert.onBlank q
      else true

def checkAt (tb : Table) (cert : Certificate) (q : State) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  let pRow := cert.edgeRow p a
  match tb.get q a with
  | none => pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow := cert.edgeRow (some (m.state, l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow := cert.edgeRow s m.write
              (nodes cert).all fun t => !swRow.testBit (nodeId cert t) || pRow.testBit (nodeId cert t)
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state, cert.dfa.next m.write l)))

def checkMachine (tb : Table) (cert : Certificate) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

def checkCertificate (tb : Table) (val : ℕ) : Bool :=
  let C := unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

def CertProp (N : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, N q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

section CertSound
open Classical in
private def stepSubset (cert : Certificate) (a : Symbol) (B : Node cert → Bool) : Node cert → Bool :=
  fun p => decide (p = none ∨ ∃ q : Node cert, B q = true ∧ cert.edge p a q = true)

private theorem stepSubset_mono {cert : Certificate} {a : Symbol} {B₁ B₂ : Node cert → Bool}
    (hle : ∀ p, B₁ p = true → B₂ p = true) :
    ∀ p, stepSubset cert a B₁ p = true → stepSubset cert a B₂ p = true := by
  intro p hp
  simp only [stepSubset, decide_eq_true_eq] at hp ⊢
  rcases hp with rfl | ⟨q, hq, he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q, hle q hq, he⟩

private theorem iter_fixpoint {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → (α → Bool))
    (hmono : ∀ B₁ B₂, (∀ p, B₁ p = true → B₂ p = true) → ∀ p, f B₁ p = true → f B₂ p = true) :
    let B := f^[Fintype.card α] (fun _ => false)
    f B = B := by
  have hle_step : ∀ k p, (f^[k] (fun _ => false)) p = true → (f^[k + 1] (fun _ => false)) p = true := by
    intro k
    induction k with
    | zero => intro p hp; simp at hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp ⊢
      exact hmono _ _ ih p hp
  have hcard_le : ∀ k, (Finset.univ.filter fun p => (f^[k] (fun _ => false)) p = true).card ≤ Fintype.card α :=
    fun k => Finset.card_filter_le _ _ |>.trans (by simp)
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card α,
      k ≤ (Finset.univ.filter fun p => (f^[k] (fun _ => false)) p = true).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ Fintype.card α := Nat.le_of_succ_le hk
      have ihk := ih hk'
      have hne_k : f^[k] (fun _ => false) ≠ f^[k + 1] (fun _ => false) := by
        intro heq
        apply hne
        have heq' : f (f^[k] (fun _ => false)) = f^[k] (fun _ => false) := by
          simpa [Function.iterate_succ_apply'] using heq.symm
        have hstay : ∀ m, f^[k + m] (fun _ => false) = f^[k] (fun _ => false) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
            exact heq'
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk'
        have h1 : f^[Fintype.card α] (fun _ => false) = f^[k] (fun _ => false) := by
          rw [hd]; exact hstay d
        have h2 : f^[Fintype.card α + 1] (fun _ => false) = f^[k] (fun _ => false) := by
          rw [hd, Nat.add_assoc]; exact hstay (d + 1)
        change f (f^[Fintype.card α] (fun _ => false)) = f^[Fintype.card α] (fun _ => false)
        rw [← Function.iterate_succ_apply' f (Fintype.card α), h1, h2]
      have hex : ∃ p, (f^[k] (fun _ => false)) p = false ∧ (f^[k + 1] (fun _ => false)) p = true := by
        by_contra hall
        push Not at hall
        apply hne_k
        funext p
        cases hpk : (f^[k] (fun _ => false)) p
        · cases hpk1 : (f^[k + 1] (fun _ => false)) p
          · rfl
          · exact absurd hpk1 (by simp [hall p hpk])
        · exact (hle_step k p hpk).symm
      obtain ⟨p, hp0, hp1⟩ := hex
      have hsub : (Finset.univ.filter fun q => (f^[k] (fun _ => false)) q = true) ⊂
          (Finset.univ.filter fun q => (f^[k + 1] (fun _ => false)) q = true) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp1,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp0]; exact Bool.false_ne_true⟩
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hle_step k q hq
      have hlt := Finset.card_lt_card hsub
      omega
  have hfull := hstrict (Fintype.card α) (le_refl _)
  have hle_full := hcard_le (Fintype.card α)
  have heq_card : (Finset.univ.filter fun p => (f^[Fintype.card α] (fun _ => false)) p = true).card = Fintype.card α :=
    le_antisymm hle_full hfull
  have hall_true : ∀ p, (f^[Fintype.card α] (fun _ => false)) p = true := by
    have hset := Finset.eq_univ_of_card _ (by simpa using heq_card)
    intro p
    have hp : p ∈ Finset.univ.filter fun q => (f^[Fintype.card α] (fun _ => false)) q = true := by
      rw [hset]; exact Finset.mem_univ p
    simpa using hp
  apply hne
  funext p
  change f (f^[Fintype.card α] (fun _ => false)) p = f^[Fintype.card α] (fun _ => false) p
  have hp' := hle_step (Fintype.card α) p (hall_true p)
  rw [Function.iterate_succ_apply'] at hp'
  rw [hall_true p, hp']

private theorem fixpoint_sub_onBlank {cert : Certificate} (hb : checkBlank cert = true) :
    let B := (stepSubset cert 0)^[Fintype.card (Node cert)] (fun _ => false)
    ∀ p, B p = true → cert.onBlank p = false := by
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨_, hsink⟩, hclosure⟩ := hb
  intro B p hp
  have hstep : ∀ (C : Node cert → Bool), (∀ q, C q = true → cert.onBlank q = false) →
      ∀ q, stepSubset cert 0 C q = true → cert.onBlank q = false := by
    intro C hC q hq
    simp only [stepSubset, decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨r, hr, he⟩
    · exact hsink
    · have hr0 := hC r hr
      cases hqb : cert.onBlank q
      · rfl
      · have ht := allNodes hclosure q
        simp only [hqb, if_true] at ht
        have hn := allNodes ht r
        have he0 : (cert.edgeRow q 0).testBit (nodeId cert r) = true := he
        simp [he0, hr0] at hn
  have hind : ∀ k q, ((stepSubset cert 0)^[k] (fun _ => false)) q = true → cert.onBlank q = false := by
    intro k
    induction k with
    | zero => intro q hq; simp at hq
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      exact hstep _ ih q hq
  exact hind _ p hp

private theorem cert_of_unflipped {N : Machine4} {tb : Table} {cert : Certificate}
    (hm : Matches N tb) (hb : checkBlank cert = true) (hc : checkMachine tb cert = true) :
    CertProp N := by
  classical
  have hstart_blank : cert.onBlank (some (0, 0)) = true := by
    simp only [checkBlank, Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B := (stepSubset cert 0)^[Fintype.card (Node cert)] (fun _ => false)
  have hBfix : stepSubset cert 0 B = B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h => stepSubset_mono h)
  have hBsub : ∀ p, B p = true → cert.onBlank p = false := fixpoint_sub_onBlank hb
  have hB00 : B (some (0, 0)) = false := by
    cases h : B (some (0, 0))
    · rfl
    · have := hBsub (some (0, 0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E := Fintype.equivFin (Node cert → Bool)
  let n := cert.dfa.size
  let m := Fintype.card (Node cert → Bool)
  let x : Fin n := ⟨0, Nat.succ_pos _⟩
  let y : Fin m := E B
  let L : Fin 2 → Fin n → Fin n := cert.dfa.next
  let R : Fin 2 → Fin m → Fin m := fun a j => E (stepSubset cert a (E.symm j))
  let S : Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j => decide (∀ u : Node cert, (E.symm j) u = true → cert.edge (some (q, i)) a u = false)
  refine ⟨n, m, x, y, L, R, S, ?_, ?_, ?_, ?_⟩
  · exact cert.dfa.blank
  · simp [R, y, Equiv.symm_apply_apply, hBfix]
  · simp only [S, y, Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1 : cert.edge (some ((0 : State), x)) 0 u = true := by
      cases h : cert.edge (some ((0 : State), x)) 0 u
      · exact absurd h he
      · rfl
    have h00 : stepSubset cert 0 B (some (0, 0)) = true := by
      simp only [stepSubset, decide_eq_true_eq]; exact Or.inr ⟨u, hu, he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S, R, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
    let l : Fin n := L s i
    let Bj : Node cert → Bool := stepSubset cert t (E.symm j)
    have hBnone : Bj none = true := by simp [Bj, stepSubset]
    have hchk := allFin (allFin (allFin hc q) a) l
    simp only [checkAt] at hchk
    cases hget : tb.get q a with
    | none =>
      simp only [hget] at hchk
      have he : cert.edge (some (q, l)) a none = true := hchk
      have hf := hS none hBnone; rw [he] at hf; exact Bool.noConfusion hf
    | some mv =>
      simp only [hget] at hchk
      refine ⟨mv.state, mv.write, if mv.left then .left else .right, ?_, ?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft : mv.left with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1 : cert.edge (some (mv.state, L mv.write l)) t u = true := by
            cases h : cert.edge (some (mv.state, L mv.write l)) t u
            · exact absurd h he_step
            · rfl
          have huBj : Bj (some (mv.state, L mv.write l)) = true := by
            simp only [Bj, stepSubset, decide_eq_true_eq]
            exact Or.inr ⟨u, hu, he_step1⟩
          simp only [hleft, Bool.false_eq_true, ↓reduceIte] at hchk
          have he_q : cert.edge (some (q, l)) a (some (mv.state, L mv.write l)) = true := hchk
          have hf := hS _ huBj; rw [he_q] at hf; exact Bool.noConfusion hf
        | true =>
          simp only [↓reduceIte, S, R, Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1 : cert.edge (some (mv.state, i)) s u' = true := by
            cases h : cert.edge (some (mv.state, i)) s u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset, decide_eq_true_eq] at hu'
          have hex : ∃ z : Node cert, Bj z = true ∧ cert.edge u' mv.write z = true := by
            rcases hu' with rfl | ⟨z, hz, hez⟩
            · exact ⟨none, hBnone, by simp [edge_none]⟩
            · exact ⟨z, by simp only [Bj, stepSubset, decide_eq_true_eq]; exact hz, hez⟩
          obtain ⟨z, hzBj, hez⟩ := hex
          simp only [hleft, ↓reduceIte] at hchk
          have h1 := allFin (allFin hchk i) s
          have hbeq : Nat.beq (cert.dfa.next s i).val l.val = true := by
            simp [l, L]
          simp only [hbeq, ↓reduceIte] at h1
          have h2 := allNodes h1 u'
          have he_u'' : (cert.edgeRow (some (mv.state, i)) s).testBit (nodeId cert u') = true := he_u'1
          simp only [he_u'', ↓reduceIte] at h2
          have h3 := allNodes h2 z
          have hez' : (cert.edgeRow u' mv.write).testBit (nodeId cert z) = true := hez
          simp only [hez', Bool.not_true, Bool.false_or] at h3
          have hf := hS z hzBj; change cert.edge (some (q, L s i)) a z = true at h3; rw [h3] at hf; exact Bool.noConfusion hf

private theorem cert_of_flipped {N : Machine4} {tb : Table} {cert : Certificate}
    (hm : Matches N tb) (hb : checkBlank cert = true) (hc : checkMachine tb.flip cert = true) :
    CertProp N := by
  classical
  have hstart_blank : cert.onBlank (some (0, 0)) = true := by
    simp only [checkBlank, Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B := (stepSubset cert 0)^[Fintype.card (Node cert)] (fun _ => false)
  have hBfix : stepSubset cert 0 B = B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h => stepSubset_mono h)
  have hBsub : ∀ p, B p = true → cert.onBlank p = false := fixpoint_sub_onBlank hb
  have hB00 : B (some (0, 0)) = false := by
    cases h : B (some (0, 0))
    · rfl
    · have := hBsub (some (0, 0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E := Fintype.equivFin (Node cert → Bool)
  let n := Fintype.card (Node cert → Bool)
  let m := cert.dfa.size
  let x : Fin n := E B
  let y : Fin m := ⟨0, Nat.succ_pos _⟩
  let L : Fin 2 → Fin n → Fin n := fun a i => E (stepSubset cert a (E.symm i))
  let R : Fin 2 → Fin m → Fin m := cert.dfa.next
  let S : Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j => decide (∀ u : Node cert, (E.symm i) u = true → cert.edge (some (q, j)) a u = false)
  refine ⟨n, m, x, y, L, R, S, ?_, ?_, ?_, ?_⟩
  · simp [L, x, Equiv.symm_apply_apply, hBfix]
  · exact cert.dfa.blank
  · simp only [S, x, Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1 : cert.edge (some ((0 : State), y)) 0 u = true := by
      cases h : cert.edge (some ((0 : State), y)) 0 u
      · exact absurd h he
      · rfl
    have h00 : stepSubset cert 0 B (some (0, 0)) = true := by
      simp only [stepSubset, decide_eq_true_eq]; exact Or.inr ⟨u, hu, he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S, L, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
    let Bi : Node cert → Bool := stepSubset cert s (E.symm i)
    let r' : Fin m := R t j
    have hBnone : Bi none = true := by simp [Bi, stepSubset]
    have hchk := allFin (allFin (allFin hc q) a) r'
    simp only [checkAt, Table.get_flip] at hchk
    cases hget : tb.get q a with
    | none =>
      simp only [hget, Option.map_none] at hchk
      have he : cert.edge (some (q, r')) a none = true := hchk
      have hf := hS none hBnone; rw [he] at hf; exact Bool.noConfusion hf
    | some mv =>
      simp only [hget, Option.map_some] at hchk
      refine ⟨mv.state, mv.write, if mv.left then .left else .right, ?_, ?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft : mv.left with
        | true =>
          simp only [↓reduceIte, S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1 : cert.edge (some (mv.state, R mv.write r')) s u = true := by
            cases h : cert.edge (some (mv.state, R mv.write r')) s u
            · exact absurd h he_step
            · rfl
          have huBi : Bi (some (mv.state, R mv.write r')) = true := by
            simp only [Bi, stepSubset, decide_eq_true_eq]
            exact Or.inr ⟨u, hu, he_step1⟩
          simp only [Move.flip, hleft, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have he_q : cert.edge (some (q, r')) a (some (mv.state, R mv.write r')) = true := hchk
          have hf := hS _ huBi; rw [he_q] at hf; exact Bool.noConfusion hf
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, S, L, Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1 : cert.edge (some (mv.state, j)) t u' = true := by
            cases h : cert.edge (some (mv.state, j)) t u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset, decide_eq_true_eq] at hu'
          have hex : ∃ z : Node cert, Bi z = true ∧ cert.edge u' mv.write z = true := by
            rcases hu' with rfl | ⟨z, hz, hez⟩
            · exact ⟨none, hBnone, by simp [edge_none]⟩
            · exact ⟨z, by simp only [Bi, stepSubset, decide_eq_true_eq]; exact hz, hez⟩
          obtain ⟨z, hzBi, hez⟩ := hex
          simp only [Move.flip, hleft, Bool.not_false, ↓reduceIte] at hchk
          have h1 := allFin (allFin hchk j) t
          have hbeq : Nat.beq (cert.dfa.next t j).val r'.val = true := by
            simp [r', R]
          simp only [hbeq, ↓reduceIte] at h1
          have h2 := allNodes h1 u'
          have he_u'' : (cert.edgeRow (some (mv.state, j)) t).testBit (nodeId cert u') = true := he_u'1
          simp only [he_u'', ↓reduceIte] at h2
          have h3 := allNodes h2 z
          have hez' : (cert.edgeRow u' mv.write).testBit (nodeId cert z) = true := hez
          simp only [hez', Bool.not_true, Bool.false_or] at h3
          have hf := hS z hzBi; change cert.edge (some (q, R t j)) a z = true at h3; rw [h3] at hf; exact Bool.noConfusion hf

theorem cert_of_checkCertificate {N : Machine4} {tb : Table} {val : ℕ}
    (hm : Matches N tb) (h : checkCertificate tb val = true) : CertProp N := by
  unfold checkCertificate at h
  have ⟨hb, hcm⟩ := Bool.and_eq_true_iff.mp h
  split at hcm
  · exact cert_of_flipped hm hb hcm
  · exact cert_of_unflipped hm hb hcm
end CertSound

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepRes where
  | halted11
  | done
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : Position) (step : ℕ)

def stepLoop (tb : Table) : ℕ → Position → ℕ → StepRes
  | 0, _, _ => .done
  | rem + 1, cur, step =>
    match tb.get cur.state cur.head with
    | none =>
      if Nat.beq cur.state.val 2 && Nat.beq cur.head.val 1 then .halted11
      else .missing cur.state cur.head (rem + 1) cur step
    | some m => stepLoop tb rem (cur.move m) (step + 1)

def checkMoves (f : Move → List ℕ → Option (List ℕ)) : List Move → List ℕ → Option (List ℕ)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => checkMoves f ms rest

def checkTree : ℕ → Table → ℕ → Position → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | holesLeft + 1, tb, rem, cur, step, certs =>
    match stepLoop tb rem cur step with
    | .halted11 => some certs
    | .done =>
      match certs with
      | [] => none
      | v :: rest => if checkCertificate tb v then some rest else none
    | .missing q a rem' cur' step' =>
      if Nat.beq holesLeft 0 then none
      else checkMoves (fun m rest => checkTree holesLeft (tb.set q a m) rem' cur' step' rest) moves16 certs

theorem checkMoves_each {f : Move → List ℕ → Option (List ℕ)} {ms : List Move}
    {a b : List ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

theorem stepLoop_sound {N : Machine4} {tb : Table} (hm : Matches N tb)
    (h11 : N 2 1 = none)
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    {rem : ℕ} {cur : Position} {step : ℕ}
    (hsum : step + rem = 107)
    (hrun : N.multiStep (Machine.init []) step = some cur.view) :
    match stepLoop tb rem cur step with
    | .halted11 => False
    | .done => True
    | .missing q a rem' cur' step' =>
      tb.get q a = none ∧ cur'.state = q ∧ cur'.head = a ∧ ¬ (q = 2 ∧ a = 1) ∧
      step' + rem' = 107 ∧ N.multiStep (Machine.init []) step' = some cur'.view := by
  induction rem generalizing cur step with
  | zero => simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.state cur.head with
    | none =>
      simp only []
      by_cases h0 : (Nat.beq cur.state.val 2 && Nat.beq cur.head.val 1) = true
      · rw [if_pos h0]
        simp only [Bool.and_eq_true] at h0
        have hs : cur.state = 2 := Fin.ext (Nat.beq_eq.mp h0.1)
        have ha : cur.head = 1 := Fin.ext (Nat.beq_eq.mp h0.2)
        have hnone : N.multiStep (Machine.init []) (step + 1) = none := by
          rw [Machine.multiStep_succ, hrun]
          simp [Machine.step, Position.view, hs, ha, h11]
        have hnone107 := Machine.multiStep_eq_none_mono hnone (by omega : step + 1 ≤ 107)
        obtain ⟨r0, T0, hr0⟩ := h107
        rw [hnone107] at hr0
        contradiction
      · rw [if_neg h0]
        have hne : ¬ (cur.state = 2 ∧ cur.head = 1) := by
          rintro ⟨hs, ha⟩
          apply h0
          simp [hs, ha]
        exact ⟨ht, rfl, rfl, hne, hsum, hrun⟩
    | some m =>
      simp only []
      have hnext : N.multiStep (Machine.init []) (step + 1) = some (cur.move m).view := by
        rw [Machine.multiStep_succ, hrun]
        exact step_move hm cur m ht
      exact ih (by omega) hnext

theorem checkTree_sound {holesLeft : ℕ} {tb : Table}
    {rem : ℕ} {cur : Position} {step : ℕ} {a b : List ℕ}
    (hCheck : checkTree holesLeft tb rem cur step a = some b)
    (N : Machine4)
    (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N tb)
    (hsum : step + rem = 107)
    (hrun : N.multiStep (Machine.init []) step = some cur.view) :
    CertProp N := by
  induction holesLeft generalizing tb rem cur step a b with
  | zero => simp [checkTree] at hCheck
  | succ holesLeft ih =>
    unfold checkTree at hCheck
    have hstep := stepLoop_sound hm h11 h107 hsum hrun
    cases hsl : stepLoop tb rem cur step with
    | halted11 => rw [hsl] at hstep; exact hstep.elim
    | done =>
      simp only [hsl] at hCheck
      cases a with
      | nil => simp at hCheck
      | cons v rest =>
        simp only [] at hCheck
        split at hCheck
        · rename_i hcert
          exact cert_of_checkCertificate hm hcert
        · simp at hCheck
    | missing q a rem' cur' step' =>
      simp only [hsl] at hCheck hstep
      obtain ⟨_, _, _, hne, hsum', hrun'⟩ := hstep
      by_cases hhl : Nat.beq holesLeft 0 = true
      · simp [hhl] at hCheck
      · simp only [hhl, Bool.false_eq_true, ↓reduceIte] at hCheck
        obtain ⟨q', w, d, hNqa⟩ := hAlive q a hne
        let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
        have hm_cmd : N q a = m.command := by
          cases d <;> simpa [m, Move.command] using hNqa
        obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
        exact ih hxy (matches_set hm hm_cmd) hsum' hrun'

def baseTable (a b c : Symbol) (q : State) : Table :=
  ⟨some ⟨1, 1, false⟩, none,
   some ⟨2, a, false⟩, none,
   some ⟨3, b, false⟩, none,
   some ⟨q, c, true⟩, none⟩

def Goal (a b c : Symbol) (q : State) : Prop :=
  ∀ (N : Machine4), N 2 1 = none →
    (∀ r s, ¬ (r = 2 ∧ s = 1) → ∃ r' w d, N r s = some (some r', Stmt.write w d)) →
    (∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩) →
    Matches N (baseTable a b c q) → CertProp N

theorem solve0 {a b c q} (cs : List ℕ)
    (h : checkTree 4 (baseTable a b c q) 107 startPos 0 cs = some [] := by decide +kernel) :
    Goal a b c q :=
  fun N h11 hAlive h107 hm => checkTree_sound h N h11 hAlive h107 hm (Nat.zero_add 107) rfl

theorem solve1 {a b c q} (cs : List (List ℕ))
    (h : ∀ i : Fin 16,
      (match stepLoop (baseTable a b c q) 107 startPos 0 with
      | .missing q1 a1 rem1 cur1 step1 =>
        (checkTree 3 ((baseTable a b c q).set q1 a1 (moves16[i.1]'i.2)) rem1 cur1 step1 (cs.getD i.1 [])).isSome
      | _ => false) = true := by intro i; fin_cases i <;> decide +kernel) :
    Goal a b c q := by
  intro N h11 hAlive h107 hm
  have hstep := stepLoop_sound hm h11 h107 (rem := 107) (cur := startPos) (step := 0) (Nat.zero_add 107) rfl
  cases hsl : stepLoop (baseTable a b c q) 107 startPos 0 with
  | halted11 => rw [hsl] at hstep; exact hstep.elim
  | done => have := h 0; rw [hsl] at this; exact Bool.noConfusion this
  | missing q1 a1 rem1 cur1 step1 =>
    rw [hsl] at hstep
    obtain ⟨_, _, _, hne, hsum1, hrun1⟩ := hstep
    obtain ⟨q', w, d, hNqa⟩ := hAlive q1 a1 hne
    let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
    have hm_cmd : N q1 a1 = m.command := by cases d <;> simpa [m, Move.command] using hNqa
    obtain ⟨i, hi⟩ : ∃ i : Fin 16, moves16[i.1]'i.2 = m := by
      have hm16 := mem_moves16 m
      rcases List.getElem_of_mem hm16 with ⟨i, hi, hget⟩
      exact ⟨⟨i, hi⟩, hget⟩
    have hci := h i
    rw [hsl, hi] at hci
    rcases Option.isSome_iff_exists.mp hci with ⟨_, hb⟩
    exact checkTree_sound hb N h11 hAlive h107 (matches_set hm hm_cmd) hsum1 hrun1

private def k0 : ℕ := 0x82004009e0
private def k1 : ℕ := k0 + 0x10000
private def k2 : ℕ := k0 + 0x40000
private def k3 : ℕ := 0x82204809e0
private def k4 : ℕ := 0x882004009e0
private def k5 : ℕ := k4 + 0x40000
private def k6 : ℕ := k5 + 0xffc0000
private def k7 : ℕ := k6 + 0x40000
private def k8 : ℕ := 0x2082004009e0
private def k9 : ℕ := k8 + 0x2000000
private def k10 : ℕ := k8 + 0x20000000
private def k11 : ℕ := 0x2182024009e0
private def k12 : ℕ := k11 + 0x8000
private def k13 : ℕ := k12 + 0x8000
private def k14 : ℕ := k11 + 0x40000
private def k15 : ℕ := k11 + 0x50000
private def k16 : ℕ := 0x2182204089e0
private def k17 : ℕ := 0x2282004109e0
private def k18 : ℕ := k17 + 0x4000000
private def k19 : ℕ := 0x2382024109e0
private def k20 : ℕ := 0x2582084509e0
private def k21 : ℕ := k20 + 0x2000000
private def k22 : ℕ := 0x2682104489e0
private def k23 : ℕ := 0x2982024409e0
private def k24 : ℕ := k23 + 0x6000000
private def k25 : ℕ := k23 + 0xdfc8000
private def k26 : ℕ := k25 + 0x38000
private def k27 : ℕ := k26 + 0x8000
private def k28 : ℕ := k24 + 0xa000000
private def k29 : ℕ := k27 + 0xfff8000
private def k30 : ℕ := 0x2a82024089e0
private def k31 : ℕ := k30 + 0x38000
private def k32 : ℕ := k30 + 0x8018000
private def k33 : ℕ := k32 + 0x8020000
private def k34 : ℕ := 0x2b82024509e0
private def k35 : ℕ := k34 + 0xdfc0000
private def k36 : ℕ := 0x2e82024089e0
private def k37 : ℕ := k36 + 0x8000
private def k38 : ℕ := k36 + 0x38000
private def k39 : ℕ := k36 + 0x48000
private def k40 : ℕ := 0x2e821c4109e0
private def k41 : ℕ := k40 + 0x4070000
private def k42 : ℕ := 0x4082004009e0
private def k43 : ℕ := k42 + 0x10000
private def k44 : ℕ := k42 + 0x80000
private def k45 : ℕ := 0x4182024089e0
private def k46 : ℕ := 0x4282004409e0
private def k47 : ℕ := k46 + 0x3fd0000
private def k48 : ℕ := k47 + 0x30000
private def k49 : ℕ := k47 + 0x70000
private def k50 : ℕ := 0x4382024109e0
private def k51 : ℕ := 0x4482104509e0
private def k52 : ℕ := 0x4a82104409e0
private def k53 : ℕ := k52 + 0x10000
private def k54 : ℕ := k52 + 0x40000
private def k55 : ℕ := 0x4b82024409e0
private def k56 : ℕ := k55 + 0x10000
private def k57 : ℕ := 0x4c82044109e0
private def k58 : ℕ := k57 + 0x30000
private def k59 : ℕ := 0x4c82184109e0
private def k60 : ℕ := k59 + 0x8070000
private def k61 : ℕ := 0x8482084409e0
private def k62 : ℕ := 0x8582024509e0
private def k63 : ℕ := 0x8882084109e0
private def k64 : ℕ := k63 + 0x30000
private def k65 : ℕ := k63 + 0x8000000
private def k66 : ℕ := 0x8882204809e0
private def k67 : ℕ := 0x8c82104409e0
private def k68 : ℕ := 0x10082004009e0
private def k69 : ℕ := k68 + 0x10000
private def k70 : ℕ := k69 + 0xfff0000
private def k71 : ℕ := k70 + 0x10000
private def k72 : ℕ := k70 + 0x40000
private def k73 : ℕ := k70 + 0x80000
private def k74 : ℕ := k68 + 0x20080000
private def k75 : ℕ := 0x10482104409e0
private def k76 : ℕ := 0x10882004109e0
private def k77 : ℕ := k76 + 0x8070000
private def k78 : ℕ := k77 + 0x7f90000
private def k79 : ℕ := k78 + 0x30000
private def k80 : ℕ := k78 + 0x70000
private def k81 : ℕ := k77 + 0xffa0000
private def k82 : ℕ := k81 + 0x20000
private def k83 : ℕ := k81 + 0x8060000
private def k84 : ℕ := 0x10982024409e0
private def k85 : ℕ := 0x10a82044409e0
private def k86 : ℕ := 0x10c82084409e0
private def k87 : ℕ := k86 + 0x10000000
private def k88 : ℕ := 0x12982104089e0
private def k89 : ℕ := 0x12e82104089e0
private def k90 : ℕ := 0x14b82024089e0
private def k91 : ℕ := k90 + 0x38000
private def k92 : ℕ := k90 + 0x50000
private def k93 : ℕ := 0x18882104409e0
private def k94 : ℕ := k93 + 0x8000000
private def k95 : ℕ := k94 + 0x8000000
private def k96 : ℕ := 0x18c82084409e0
private def k97 : ℕ := k96 + 0x10000000
private def k98 : ℕ := k97 + 0x20000
private def k99 : ℕ := 0x1ce82044409e0
private def k100 : ℕ := 0x1ef82024409e0
private def k101 : ℕ := 0x1ef821e4089e0
private def k102 : ℕ := 0x20082004109e0
private def k103 : ℕ := 0x20182024089e0
private def k104 : ℕ := k103 + 0x8000
private def k105 : ℕ := 0x20282044109e0
private def k106 : ℕ := 0x20482084109e0
private def k107 : ℕ := 0x20882104109e0
private def k108 : ℕ := k107 + 0x70000
private def k109 : ℕ := 0x100204008000080402000040001059a2
private def k110 : ℕ := k109 + 0x4000100000000
private def k111 : ℕ := k109 + 0x8040200000000001000
private def k112 : ℕ := k111 + 0x4000100000000
private def k113 : ℕ := 0x100404010000080402000040001099a2
private def k114 : ℕ := k113 + 0x4000100000000
private def k115 : ℕ := k113 + 0x8000200000000
private def k116 : ℕ := k113 + 0x8040200000000001000
private def k117 : ℕ := k116 + 0x4000100000000
private def k118 : ℕ := k116 + 0x8000200000000
private def k119 : ℕ := 0x42010020401000008200200002200109922
private def k120 : ℕ := k119 + 0x20000008000000000002000000080
private def k121 : ℕ := 0x8101004040100801000040000420010a9a2
private def k122 : ℕ := k121 + 0x200000000000000000
private def k123 : ℕ := 0x200210020401000008200200002200109922
private def k124 : ℕ := k123 + 0x20000008000000000002000000080
private def k125 : ℕ := 0x20041004040100001000040000420010a9a2
private def k126 : ℕ := k125 + 0x1ffffffffe00000000
private def k127 : ℕ := 0x202010020401000008200200002200109922
private def k128 : ℕ := k127 + 0x20000008008000200002000001080
private def k129 : ℕ := 0x40001004040100001000040000420010a9a2
private def k130 : ℕ := 0x4010100404010080082002000042001099a2
private def k131 : ℕ := k130 + 0x8000200000000001000
private def k132 : ℕ := 0x800000100204008000080002000040001059a2
private def k133 : ℕ := k132 + 0x40004000100000000
private def k134 : ℕ := k132 + 0x400000000000000000
private def k135 : ℕ := k134 + 0x800020000000
private def k136 : ℕ := k132 + 0x8000200000000001000
private def k137 : ℕ := k136 + 0x80004000100000000
private def k138 : ℕ := k136 + 0x400000000000000000
private def k139 : ℕ := k138 + 0x800020000000
private def k140 : ℕ := 0x1000040100204008000100804000040001069a2
private def k141 : ℕ := k140 + 0x20000800000000000000000004000
private def k142 : ℕ := k141 + 0x180000000000000000
private def k143 : ℕ := 0x10000a010020401000108008200002400109922
private def k144 : ℕ := k143 + 0x200000000000000
private def k145 : ℕ := 0x1040041100404010008080402008040201099a2
private def k146 : ℕ := k145 + 0x8040200000000001000
private def k147 : ℕ := 0x108006210020401010008400201002040109922
private def k148 : ℕ := 0x2000080100204008000080002000041001059a2
private def k149 : ℕ := k148 + 0x8000200000000001000
private def k150 : ℕ := k148 + 0x20000800000000000000100004000
private def k151 : ℕ := k150 + 0x8000200000000001000
private def k152 : ℕ := k151 + 0x1ffffffffe00000000
private def k153 : ℕ := 0x2040081100204008008080202008040401059a2
private def k154 : ℕ := k153 + 0x1ffffffffe0000000
private def k155 : ℕ := k153 + 0x8000200000040001000
private def k156 : ℕ := k155 + 0x5ffffffffa0000000
private def k157 : ℕ := k153 + 0x2000080000001ffffffffe0004000
private def k158 : ℕ := k157 + 0x8040200000000001000
private def k159 : ℕ := 0x408022210020401001008040200402010109922
private def k160 : ℕ := 0x8000200100204008000080402000040001059a2
private def k161 : ℕ := k160 + 0x4000100000000
private def k162 : ℕ := k160 + 0x8040200000000001000
private def k163 : ℕ := k162 + 0x4000100000000
private def k164 : ℕ := k160 + 0x20000800000000000000000004000
private def k165 : ℕ := k164 + 0x8040200000000001000
private def k166 : ℕ := 0x8040220100404010001080042100040201099a2
private def k167 : ℕ := 0x84002111004040100801008040200408010a9a2
private def k168 : ℕ := 0x1008042010020401001008200200402010109922
private def k169 : ℕ := k168 + 0x2000000efffe40000002000000080
private def k170 : ℕ := k168 + 0x200000000003000000000000000000000
private def k171 : ℕ := 0x201008201004040101001008040040401010a9a2
private def k172 : ℕ := 0x40001000100204008000100804000040001069a2
private def k173 : ℕ := 0x40201000100204008000100804040041001069a2
private def k174 : ℕ := 0x800020001004040100001008040000400010a9a2
private def k175 : ℕ := 0x804008101004040100801020040800420010a9a2
private def k176 : ℕ := 0x804020021004040100101004040800420010a9a2
private def k177 : ℕ := k176 + 0x200000000000ff803fdfffffffffff000
private def k178 : ℕ := k177 + 0x8000200000000001000
private def k179 : ℕ := k176 + 0xe00000000007000040000000000000000
private def k180 : ℕ := k179 + 0xffffffffffffff817fdf87ffe1ffff000
private def k181 : ℕ := k180 + 0x38000e0000000
private def k182 : ℕ := k180 + 0x8000200000000001000
private def k183 : ℕ := k182 + 0x38000e0000000
private def k184 : ℕ := 0x100000000100204008000080002000041001059a2
private def k185 : ℕ := k184 + 0x4000000000000
private def k186 : ℕ := k184 + 0x8000200000000001000
private def k187 : ℕ := k186 + 0x4000000000000
private def k188 : ℕ := 0x10000402010020401000008000200402010109922
private def k189 : ℕ := k188 + 0x200000000000000
private def k190 : ℕ := 0x10000c02030020401000108004200102004109922
private def k191 : ℕ := k190 + 0x200000000000000
private def k192 : ℕ := 0x1000440201004040100021000840080402010a9a2
private def k193 : ℕ := 0x10008402210020401000108004201002040109922
private def k194 : ℕ := 0x1001040201004040100011000440200408010a9a2
private def k195 : ℕ := 0x1004040201004040100021000840800408010a9a2
private def k196 : ℕ := 0x100800000100204008100084002100044001059a2
private def k197 : ℕ := k196 + 0x8000200000000001000
private def k198 : ℕ := 0x100801008100204008040080402010040401059a2
private def k199 : ℕ := k198 + 0x8040200000000001000
private def k200 : ℕ := 0x100804000100204008000080402040041001059a2
private def k201 : ℕ := k200 + 0x8040200000000001000
private def k202 : ℕ := k200 + 0x800000000003ffffffffcffff40000000
private def k203 : ℕ := k202 + 0x8040200000000001000
private def k204 : ℕ := 0x3cc0000f307981e61e607987980f300000f300003cde60079800007980001e600003dd37b04
private def k205 : ℕ := k204 + 0xf300003cc000079800000000
private def k206 : ℕ := k204 + 0xf300003cc0000f30000000000
private def k207 : ℕ := k204 + 0x3cc0000f300001e60000000000
private def k208 : ℕ := 0x3cc01e6f307981e61e607987980f300000f300003cc000079800007980001e600003dd37b04
private def k209 : ℕ := k208 + 0x3cc0000000000
private def k210 : ℕ := k208 + 0x1e600000000000000000000000000000
private def k211 : ℕ := k210 + 0xf300003cc0000000000
private def k212 : ℕ := k208 + 0xf3000000000000000000000000000000
private def k213 : ℕ := k212 + 0x3cc0000000000
private def k214 : ℕ := k208 + 0x3cc0001e6000000000000000003cc0000000000
private def k215 : ℕ := k208 + 0x1e600007980000f30003cc0000f300003cc0000000000
private def k216 : ℕ := 0x3cc0f300f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04
private def k217 : ℕ := 0x3cc1e60f307981e61e607987980f300000f300003cc000079800007980001e600003dd37b04
private def k218 : ℕ := k217 + 0x3cc0000000000
private def k219 : ℕ := k217 + 0x3cc0000f300003cc00000000
private def k220 : ℕ := k217 + 0xf300003cc000079800000000
private def k221 : ℕ := k217 + 0x3cc0000f300001e60000000000
private def k222 : ℕ := k217 + 0xf300007980001e600007980000000000
private def k223 : ℕ := k217 + 0x1e600007980001e607980001e600000000000000000
private def k224 : ℕ := k217 + 0x7980001e600003cc00000000000000001e600000000
private def k225 : ℕ := k224 + 0x7961a00000000
private def k226 : ℕ := k217 + 0xf300003cc00007980007980001e600007980000000000
private def k227 : ℕ := k226 + 0xf300003cbffff867fff86bcbfe1af2ff86bcc00000000
private def k228 : ℕ := k227 + 0x1e600003c83400f20d001e23400000000
private def k229 : ℕ := 0x3cc3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007a73001e679803dd37b04
private def k230 : ℕ := 0x1ed98007980000fa983cc1e60004458000f3088b000241200044583cc1e60f316c81e600000038c5
private def k231 : ℕ := 0xf300000001e6003d3981e61e607987980f3000003cc0000f379803d398007b66001e600003d433304
private def k232 : ℕ := k231 + 0x38f40000000000000000001e60000797ffff867fff86bcbfe1af300003cc00000000
private def k233 : ℕ := k232 + 0x3c83400f20d001e23400000000
private def k234 : ℕ := k231 + 0xef340000000000000000001e60000797ffff867fff86bcbfe1af300003cc00000000
private def k235 : ℕ := k234 + 0x3c83400f20d001e23400000000
private def k236 : ℕ := 0x1e60f30b641e60f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04
private def k237 : ℕ := k236 + 0x1e61e5f0d0000000000000000000000000000001e6000000000000000000000000000000
private def k238 : ℕ := k237 + 0x7978681e5e1a00000000000000
private def k239 : ℕ := 0x1e61e61e607981e625f80f31e603cc7980f303cc00222c3cc03cc0020463cc07980011160f3079e745
private def k240 : ℕ := 0x1e67981e679801e6811800097e00016c80007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85
private def k241 : ℕ := k240 + 0xf28680002d900f28e1433f2b50d0079433ffff8681e586800016c7c340000
private def k242 : ℕ := 0x1e6f300b640001f537981e61e607987980f303cc0f30f303cc3cc07980079f9801e7ed98003dd37b04
private def k243 : ℕ := k242 + 0x1e5f8772fffffffffffffffffffc35e5ff0d797fc35e5ffffffffffffff8687980000000
private def k244 : ℕ := k242 + 0x12ffcbfff1c2ffe1a797f868f2ff0d75b7bcde3e2bf3c37c4a4c03c46805b04f287945f8af81
private def k245 : ℕ := k244 + 0xf286800000000f28e143401e50d0079434000000000000000000000000000
private def k246 : ℕ := 0x25f800097e3cc25f87980799e601e67980798f3003cfcc00f379803cc07987981e61e9d3983df97304
private def k247 : ℕ := 0x2d900007983cc2d907981e61e607987980f31e6003d39800f3001e9cc0079f9801e7e60079bd433304
private def k248 : ℕ := k247 + 0x7978681e5e1a00000000000000
private def k249 : ℕ := k247 + 0x1e5e1a07978681e5e1a00000000000000
private def k250 : ℕ := k249 + 0x1e58680000000
private def k251 : ℕ := k247 + 0xef34000000000000000000000000000000000000000000001de6800779a001de680000000
private def k252 : ℕ := k251 + 0x1e6000071e8000000000000000
private def k253 : ℕ := k247 + 0xf2c3400000000000000000000000000000000000000000003cb8680f2e1a01e58680000000
private def k254 : ℕ := k253 + 0x3cbffff0ee6000000000000000
private def k255 : ℕ := 0x3cc1e60f307983cc25f800097e00025f80007d4c00222c3cc03cc001e7e9cc01e6001e7e63cc1ec745
private def k256 : ℕ := k255 + 0x1e5ffff0d00001e5e19f0d000
private def k257 : ℕ := k255 + 0x3cbfffe1a00003cc00000000000000000000000000000
private def k258 : ℕ := k257 + 0x1e5ffff0d00001e5e19f0d000
private def k259 : ℕ := 0x3d39800f4e6003d39f9800097e00025f80007d4c00222c3cc03cc001e6408c003cc01e63cc79843345
private def k260 : ℕ := k259 + 0x1a94001a940001a97529a9400
private def k261 : ℕ := k259 + 0xef3400ef34000ef51e77e6400
private def k262 : ℕ := k259 + 0x3cbfffe1a00003cc00000000000000000000000000000
private def k263 : ℕ := k262 + 0x1a94001a940001a97529a9400
private def k264 : ℕ := k262 + 0xef3400ef34000ef51e77e6400
private def k265 : ℕ := k259 + 0xf286803ca1a00f282b5e5fc35e5ffc35e601e2340075b7ca38242b704a740
private def k266 : ℕ := 0x3ea60011160003ea679800097e00f37980007d4c00222c3cc03cc001e7e9cc01e6001e7e63cc1ec745
private def k267 : ℕ := k266 + 0x79067ff1498007902c33057632fffc4330001e5ffff0d005b3e5e3851c300
private def k268 : ℕ := 0x408c001023000408c7980f31e600081180f3000f30798f6cc000f301e9cfcc00f30079bcc204708a45
private def k269 : ℕ := 0x44580011160003ea679800097e0079f98000811807b8463cc0798001e9cfea60f3001e9cc1e60f6145
private def k270 : ℕ := k269 + 0x1e58680000000078feec455fbaf2ff86bea419ffe2198007799ffe21983cc0
private def k271 : ℕ := 0x798000222c0004bf07981e61e607987980f300000f300003cde60079800007980001e600003dd37b04
private def k272 : ℕ := k271 + 0x7980000000000
private def k273 : ℕ := 0x7981e61e607981e625f80f31e612fc7980f30004bf3cc12fc0003cc3ea64bf07983cc1e60f3079ee05
private def k274 : ℕ := 0x7983cc222c00044587980799e601e67980798f3003cfcc00f379803cc01e67980799ed98003dfdb884
private def k275 : ℕ := k274 + 0x1e5cadbcc016c80005b200007970d7a36035e8d886bcfcbffffffffffff868f2ffda0800
private def k276 : ℕ := k275 + 0x3cc000000000000000000000000000
private def k277 : ℕ := k274 + 0xf30079800016c80005b200007970d7a36035e8da6cf9bcbffffffffffff868f2ffda0800
private def k278 : ℕ := 0x799e601e679803cc07980799e601e6798079800003d39800f4e6003cc0f307983cc1e61e603d067304
private def k279 : ℕ := k278 + 0x3cc001023000079800000000000001e60b5ce182d729303cbfffffffffffffe93800575760
private def k280 : ℕ := k279 + 0x1e60009efe800000000
private def k281 : ℕ := k278 + 0x3c4680001e60016c80005b2000079803ccb5c7732d903cc3cc0000000000007f32000d0d400
private def k282 : ℕ := k281 + 0x1a940000000000000000000000000000
private def k283 : ℕ := k281 + 0x1e5dafafffffffffffffffffffffcad7fff2b5fe1670bfff2b5fffcad7f7ef7300000000
private def k284 : ℕ := k283 + 0x3cc000000000000000000000000000
private def k285 : ℕ := k281 + 0x79800f119fffffffffffffffffffffffffffffffffffffffffffffffffff7f61800000000
private def k286 : ℕ := k285 + 0x809e800000000
private def k287 : ℕ := 0x7a7300227058044587981e61e607987980f3003ccf300f33cdea45f980f307983cc1e607983dd37b04
private def k288 : ℕ := k287 + 0xbd5e800000000
private def k289 : ℕ := 0x8118001023000408c798701aae00007980f3380d6e23203cc0000001ed9c288d7300003cc1e60f6b65
private def k290 : ℕ := k289 + 0xf2ffffe19fffeee267ffffffff8677712c499fffffffffffffffe126800000000000000000
private def k291 : ℕ := k290 + 0xf2ffffe19fffffc34000001e5ffffdfb258d3cc00003cbfff0586233f14980ef43121890de0
private def k292 : ℕ := k291 + 0xf379803cbffffc35e600000000000000f300000000000
private def k293 : ℕ := k291 + 0x1e5fffffffffffffe1a00000f381183cbffffc341e58661a01e5867f8670d00000000
private def k294 : ℕ := k293 + 0xf2ffffe1a00016c9e600001e5f869e5fe1a79807987980000000
private def k295 : ℕ := 0x88b0001e600003cc07981e61e601e67980799e600f379800f300003d398007980001ed98003d0679c4
private def k296 : ℕ := k295 + 0xf3000000000005b20000797ffff49c00000000797f868000000000000000003cb940
private def k297 : ℕ := k296 + 0x797fff8866000000000
private def k298 : ℕ := k295 + 0xf300f3000000000005b20000797ffff49c00000000797f869e60000797f868f30040fec0
private def k299 : ℕ := k298 + 0x1e586807961a01e586801e50d00000000
private def k300 : ℕ := k295 + 0x79800f3000000000005b20000797ffff49c00000000797f877300003cbff86f9800408540
private def k301 : ℕ := k300 + 0x7aec800000000
private def k302 : ℕ := 0x915d2c1e600003cc07981e61e601e6798079afba67300f30f300003d7ee967980001e6f3003d0679c4
private def k303 : ℕ := k302 + 0x6a50000000000
private def k304 : ℕ := k302 + 0x5b20000798000000000000000000000000000000000f300003cc000
private def k305 : ℕ := k304 + 0x5b20000000000
private def k306 : ℕ := 0xf301e6f300798f3025f8007b6600007980079f980001e63cc07980007983cc1e6001ed980000002a85
private def k307 : ℕ := k306 + 0x16c800000000016c069e5fe1be5ff869e5f8a4bffe29305aaa4c000000000
private def k308 : ℕ := 0xf30798408c00102307981e61e607987980f307980f31e603cc1e607981e607987981e61e603de39e04
private def k309 : ℕ := k308 + 0xb27b97ff0d797fe1a797f869e5ff0d71ebbd0adb2bf3e1dc4a4a255c678e1656a21945e88c81
private def k310 : ℕ := 0xf30f30f303cc0f30fa9800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85
private def k311 : ℕ := 0xf37980408c000f3f37981e61e607987980f3000f3f3003cfcc00f379803cc7980f31ed98003de2ab04
private def k312 : ℕ := k311 + 0x1e5234e7fffffffffffffffffffff2b5fffcad7fff2b5ffffffffffffff86bcc00000000
private def k313 : ℕ := 0x10230003cc1e6102307981e61e607987980f31e6003d39800f300f33d398007b66001e603cc3d442604
private def k314 : ℕ := k313 + 0x7943400000000
private def k315 : ℕ := k313 + 0x1e4fdd797fffffffffffffffffe1af2ff86bcbffffffff8865ffe2198001e23400000000
private def k316 : ℕ := k315 + 0x779a001de67ffe1dcc00000000
private def k317 : ℕ := k313 + 0xd49ff10cbffffffffffffffffffe2197ff886600006a4ffffffffffffffffffffffff0d00
private def k318 : ℕ := 0x1e600f37980f31e6016c80799e6000079807983cc0000003cc03cc00f3f33cc0f3000f3f30000002a85
private def k319 : ℕ := k318 + 0x3cb0ec893000016c80007980000797c35f53000408bc35eca40d3d388d1e6f20d79bdd3507f
private def k320 : ℕ := 0x1e601e67980799e6025f8003ea60f30798003d398f300003cc07980001e63cc079800f4e60000003145
private def k321 : ℕ := 0x1e607987987981e60811800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85
private def k322 : ℕ := 0x1e60f307983cc1e60fa9800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85
private def k323 : ℕ := 0x1e9cc007a73001e9cc798003ea60004458003cc01e6000222c0001e63cc03cc1e60003cc1e600002a85
private def k324 : ℕ := k323 + 0xef3400f2c3400ef525f0df2fe19ffffe1ab64797fe1a0f2c345b2000006c0
private def k325 : ℕ := k323 + 0x7a7300000000003c83401ac37601e23402d900000ffd081e6b825d26e93931c5511a109cfda0
private def k326 : ℕ := k325 + 0x1e6000000000000007987a73f30000000000
private def k327 : ℕ := 0x1ed98007b66001e7e67981e61e60f307980798004bff3012fc0003ccf379bcc7b660f301e6008a9ce05
private def k328 : ℕ := 0x3cc0000f6cc001e6f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04
private def k329 : ℕ := k328 + 0xf3000000000000000000000000000000
private def k330 : ℕ := 0x3cc03ccf300f30f3016c800097e03cc79800081180206463cc0798001e613ef7983cde600f3079c3a05
private def k331 : ℕ := k330 + 0xf2ff0d0079067fe1a000078feef99c5bbaa3286bcfad9ec18224834001d6d356a38ff
private def k332 : ℕ := k331 + 0x1e5ff8772fff10cbffc34000ef34003fa82fffc7139835261b004a1e638f189f41
private def k333 : ℕ := k330 + 0x3cb0ed7c32d901e586803cc0000f27eefa529bbad0b86bd379a0a781e83cc000000363b867f
private def k334 : ℕ := k333 + 0x3cc000000000000000000000000000
private def k335 : ℕ := k333 + 0x1c7a01e60000000000000000000000000000000000000000d4a00035280006a500000000
private def k336 : ℕ := k335 + 0x3c46800000000
private def k337 : ℕ := 0x3cc1e60f6cc001f5307981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd74704
private def k338 : ℕ := k337 + 0x1c7a1e5fffffffffffffffffff8a4bffe292fffe385fffe385fff8e17ffe29300000000
private def k339 : ℕ := k338 + 0x1c7a0000000000000000000000000000
private def k340 : ℕ := 0x3ccf300f6cc001e6f37981e61e607987980f303cc0f30f303cc3cc079807987981e61ed98003dd37b04
private def k341 : ℕ := k340 + 0xeb68003ada000000000000000
private def k342 : ℕ := k340 + 0x1e430c7ffffffffffffffffffffc3b97ff0ee5ffc37cc0007980001e5ff86f9800000000
private def k343 : ℕ := k342 + 0x3c46800000000
private def k344 : ℕ := 0x3cfcc00f3f3000f6cc7980f31e61041d980f301e7041679bcc007981ed98408de60f3079803cc981145
private def k345 : ℕ := 0x3d398007a73001e9cc7986b08260f307980f31e60f5d9003cc000000fa983cc00000000000000003b65
private def k346 : ℕ := k345 + 0x1e600007980000000000
private def k347 : ℕ := k345 + 0xf2ffffe19ffff0933fffffffff867fffff0d00000000000000000000000000000000000000
private def k348 : ℕ := k347 + 0x1e600007980000000000
private def k349 : ℕ := k345 + 0x7a72ffffffffffd1b9c007b66000f2f0cffd32641eda73000ef34007a7316e67e61e60f2fd60
private def k350 : ℕ := k349 + 0x1e600003cbfffcad7ffeaff9ffe937fff10c467a55906801e242f33f10b5385b1e1dd063a3f
private def k351 : ℕ := k350 + 0x3cbfff95b00016c80005b200007972b60b60ad82d895b03cc6a50001a940000f2fffda0800
private def k352 : ℕ := k351 + 0x2c9d00000000000000000000000000000
private def k353 : ℕ := 0x3db3000f300001e6007981e61e601e67980799e600f300000f4e6003d398007b66001e600003d0679c4
private def k354 : ℕ := k353 + 0xf30000000000079800000000
private def k355 : ℕ := k353 + 0x5b2000079619ff49bfffffe938000000000000000000f30003cb940
private def k356 : ℕ := k355 + 0x16c800000000000000000000000000000
private def k357 : ℕ := k353 + 0x79800f3000000000005b20000797ffff49c0f300003cc0001e60000798001e60000408540
private def k358 : ℕ := k357 + 0x1e40aee5ffffffffffffffffffe1dcbffffffffe1819ff867fffe1a00000000000000000
private def k359 : ℕ := k358 + 0x779a001de67ffe293000000000
private def k360 : ℕ := k353 + 0xf300003cc0000000005b20000796219749c1e5ffe219800000000000000000f30003cb940
private def k361 : ℕ := k360 + 0x257e80000000000000000000000000000
private def k362 : ℕ := 0x7a73001e6f30079bcc7981e61e607987980f31e6003d39800f307983cc03cc7980f31e603cc3d433304
private def k363 : ℕ := k362 + 0xb640002d900003cc00000000
private def k364 : ℕ := k362 + 0x71e470bffffffffffffffffffe1af2ff86bcbfff95b007943401e50d0001a9400000000
private def k365 : ℕ := 0xf3001e9cc007a730025f801e7e6000079801e6001e6000222c0001e6003cfcc00f307983cc000002a85
private def k366 : ℕ := 0x1e600007983cc0f37987981e61e607987980f30f3003cfcc00f3f3003cc00007980001e7e6003e549304
private def k367 : ℕ := 0x1e6001ed980079f98025f800097e0f307980008118f320463cc0798001e612fc7983db3000f307b6ce05
private def k368 : ℕ := k367 + 0x8108d000000000788d00000000
private def k369 : ℕ := k367 + 0x7980001e5ffffc34000000000000003cc000000079800
private def k370 : ℕ := k369 + 0x82eed00000000096ed00000000
private def k371 : ℕ := 0x1e60f3079c08c0f3f307981e61e607987980f30f300f33cc03ced90079f98007b66001ed98003dd37b04
private def k372 : ℕ := 0x1e6798079bcc00f30f37981e61e607987980f30f300f33cc03cc79807987980799e601ed98003dd37b04
private def k373 : ℕ := k372 + 0x79800000000000000000000000000000
private def k374 : ℕ := 0x3cc0012fc000f6cc0016c8003ea601e6798003cc0f4e600f6cc000f31e607d4c001e6079879fb6a1a985
private def k375 : ℕ := k374 + 0xf2ffff8680000f3000000000000000000000000000000000000000000000000000000000003cc0
private def k376 : ℕ := k375 + 0x75b3ffe1be60075b7bcd003bcd0003bcce3876c8001c7bde696cbadb9a100
private def k377 : ℕ := k376 + 0x1e5ffff0d00001e5e19f0d000
private def k378 : ℕ := k375 + 0x1e233ffe1be601e23b892b21d6d000788ce3876c8001c8190696cbaeaca100
private def k379 : ℕ := k378 + 0x1e5ffff0d00001e5e19f0d000
private def k380 : ℕ := 0x3cc0f30f33cc03cc0f37981e61e607987980f30f300f33cc03cc7980798f30079bcc01ed98003dd37b04
private def k381 : ℕ := 0x3cc1e60f33cc03cc7987980799e601e67980798f3003cfcc00f379803ccf30079bcc01ed98003df97304
private def k382 : ℕ := k381 + 0x3cbffffffffff8866000000000
private def k383 : ℕ := 0x3ccf300f307983cc0007981e61e607987980f3000003cc0000f4e6003d398007b66001e6f3003d7ff304
private def k384 : ℕ := k383 + 0x79800000000000000000000f300003cbfe1af2ff8865ffe2198000f3000000f300
private def k385 : ℕ := k384 + 0x779a001de67fff0d0000000000
private def k386 : ℕ := k383 + 0x1e6000000000000000000003cc0000f2ffe1be5ff8865ffe2198000f3000003cc00
private def k387 : ℕ := k386 + 0x779a001de67fff0d0000000000
private def k388 : ℕ := k383 + 0x1e6000000000000000000003cc0000f2fffe56c00000000000000000000000000000
private def k389 : ℕ := k388 + 0x3cc00000000000000000000000000000
private def k390 : ℕ := 0x79800204600081180025f801e7e600025f801e6003d3b6612fc0003cc1e9cfea60f307983cc1e60f9e05
private def k391 : ℕ := k390 + 0xd4a0000000000d4a3c8690d6b0d003c833ffe19e1a0f33527e1b11688a940
private def k392 : ℕ := k391 + 0x1e5ffff0d00001e5e19f0d000
private def k393 : ℕ := k391 + 0x3cbfffe1a00003cc00000000000000000000000000000
private def k394 : ℕ := k393 + 0x1e5ffff0d00001e5e19f0d000
private def k395 : ℕ := k390 + 0x75b40000000d4a0005dda9ffe93f951f4b8523c83c870a16aa889f4b0687cae54a6a8a20
private def k396 : ℕ := k395 + 0x1e61e603cc00000000000000000000000000000
private def k397 : ℕ := k395 + 0x13ef00035280000000005c8c8000003528001a956c8352800000000
private def k398 : ℕ := k397 + 0x1e600003cc00000000000000000000000000000
private def k399 : ℕ := 0x798f301e60000079bcc7981e61e607987980f31e6003d39800f379803cc1e607987981e61e603d433304
private def k400 : ℕ := k399 + 0xd4a0003528000d4a000000000
private def k401 : ℕ := k399 + 0xf30000b6400000000000000000000000000000000000000000000000000000000000000000
private def k402 : ℕ := k401 + 0x1c7a00071e8000000000000000
private def k403 : ℕ := 0xf300003cc3cc07980f37981e61e607987980f300000f300003ccf30079800007a73001ed98003dd37b04
private def k404 : ℕ := k403 + 0xf300003cbffff8680003cc00000000000000000000000
private def k405 : ℕ := 0xf3000408c000fa980025f81e61e607b6d98007a730f303cc5b2079879800f4e6003e2c8007b660f3b245
private def k406 : ℕ := k405 + 0xf2fff8a4c0000000000000000000000000000
private def k407 : ℕ := k405 + 0xd4a0003518d3cbfc34f30eb69e6006a356c1a956c83528001e6000
private def k408 : ℕ := 0xf307983cc3cc01e76c87981e61e607987980f3000f3f3003cfcc00f37983cc0798f301e9cc003dd37b04
private def k409 : ℕ := k408 + 0x5b10d000000000000000000000f20d003c83400788d0038f4000e3d0003cc0000000000
private def k410 : ℕ := k409 + 0x79800000000000000000000000000000
private def k411 : ℕ := k408 + 0x1e605b186800000000000000000000f20d003c83402d80d0075b4001d6d0003cc0000000000
private def k412 : ℕ := 0xf30811807b6688b16c87980799e607987980798003d39800f4e6003d3983cc03ccf300f33cc03dc44084
private def k413 : ℕ := k412 + 0x3d39800f30000b640000000000
private def k414 : ℕ := k412 + 0x797ffffffffffffffffffffffffffe1a0000f2ffffe1a000000000000000000000000000
private def k415 : ℕ := k414 + 0xf300000000000000000
private def k416 : ℕ := 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc000079800001e60001e600003dd36d84
private def k417 : ℕ := k416 + 0x3cc0003cc000079800000000
private def k418 : ℕ := k416 + 0xf300000f300003cc00000000
private def k419 : ℕ := k416 + 0x1e60001e600003cc079800000000007980000000000
private def k420 : ℕ := k416 + 0x3cc0003cc00007980007980001e600007980000000000
private def k421 : ℕ := k416 + 0x1e600007980001e600000f30000f300001e60000000000
private def k422 : ℕ := k416 + 0x798000000000000000000005b200007980000b640000001e6000000005b2000000000000000d80
private def k423 : ℕ := k422 + 0xf300003cc0000000000
private def k424 : ℕ := k416 + 0x25f7c34797f0d1e5ff0d0000d4a0000798004bb52612bf4003c488464bd21983adbe60ef2a68081
private def k425 : ℕ := k424 + 0x79800000002d900003cbffffffffffffe1a0000f2fe1a1e5fc340001115f0d0000003a20
private def k426 : ℕ := k425 + 0xf300001e5fffffffffffe1a0000000000000
private def k427 : ℕ := k416 + 0x3cbfc34d49f0d0f301ed97ffe19ffff88753168b5e638f479835280f6ca1a3cbe1a03cbc22ccde1
private def k428 : ℕ := 0x1e60f300003cc1e600007981e61e607987980798007a73001e6f3001ed9f98007b660007980003d067844
private def k429 : ℕ := k428 + 0x797c33e19ffffffffffffffc340000001e5867fffe1af2ffe163400000000001741800004459e0
private def k430 : ℕ := k429 + 0xf3000000000003cc000079619ff49bffff0d797ffffffffffffffffffffffff860e0
private def k431 : ℕ := k429 + 0xf3002d9000000000003cc00007961a1da9c00788d001e5f8865ffe2197ff8865ffff860e0
private def k432 : ℕ := k431 + 0x1e6000071e8000000000000000
private def k433 : ℕ := k429 + 0x3cc000000000000000003cbffffffffffffffffff0ee6003d0823ffe56bfe8c065fffbba620
private def k434 : ℕ := 0x1e63cc1e60f307983cc25f800097e0f325f80008118f320463cc0798001ed9c08c1e6001e7e63cc1ece05
private def k435 : ℕ := k434 + 0x3529a94d4a0000d4ba94d4a000
private def k436 : ℕ := 0x1e6f2f8680003cc01e607981e61e601e67980f30007a730007a73003d39f9b52f9800007980003d433844
private def k437 : ℕ := k436 + 0x790e18001e6000000000000000
private def k438 : ℕ := 0x2046003cc0000f3000025f8408de6000079801e60089a300222c0001e60079c08c1e607983cc000003c85
private def k439 : ℕ := 0x2f776c8000000025fbcc7981e61e607987980f32f760f379800f300003d764007980001e7e6003d4339c4
private def k440 : ℕ := k439 + 0x16c7fffe1a0000000000
private def k441 : ℕ := 0x800080010000200020000800020002800000012000000048000400060000000410000002040010001100040000400000080000c000400110000000200010000200010000a3b27
private def k442 : ℕ := k441 + 0x1ffe000000fff00000000000007ff807ff80000fff000001ffe000001ffe0000000000000
private def k443 : ℕ := 0x10001000040008000100010000200028000100020000400080003800200004000000140000000500008001400300004000820001000100014000200070000400040002004ceca7
private def k444 : ℕ := k443 + 0x100000000c00000004fffd8000bfffa00000000000007fffffffe000000000000000000000
private def k445 : ℕ := 0x20000010004000020020400100c410006800004002000080008000040020000100000008040000040200000201000000402000000800400004002000020010000040020421283c26
private def k446 : ℕ := k445 + 0x18000000000000000000000000800000000000000000000000000000000000000000000000
private def k447 : ℕ := k445 + 0xfc0000601dfbfffff7befffbfffffc000000087fffffffbffffffff8007fffbfc027ffcfe007ffe3f0007ffbfe001fffc1fc07ffcffe01ffe01f001ffbffdfbdee53901
private def k448 : ℕ := k447 + 0x4000000000000000000000000000100000c00000000000000000000000010008000000000000000020000000000000000
private def k449 : ℕ := 0x200000008200000082000000082000000280000000a0000400080000002a00004000100040001000040001000400004000000808001000020010000880010002200010002805b6327
private def k450 : ℕ := k449 + 0x17fffffffe01000001803fffffe0144000000000000
private def k451 : ℕ := k449 + 0x180000000000000000000000000000003ff800000000000003fd800000000700000000ffffcffff7fffffffe0000ff818002ffffffffffff97fff3ffdffffffffdffc40000
private def k452 : ℕ := k451 + 0x6000000000000000060000000000000000000000000000000003000200000000dffffffff0000000020000000000000000
private def k453 : ℕ := 0x80000000200010000800040002000100008000200020000800080001000200002000000002000000008004000010001800020000000020000000080400000100180000204210e6426
private def k454 : ℕ := k453 + 0x80000000200000000400000001e80000000000000000000000000000000000000000000000000
private def k455 : ℕ := 0x80006000200010000800000002000000008000200020000400080001000200002000c00002000000008000000004004000010080000020200000040800000100000000201090fdc26
private def k456 : ℕ := k455 + 0x4000000000000000000000000000000000000000000
private def k457 : ℕ := 0x80040020000020010800000100000800108000400220000000280000000600000002000440020000400010004400000004000400044002000030000000200010000200010000fa727
private def k458 : ℕ := 0x80048020000020010800080100000800108000400260000000280000000600000002000440024000400010004400000004000400044002400030000000200010000200010000fa727
private def k459 : ℕ := 0x3c893528000f224d4a000079126a500079126a5000079126b3e6b2800eea6c2ca003ba9b0b280007aef40a001ddc4bb280003b9aca1dcd65001dd4d8595dcd65003b9aca0f5de814ee6b2803b9acbdcd6500000773597b9aca3c11ff94003b9aca1dcd68b9aca000000722d309
private def k460 : ℕ := k459 + 0x3b9aca00000000000000000000000000000000000000ee6b45cd650000000000000000000000000000000000000000000000000000000000000000000000000000000001f40

/-
FAR nonhalting certificates for write-0 transition at state 1 blank, hole at (2, 1).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/
private def g0000 : PLift (Goal 0 0 0 0) := ⟨solve0 [k200 + 0x2000000000100003c000c000300000000]⟩
private def g0001 : PLift (Goal 0 0 0 1) := ⟨solve0 [k202 + 0xc0003c000f0003c0000000]⟩
private def g0002 : PLift (Goal 0 0 0 2) := ⟨solve0 [k201 + 0xfff837fe0c0002fffff000]⟩
private def g0003 : PLift (Goal 0 0 0 3) := ⟨solve0 [k41, 0x2400048100c1c008100c1c008100814000201e3, k41, k293, 0xee820c4089e0, k294, 0xee820c4089e0, k109, k63, k94, k63, k267 + 0x1de67fffffff2d3e672b5ffff2d442564001d6d1de7363e03649d00, k267 + 0x3527fffffff2d3e672b5ffff2d44181a0000f30352619e036c3500, k294 + 0xf30000000000000000000000007980001e58680f307980000000, k270 + 0x3cc0000f2ffffe1a000000000000000000000000000, k94, k94, k94, k109, k36, k459 + 0x3480d8ef000764728d7fffff1194d8000b2c24f5e9c4ee2f8d36001dccedca6bfffe321062803b974bee88104a72c4106e1534232d69a8e6535f207b8a71195c755d97b4328798ec10a8c414e6535cbd88f3fffc553a1191949d53a136e6b4d913320, k36, k36, k37, k39, k37, k290 - 0x35280000000000010e06bc9fffffffe181beca53528d4a0003529de76f340, k38, 0x8005f76c0001444000000000800002000080002000200004000800010002000010000004020000010040000008100000040100eed80020088000080001000040000000202210ff126, k38, k290 + 0xb6b9803cde6000005b6732e60f3007981e44f2a9cc0253ce0093e22f58cc0, k36, k36, k0, k1, k2, k1, k267 + 0xeb67fffffff4b9e671c2ffff4ba4181a0000f30eb6619e0382fd00, k270, k2, k0, k2, k0, 0x1e9e3bb7a7411601e6007981e61e603cc798079803ccf300799e600f33d398007b66001ed98003d4ad224, 0x2d90f30b6400007980007981e61e603cc798079ad900f31e601e63cc03d398007b66001ed98003d4ad224, 0x6e82044089e0, 0x6e82044089e0, k57, k57, 0x80406200201004400002001000008000008000200020000400080001000200001000004002000010004000020010000040010044000020088000080020000100200000202210ff526, k57, 0x804062002010040000000010000080000080002000200004000800010002000010000040020000100040000200100000400100c4000020280000080800000100000000202210ff526, k58, k293 + 0x7980000000f2ffffc340000003cbfc341e5f0d079795b0000f30000, k58, k290 + 0xb6b9803cde6000005b6733046f300003ea44f2a9cc0253ce0093e22f58cc0, 0x20476c88118f300f30007981e61e603cc79807981e60f303cc1e607983d398007b66001ed98003d4ad224, 0xae82084089e0, 0xae82084089e0, k63, k64, k63, 0x840060002100000000000100000800000080002000200004000800010002000010000400020001000040002000100004000100c0000020200000080800000100000000202210ff526, k64, k64, k64, k293 + 0x7980000000f300000000000003cbfc341e5f0d0797a4e0000f30000, 0x2d90f30b6400007980007981e61e603cc7980798f300f31e601e63cc03d398007b66001ed98003d4ad224, k429, k89, k89, k72, k71, k72, k71, 0xc0004000300000000000000000800000008000200020000400080001000200001000400002001000004002000010004000010080000020200000080800000100000000202210ff526, k72, k70, k72, k72, k429, k60, 0x8400108100e04008100e04008100864000845e3, k60, k66, 0x20400408100604008100e04008100984002051e3, k66, 0x20400808100404008100c040081009040040a1e3, k74, k3, k74, k3]⟩
private def g0010 : PLift (Goal 0 0 1 0) := ⟨solve1 [[k200 + 0x200000000000fffc400c000300000000], [0x207820c4089e0, k202 + 0x3000000000000, 0x207820c4089e0, k188 - 0x20000000007ffffffc00003fe010003f80, k106, k200, k106, k202, k202 + 0x1000040000000, k438, k274 - 0x3cb0d025f619fc70c0001e600005b2f27699fc9de337961dcb8825ed62192555b403dfd7bff, k427 + 0x7980000000000f30035280000000001c6ad72dae1be5ff869a9406a53cc1a9479838f400000120, k438, k307, k438 + 0x3cc00000000000000000000000000000000000000000000000000000000000000000000000000, k438 + 0x798000000000000000000000000000000000000000000000000000000000000000000000000000, k365, k365 - 0x3cc00000000000000000000000000000000000000000000000000000000000000000000000000, 0xf3000222c0007d4c0025f801e7e600025f801e60079fb66222c0001e61e9cfea60f307983cc1e60f9e05, k390 + 0x3cc0000f2ffffe1a000000000000000000000000000, k200, k424 + 0x16c800000000016c8003cc0000f2ffffe1a01e60f307985b1f0d0f30b64000, k21 - 0x10000, k61, k21 - 0x10000, k61, 0x46820c4409e0, k97, 0x46820c4409e0, k61, k61, k87, k97, k87, k109 + 0x8000200000000, k424 + 0x3cc0000f2ffffe1a000000000000000000000000000], [k200 + 0x400000000001fffc800c000300000200], [k103, k103, k102 - 0x10000, k102, k15, k61, k15, k2, 0x1000080010100d0002040340002100d0800008002000080008000100020000100000100080201a0080080680100201a0010095800004100000080a580000423e00002042108f926, k79, 0x10000800101002000084008000410020800004002000080008000100020000100000100040200400800801001002004001008a000008100000080820000042280000204210a7926, k61, k184, k61, k184, k79, k2, k79, k2, k102, 0x2139003cc000079800025f84273e6000079801e6008a1c8012fc0003cc0079c08c0f307983cc000003b65, 0x2139003cfcc0079800025f84273e6000079801e6008a1c8012fc0003cc0079c08c0f307983cc000003b65, k307 + 0x1e5ffff0d00001e6000000000000000000000000000, k438 + 0x3cbff868000000001e600000000000000000797ff0d00001e5fffffffff0cfffffffffffffee0, k365 + 0x1e5ffff0d00001e6000000000000000000000000000, k365 - 0x3cbfffffffffffffffffffffffffffffffe1a0000f2ffffe1a000000000000000000000000000, 0xf3000222c0007d4c0025f801e7e600025f801e6003d3b6612fc0003cc1e9cfea60f307983cc1e60f9e05, k390, k14, k61, k14, k2, k48, k79, k48, k61, k185, k61, k185, k79, k2, k79, k2, k424 + 0xf300000000000f3000000000000000000001e60f307983cbf0d0f30798000, k14, k61, k14, k2, k48, k79, k48, k129 - 0x200008000080001f8000000005000, k61, k61, k79, k2, k79, k2, k424], [k200 + 0x800000000003fffd000c000300000400], [k200 + 0xc000c000300000000], [k200 + 0x1000000000007fffe000c000300000000], [], [k200 + 0x20000000000100000000c000300000000], [], [k200 + 0x40000000000200004000c000300002000], [], [k202 + 0xc000f0003c0000000], [0x1800041100204008008084402100044001059a2, k274 - 0x3cb0d025f619fcac8d001e6000079433f108f3fc4333cc03c469a9a86a799d6d0003dfd7bff, 0x2800081100204008008084402100044001059a2, k101, k101, k0, k1, k2, k1, k255, k256, k2, k0, k2, k0, 0x4800102100204008010085002100044001059a2, k306 - 0x5b200000000005b5cbfffe1a00003cc0000000000000016c800000000000, 0x8800202100204008010085002100044001059a2, 0x10800408100204008040085002100044001059a2, 0x20800808100204008040085002100044001059a2, k365 + 0x3ca1a03ca1a003ca1a075b4001d6d00075b4000000000, 0x40801000100204008000084002100044001059a2, k101, k101, k0, k1, k2, k1, k376, k377, k2, k0, k2, k0, 0x10f821e4089e0, 0x10f821e4089e0, k68, k69, k79, k69, k79, k68, k79, k79, 0xca9c8008000039539ca9c800072a7395398000040020000800080001000200001000ca9c8040000400800ca9c810032a7201000000800400010004000020004000020020421085926, 0xce330008000059c66ce330000b38cd9c628000040020000800080001000200001000ce310040000400800ce310100338c401000000800400008004000010008000040020421085b26, k0, k1, k2, k1, k391, k392, k2, k0, k2, k0], [0x20982104089e0, 0x6100cadb1660c3894735b2bbd028000430e234000051f4d6ae6b283b9b059aca0ee6c166b29dcd68b9aca3b9ad8e6b283b9ae7cd6500773d0759401dcda09aca3b9b059aca07735cf9aca0775031cadc6411817b603e83acdb9aca1dde2888d01dcd77a05f21ddc884288d168, 0x4000010000a00300008004000008008000800010002000010008000100020000100008000100040000100400001000400001004000000400a000020080000200080000204a1092726, 0x3e74f442f128e6b28ee6b3061c4680007ea8ed400007ea8ee2e6b28ee6b639aca3b9ad8e6b283b9b059aca3b9ad8e6b283b9ae7cd6501dcddc359407735cf9aca077394daca07735cf9aca07739d4b92e8d37a0eb2803b9ad8e6b281dcf41d6501dcd73e6b281dde68da47f448, k408 + 0x3cc0000d490cffffe937fffa4dffff868f20c49fc83127788cc378f40002d8fffc52600025f800, 0x1ded106555f973594ee6b2f823ff280077acc99400077acc9a2e6b28ee6b639aca3b9ad8e6b283b9b059aca3b9ad8e6b283b9ae7cd6501dcddc359407735cf9aca077394daca07735cf9aca07739c8b9ae13e7a0eb2803b9ad8e6b281dcf41d6501dcd73e6b281dde7477100f08, k381 + 0x6a500000000000000000000000000000000000000000000000003cbffffffffff8866000000000, 0x15a20a476ceac0568a2fec000159fd800acfec056aa9fb000005694ffd80000056b56f9c2b3fb000567f6acfec00159fdab3fb000567f6acfec0159fd82b3fb00159fd8acfec00159fd959fd8000159fdd67f60005680b9fd8000159fdd67f600567f6567f6000567f6567f600056847d35c4458acfec2b3fb0002b5ab7ce0000acfec0acfec002b4b2ceac0002b3fb360f9c002b4ff2c7db5c8a52a, 0x200004000200640002004000002008000800010002000010008000100020000100020000100040000100400001000400001004000001000a000020080000200080000204a90d2726, 0x3b9acbdcd65ee6b29dcd66dcd65ee6b36e6b2f73594ee6b2f735a2e6b28ee6b639aca3b9ad8e6b283b9b059aca3b9ad8e6b283b9ae7cd6501dcddc359407735cf9aca077394daca07735cf9aca077394daca00ee7a0eb2803b9ad8e6b281dcf41d6501dcd73e6b281dde651927fb08, 0x1158e460b3eec8c1228b58e4609145ac723048a2d6391824516b1c8c1227c2f72c52a4bef40000004574ea66a5a7eec8c1228b58e4609145ac723048a2d74ea66a5853d0000001158e460913d0000000000126e72a69a50d000000022b1c8c122bf63918244f456bc75e2d639ac723059fbba99a9614f4000000046791fc84e07d000000115d3a99a961516b1c8c167eeea66a58545ac723059fbba99a961516b1c8c167eeea66a5853d0000000004563918244f4000000046791fc84e07d0000000004563918244f4000000116a3d44f1f0f7753352d3f764609145ae9d4cd4b4fdd918244f5158e460913d45639182cfddd4cd4b0a7a00000022ba753352d3f764609145ac7230489e8000000000008ac7230489e80000008ac7230489e800000000011e3ab8395c6e800000001158e460913d000000022ba753352d3f76460913d4563918244f400000001158e460913d0000000008ac7230489ec5639182471f1c8c1227a00000000008cf23f90a065d918244f5158e46092528e460913f2d47a89e39c7a0000000045639182494a3918244f44563918244f40000000022af6d13cb346626b3, k453 - 0x20000e0000000000020000800000001c0000000700000000000000000ffff00001bffc00006fffffffffffd80000ffc0000017ffe00006037fffff000ffffffff80043d00, k382, 0x3225632683247d00eb60000000000000000c8958c9a0cc41966d403247d00eb60000c8958c9a0c9838b0125064c1c580928325459677fa0c9e7d5c7720c9838b0125064c1c580928324af264e8683310659b500c9838b0125064c1c58092832496139cf3419ec7d93f50c9838b0125064c1c5809283247e9216793425ad40d0fbc92262910a68356a26411e3247d3310c3268fadd5ca8c292262910a68356a26411e324898a4429a0d5a8990478c93852ec6b419560d6a8183247dc980ec9a191b4ccd4e491f4cc430c9a3eb7572a30a4898a4429a0d5a8990478c92008d0649a0fb44a3615b247dc980ec9a191b4ccd4e491f4cc430c9a25a4a596ef123e8206db19341c463e39c33247d19fe119663e870e8a7f7d19fe1193a5dd04cd7bf8fa081b6c64d12d252cb77892008d0649a25a4a596ef123e80d9fac64d12d252cb77891f467f846598fa1c3a29fdf467f8464d12d252cb77891f467f8464d12d252cb77891f467f8464d12d252cb77891f467f8464d0648fa01d6c0000c8958c9a0cc41966d403247d19fe2aa5f3258012b43077412b19341923e8075b0003225632683ed128d856c91f467f852d65f129acaf6003ba0958c9a0d5a8990478c91f467f8aa97cc96004ad0c1dd04ac64d12d252cb77891f467f846b1510f47081fba01dd04ac64d12d252cb77891f467f8b0dcab23568e587d55dcc2ab99e914, 0x3b9aca0003f5476a0003bd664ca0003f5476a0003bd664ca0004a817c80007aef40a0000fd51da9dcddfef40a0000fd51da8000773594f5de90624d51735940000f5de817b9ad1735940000f5de8140003d77a050000f5de814000f7bb596cd65ee6b45cd6510c388dee6d52ca109, 0x20982104089e0, k27, 0x4101002040080800820020000420010d9a2, k27, k79, k53, k79, k53, k130 - 0x200007fffffffffffffffffffc000, k79, k79, k79, k7, k107, k27, k27, k79, k53, k79, k53, k184 + 0x1000000000008000200000000000008000, k79, k79, k79, k7, k107, k274, k350, k217 - 0x79800016c80005b200007970d00b603402d886803cbffffffffffff867ffffda0800, k381, k409 - 0x16c80005b200007980000b640002d900003cbfffffffffffffffffffda0800, k26, k96 + 0x8000000, k26, k79, k52, k79, k52, k67, 0x1004020101002040080800820020400410010d9a2, k67, k184 + 0x1000000000008000200004000000008000, k79, k79, k79, k7, k246, 0x4c99efefe8be09aca0773597b9bb86b3b267bfbfa2e97b9b4135a2e6b28ee6b639aca3b9ad8e6b283b9b059aca3b9ad8e6b283b9ae7cd6501dcddc359407735cf9aca077394daca07735cf9aca07748ba7b668eeb7c1ed9a3baa36cec681dcf41d6501de01445d281dde651927fb08, k291 + 0xf302411fffac68d001e419ffffffff108f3fc4333cc03bcdd0daa53529daaa3d3660f9bf, k79, k79, 0x7983cc1e9db3079f987980799e601e67980798f3003cfcc00f379803ccf30079bcc01eea9603df97304, 0x1e6079879bea60f37987980799e601e67980798f3003cfcc00f379803ccf30079bcc01eec7c03e08a304, k447, k79, k79, k79, k7, k26, k96 + 0x8000000, k26, k79, k52, k79, k52, k130 - 0x200007ffffffffff7ffffffffc000, k67, k67, k79, k79, k79, k7, k25, k25, k79, k53, k79, k53, k448, k79, k79, k79, k6], [k12, 0x1808042100204008010084402050040401059a2, k12, k8, k18, 0x1208048100204008040081042048041001059a2, k18, 0x1800042100204008010084002010040401059a2, 0x1800040100204008000084002100040001059a2, 0x1800044100204008020084002020040801079a2, 0x1808040300204008001084042100040041059a2, k28, k140 - 0x80801ff800000001000, k28, k8, k12, 0x2810088100204008040085082040040401059a2, k12, k8, k18, 0x2010080100204008000080002000041001059a2, k18, 0x2800082100204008010084002010040401059a2, 0x2800084100204008020084002020040801079a2, k28, 0x2840081100204008008084202008044401059a2, k28, k8, k12, k12, k0, k1, k2, k1, k257, k258, k2, k0, k2, k0, k45, k45, k42, k43, k46, k43, k434, 0x2144643cc0f307983cc25f8428aae00025f800088b10a25063cc0798001ed9c288d73001e9cc1e60fa825, k46, k435, k46, k42, k306, 0x8800200100204008000084002100044001059a2, k365 + 0x7961a01e41a007961a075b4001d6d00075b4000000000, 0x40801008100204008040085002100044001059a2, k450, k449, k0, k1, k2, k1, k378, k379, k2, k0, k2, k0, k84 + 0xffc8000, k84 + 0xffc8000, k79, k78, k79, k78, k79, k79, k79, k79, k12, k12, k0, k1, k2, k1, k393, k394, k2, k0, k2, k0]]⟩
private def g0011 : PLift (Goal 0 0 1 1) := ⟨solve0 []⟩
private def g0012 : PLift (Goal 0 0 1 2) := ⟨solve0 [0x1800040300204008100084002100044001059a2, k196 + 0x40200000000000000000000000000000000, 0x280008050020400810008400210004400105ba2, k196 + 0x401fffffffff00ffc04000000000000000, 0x1800201100204008008080402001040041059a2, 0x140801008100204008040080402040040401059a2, 0x2800201100204008008080402002040081059a2, k133 - 0x4000100000000, 0x10800402100204008010080402004040101059a2, k133, 0x10800402100204008010080402008040201059a2, k198, k198 + 0x1000040000000, k133, k196 + 0x803fffffffff01ffc08000000000000200, 0x1800040300204008001080042001040041059a2, 0x280008050020400800208008200204008105ba2, k132, k132 + 0x400010000000, k132 + 0x100000000, k132 + 0x800020000000, k132 + 0x4000100000000, k132 + 0x8000200000000, k196 + 0x1007fffffffff03ffc10000000000000400, k196 - 0x10000300000000000000000, k196 + 0x200ffffffffff07ffc20000000000000000, k196 + 0x401ffffffffff0fffc40000000000000000, k196 + 0x803ffffffffff1fffc80000000000002000, k198 + 0xc000f0003c0000000, 0x180160b100204008058085602001040041059a2, 0x280160b100204008058085602002040081059a2, k134, k259 + 0x79434000b63ffffd286c8b6400, k259, k135, k260, k259 + 0x38f4000b6400038f56c8b6400, k134 + 0x4000100000000, k261, k134 + 0x8000200000000, k261 + 0xf2ffff8680000f2f0cf868000, 0x1800040300204008001084042001040041059a2, 0x280008050020400800208408200204008105ba2, k134, k262 + 0x79434000b63ffffd286c8b6400, k262, k135, k263, k262 + 0x38f4000b6400038f56c8b6400, k134 + 0x4000100000000, k264, k134 + 0x8000200000000, k264 + 0xf2ffff8680000f2f0cf868000, 0x480010090020400810008400210004400105da2, k198 + 0xc0003c000f0003c0000000, 0x8800201100204008100084002100044001059a2, 0x10800402100204008100084002100044001059a2, k196, 0x20800804100204008100084002100044001079a2, k196, 0x40801008100204008100084002100044001059a2]⟩
private def g0013 : PLift (Goal 0 0 1 3) := ⟨solve1 [[k16, k16, k12, k140 - 0x8040200000000001000, k12, k8, k18, k140 - 0x7f80200000000001000, k18, k27, k145 - 0x20000800000000000000000004000, k27, k8, k19, k19, k17, k18, 0x1020048b0020400805d08100200404010105da2, k18, 0x1020040100204008100080002004040101059a2, 0x1020040b0020400810008004200404010105da2, k35, 0x97df0d0f31e601e607981e61e603cc798079bcbe293025f9e600003cc0f307981e61e603cc3d901d24, k35, k18, 0x1200048300204008100084002100041001059a2, k19, k19, k17, k18, k145 - 0x1000200008007fff40000000000004000, k18, k35, k145 - 0x200007ffffffe0000402000004080, k35, k18, k140 + 0xfff837fe0ffffffffff000, 0x1008040300204008100084002100040041059a2, k29, k140 + 0xfff837fe007ffffffff000, k29, k10], [], [k16, 0x12000000040002000120000000480028000040020000800080001000200001000800000402000008008000010020000010002000008008000020400000080080000204210a3b26, k16, k12, k148 + 0x3ffffffff00000000, k12, k8, k18, k148 + 0xfffffffff00000000, k18, k27, k154, k27, k8, k19, k19, k17, k18, 0x2020088d0020400805e08100200404010105fa2, k18, 0x2020080100204008100080002004040101059a2, 0x2020080d0020400810008008200404010105fa2, k35, k35, k18, k34, 0x10220000080000000080800000000000000a204000800000004008000000000000023200010000000000200000020000000021200000000000000288000020400000000020000010000000002000000400000001000000010000000000800000400000000400000010000000008000000400000000080000010000000000800000000100000000200011000004000020000000800000010000000004000000008000440800100004000000020000000080000440000100000800000004000000008000004000000000080001000000000000400200000000000004000100000000002000640002000000010001000000000000100240000000000010000100000000000100040100807068fc1d31a2e, k34, k34, k148 + 0x100000000000000000, k24, k302 + 0x788d00000000000000000000000000000000000, k24, k27, k302, k27, k148, k19, k19, k17, k18, k153 - 0x1000000000007fff20000000020000000, k18, k35, k154, k35, k18, k148 + 0x200008000000300000000, 0x202008090020400800408010200404400105da2, 0x46672800100002000200008000400028000200020000100080000400200001000cce5020000080010000010040020000100cce500200000400800001001020000002008b1fe426, k153 + 0x3c0000000, k295, k295 + 0x79800000000003cc000000000000000000000000000, 0x201008050020400804008100200204400105ba2, k303, 0x201008050020400808008200200204400105ba2, k148 + 0x300000000, k29, 0x81000000200040001000800005953780000400200008000800010002000010000000804000010080000020100000020100000800040080000100010000832a6e0020421081b26, k153 + 0x3ffffffffff9fffe8000000020000200, k278, k153 - 0x8000000000040000fffffffffffffc00, k153 - 0x1000000000007fff20000000000000000, k153, k153 + 0x8400000000038000e0000000128000200, k154 + 0x20000000, 0x20400915002040080800820020080406010dba2, k153, k29, k10], [k12, k12, k12, k19, k34, k19, 0x80044000000100000800080000000900008000200020000200080001000200001000000402000000402000002010000002010080000020000000010800000202000000201210f8f26, k289 + 0xb6400000000003ca19fffffffffffffffe21890cc0, k23, 0x4010020400800108004200802000105922, k23, k9, 0x1048201300204008008080402001040041059a2, 0x80400000000000040200000000000000080400000000000002010000000000001008000000000000002010000000000000201000000000000002010000004000000001000000100000000000000404000000008000000100000000040000004000000000000002100000000200000004000000000000000300000000040000000000000048000000000000020800000000000002000000014200000001200000000000000820000000000000010000000200000000120000000000000001200000000000000040000010200000020000000400000002020000000000000001000000100000000800000002000000010800000000000000100000000200000001000000200000003048d4f23531a2f, 0x205020150020400800808040200204008105ba2, k109, k110, k268 + 0x3c467fffffff2f24672b5ffff2f2a3494001d6d3c48293e03a15d00, k268 + 0x3527fffffff2f24672b5ffff2f2a181a0000f30352619e03a8f500, k268 + 0x1022fffffffffff49c001bfe9a00f2fff58e8671f658c72f2a19fc70c0f409a99ffe0ade7de0, k110, k109, k109 + 0x8000200000000, k109, k12, 0x63fe459042f382974c533c0003f5476aee6b280000000020ed57226939bb9acdb9acaee6b36e6b28ee6b639aca3b9ad8e6b283b9aca003ba23d594000f047fe5003b9ca6d6500773d0759400773d08e93909c231eb28000003b9e83aca0ee729b59401dcd73e6b281dd514e9c9d8a8, k12, k12, k19, k34, k19, k429 + 0x1e6000088affffe937ffffffffffffe1a78c9c01e600003cbf867ffffffffffffffffffff940, k23, 0x42000000108000000210000000420008000080020001200480006803200004000000240000000900009003780104000800010000800040012004100048030200000087004eeca7, k23, k9, k12, k12, k0, k1, k2, k1, k268 + 0xeb67fffffff4d84671c2ffff4d8a181a0000f30eb6619e03bfbd00, k293 + 0x1e5fffa89cd017becc016c619f863baa082c0042718e146fb087026564c007b69900, k2, k0, k2, k0, 0x1e9db4eda7303cc1e6007981e61e603cc798079803ccf300799e600f33d398007b66001ed98003d4ad224, k268 + 0x3c468000000003ca8fb4001d6d00075b3e03a25000, 0x6382044089e0, 0x6382044089e0, k47, k47, k47, 0x42000000084000000420000000420008000000020001c0cc800000202000080000000400020199c0cc00404000000108000004000000008100cc004000200004000080004f5727, k48, k48, k47, k88, 0xb52cc00eff38002d4b3003bfce00005a9660077f9c016a59801dfe700005a9660077f9c005a9660077f9c0005a966008341447c7380000875a35d56a00017438140ae923c2410ba11f1ce00006583a860532d1aed86e11f1ce000880eae1d31923c23e39c00043ad1aeab50000ba1c0a057491e11fd15847c73800032c1d43029968d76c370970bedfae8ba570e98c91e11f771c23e39c0002d1e11f2283c23eee3847ddc708f8f7eb46c2142ef1b713847ccdbc23ef3dc0a0571c0000b478484e9235d5754784930288f9a0dfa790024d, k88, k79, k78, k79, k78, k459 - 0xee6b27ffffffffffffa6984835940001bf08eafe232d69ac9fffffffffffffffff1194ab4fa22c9fffffffffffff11d072c9fffffffffffffffffffffffffff88ca6bfffffffffffffff88ca6846516c0, k79, k79, k79, k79, k268 + 0x1022fffffffffff0df301a921a00f30789c28856fda703d0ca8fb035106df2e8fb3e0ac01de0, k88, k88, k79, k78, k79, k78, k79, k79, k79, k79, k293 + 0x1e5fffa4e00016cbcc016c70c7ee3f741e6fa985b1fffc340000f33cc00007983900], [k45, k45, k45, k50, k56, k50, 0x4008100100204008001080042100040001059a2, 0x4008100b0020400800108004210004010105da2, k55, 0x3ea5f0d79803ccf3007981e61e603cc7980798007a73000f4e6001e9db2f86f9897e1e600003d4ad224, k55, k45, k45, k306 - 0xb63fffffe1267ff8e17ffe19ffff8e1f906435e455cd794303a72ed482940007799fc2f4bbc1, k45, k45, k50, k56, k50, 0x401010050020400800108008200002400105f22, k55, k55, k45, k45, k45, k42, k43, 0xd0602000340008000002008000400020008000680020000a000800028002000020000004680000010a000000140000000420000040683000081a0c0002000100002000405020ff327, k43, 0xf3798ba0de60f303cc7985b21e607987981e600088b0002412000445803cc1e60f3fa981e61e70268c5, 0x380179803ccf307983cc7986a51e603cc7980f300094140012fc000408c079f0020f307983cc1e688eb65, k48, 0x798798d4a1e60f303cc7985b21e607987981e600088b000241200044581e60f307992fc0f30f316cb8c5, k48, k42, k49, 0x420010890020400805408100210004400105da2, k49, 0x4000100100204008100080002100044001059a2, 0x402010090020400810008010210004400105da2, k54, 0x4000100100204008010080002100044001059a2, k54, k44], [0x2d916c879807983cc1e67981e61e601e67980799e600f379800f4e6003d398007b66001ed98003d0679c4], [k45, k45, k45, k50, k56, k50, 0x8008200100204008001080042100040001059a2, 0x8008201300204008001080042100040201059a2, k55, k322 - 0x3cc2d8fe9e1e8ff0d797f869e5ff86f97ff8a4bf45f4001e270b91e0322197b829d5c671be41, k55, k45, 0x8040201100204008008080402001040041059a2, 0x102000000400020001020000004080208000040020000800080001000200001000020000400080008004000010000800010002000008008000020400000080080000204210a3b26, 0x8040201100204008008080402002040081059a2, k160, k161, 0x8200209100204008040080402010040401059a2, 0x3e3d960f300001e6007981e61e601e6798079afb2cf300000f325f83d7ecb07b66001e600003d0679c4, 0x8200209100204008040080402020040801059a2, k161, 0x3e60b50f300001e6007981e61e601e6798079b416af300000f325f83d905a87987981e600003d0679c4, k160 + 0x8000200000000, k160, k45, k331, k45, k45, k50, k56, k50, 0x8010200100204008002080082000044001059a2, k55, k55, k45, k45, k45, k42, k43, 0x3db4e60f303cc1e60fa981e61e601e67980799e9ccf300798f4ebb23d7fbe07b8bf81e6f3003d0679c4, k43, k353, k354, k48, k353 + 0x797ffe2198000000000000000, k48, k42, k49, k160 + 0xc0010000400000000, k49, k54, k54, k44], [], [], [0x20400410100404010100c040101009040040a1e3], [], [0x20400810100404010100c040101009040040a1e3], [k83], [k3], [k83], [k3]]⟩
private def g0100 : PLift (Goal 0 1 0 0) := ⟨solve0 [0x20682204089e0, 0x20c82204609e0, 0x20682204089e0, 0x20682024089e0, k188 - 0x1dfffdfffffffffffc00003fe00fffff80, 0x20682024089e0, k106 - 0x8010000, k106 - 0x4000000, k188 - 0x1dfffdffffffffffe000003fe00fffff80, k106 - 0x4000000, k429 + 0xf31e6003cc0000000003cc0000796219749c1e5f0d0797fffffffffffffff8865ffff860e0, k431 + 0x1e5d2acc00000000000000000003ca1a00f286803ca1a0779a001de68000d4a000000000, 0x1080042100404010008082002008040201099a2, 0x40210020401008008200200002200109922, 0x2080082100404010008082002008040201099a2, k123, k313 + 0xf119ff10cbffffffffffffffffffe2197ff88660025e8d00000000000000001a93ffff0d00, k123, k353 + 0xf3000003cc0000000005b20000796219749c1e6000798000000000000000001e60003cb940, 0x7aafc01e600007983d3981e61e607987980f3079803cde600f55f803d398007987981e7e6003d433304, k383 + 0x79800003cc000000000000000000007980001e6000797fffffffffffffffff2b5fffc34000, k123, k174 + 0x1fffffffffffff817fdfffffffffff000, k22, 0x402100404010080082002000042001099a2, k22, k75, k51, k124, k51, 0x4002100404010080082002000042001099a2, k75, k124, k75, k140 + 0x2000200007ffff837fe00000000003000, k148 + 0x2000200008000003fffffffff00004000, 0x2100404010000084002000040001099a2, k160 + 0x2000200008000003c0000000000004000, 0x40081002100404010040084002040041001099a2, k124 - 0x7fffe00000000200000000, k174 + 0x200000000007ff837fe080001fffff000, 0x20482204109e0, 0x100014000300844000900804000008800100001e3, 0x20482204109e0, 0x20c82204209e0, 0x20c82204209e0, k247 + 0x38f3f10cc00000000000000000000000000000001e5e1a07978681e5e1a00000000000000, k300 - 0xef33fffffffffffffffffffffffffffffffe1a797f8772ffe1dcc00005b200000000, k317 + 0x1de6800779a001de680000000000000000000000000000, 0x1f53000798f379803d3981e61e607987980f30001e9cc007a73001e9d398007b66001e607983d433304, k330 + 0x3d397fc34f3001ddef09ffe7be5ff869e5f148819486239b23bcede733280, k360 + 0x7799fffffffffffffffffffffff8e17ffe385fff8a4c000000000000000000000000000, k330 + 0x1de67fc35e6001ddeebd1b01af2ff86bcc003bbfae76f39b23bcede736400, k364, k231 - 0x16c800000000000000000000000000000000000000000000000000000000000000000000, k364 + 0x2d90000b640000f30000000000000000000000000000, k399 + 0x71e470bffffffffffffffffffe2197ff8865fff8e1800779a001de68001c7a000000000, k364 + 0x3bcd000ef34003bcd0000000000000000000000000000, 0xf300f3f300f30f3016c801e7e601e679801e63cc0012fc3cc03cc1e603cfcc00f30079bcc204ad0d85, k360 + 0x1de6800779a001de680000000000000000000000000000, k231 + 0x1e60000797f869e6000000000000000000000000000, 0x1e603cc7980f31e6016c801e7e600025f801e6003d3b6612fc0003cc1e9cfea60f307983cc1e60f9e05, k317 + 0x1e50cfffffffffffffffffffffff95afffe56bfff95b0000000000000000000000000000, k231, k360 + 0x1e419fffffffffffffffffffffffc33ffff0cffffa4e0000000000000000000000000000, k231 + 0xf300003cc000000000000000000000000000000000000, k362 - 0x38f3fffffffffffffffffffffffffffffffe2197ff86bcbfe1af2fffe56c00000000, k383 - 0x6a4ffffc33ffffffffffffffffffe19ffff8680000000000000000000000000000003cc000, k374 + 0x1a940000000001ab250b1b6b8d001e50ec7a3528000d59286b529c7aa7100, 0x20482204409e0, 0x100014000300c04008100814000280c01008041e3, 0x20482204409e0]⟩
private def g0101 : PLift (Goal 0 1 0 1) := ⟨solve1 [[0x20a82024809e0], [k192 - 0x1f7ffbf000fdff900043f0783c2010a7bf], [0x20a82024809e0], [0x20a82024089e0, 0x40dfde7f60002b3fc59fd800040df880000000c29e98000000c29eee7f60000afb2bb2b3fb00acfec0acfec00acfec2b3fb00acfec0acfec0159fd82b3fb002b3fb0acfec002b3fb2b3fb0ad001a084fec000159fd80000ad0019fd80002b40068213fb000056800cfec2b400682c1b18eac0acff167f60000ad2a005cfec0acfec0acfec015a09a9e980002b3fb360f9c002b4a8b7eda943bf2a, k240, 0x22becb6cb04a7f4244f408ac7230489e800000000115b0f7d21a560b8244f422d47a89e39c7a000000022b1c8c578b318244f4008cf23f909c0fa00000001158e460d6a0918244f4022b61efa3a9e4f40000045ee58a5497de8000000008ad87be8ea8a95e460914156391824539639182450558e460914e58e460913f2b1c8c122bf63918244f8563918246098e460913d45639182494a3918244f5158e46092528e460913d22b1c8c126d03918244f445639182564ce460913d8ac723048e3e3918244f41158e460a295e460b3eec9d6b0c00d6a0918244f404563918244f4000000001158e460913d000004563a2db2954913d0000000004563918244f40008ac7275ac30035a82460913d01158e460913d000004563d6e5d6775a82460913d00022b1c906860b8244f400022b1caa706db7746476122d6394c2efc61b3b70001158e460bc9b3af16b18822b1c8c1227c2b1c8c122bf63918244f40000000004563918244f4000000001158e8b6ca55244f4000022b1c8c34d968c1227a00456393ad61801227a0008ac723049b40e460913d011592bf831b48ea6d4189e5327e1cb2, k309, k321, k457, k457, k458, 0x20a82024089e0, 0x20882004009e0, 0x20882004109e0, k30 + 0x48000, k94, k30 + 0x48000, k5, k79, k130 - 0x20000008000200000002000000080, k64, k64, k79, k79, k79, k5, 0x20882004109e0, k31, k94, k31, k5, k58, k79, k58, k64, k184 + 0x1000020000800000000004000000004000, k64, k79, k79, k79, k5, k141 + 0xffffdfffffffff7f7fe007fe01fffef80, k94, 0x100009010020401000008000200402020109922, k5, k79, k64, 0xc0006000200000000800000000000020008000200020000800080001000200002000c000020000000080000000040000000100c0000020200000080000000100000000201090ffc26, k64, k79, k79, k79, k5, k31, k94, k31, k5, k58, k79, k58, k130 - 0x80001ffff8000000000000, k64, k64, k79, k79, k79, k5, k30, k30, k4, 0x4882004109e0, k79, 0x4882004109e0, k79, k79, k79, k4], [0x20c82044809e0], [k108], [0x20c82044809e0], [], [k107 - 0x7f90000], [], [k107 - 0x7f90000], [k247 + 0x38f3f49c0000000000000000000000000000000000000007978681e5e1a07978680000000, 0x1f53000798f3079bcc7981e61e607987980f31e6003d39800f301e63cc0079f9801e7e60079bd433304, 0xf301e60000079bcc7981e61e607987980f31e6003d39800f379803cc000079f9801e61e603d433304, k360 + 0x5b58f40000000000000000001de68007799ffffc33ff869e5fe1a797fff1c300000000, k362, k240 + 0x1de680006a5001de76f346a8bcd000ef343cc352800361ac3435462442300, k363, k399, k400, k240 + 0x1de6801e50d001de76f346a8bcd000ef5224328680f295ac43288664ce300, k300 - 0xb63fffffffffffffffffffffffffffffffffffffff8772ffe1dcbff86f9800000000, k247 + 0x3ad9d63c00000000000000000000000000000000000000000000000000000000000000000, k300 + 0x1e5b7dbfffffffffffffffffffffffffffffffffffffffff2b5fffcad7fff95b00000000, k232, 0x3cc7980f379803cc811801e7e6001ed9801e60f300003cfcc00f301e60408c003db30003cde6132685, k233, k317 + 0x38f40000000000000000001de68007799ffff95b0000000000000007943400000000, k360 + 0x38f40000000000000000001de68007799ffffc34000000000000000788d000000000, k362 + 0x7943401e50d007943400000000, k383 + 0x7980003cc00000000000000000001e60000797fffe56c00000000000000006a4ffffc34000, 0x3cc007d4c0079bcc00811801e7e601e679801e60f30079bcfcc00f31e67983cc1e60f30798097e4d0d85, 0x798007b660079f9800811801e7e603cc79801e60f301e63cfcc00f33cc7983cc1e60f3079811168ca685], [k108], [k192 - 0x1f7ff800007f818bf08370743c1f9063bf], [k108], [k30, 0x1440050100404010010080442098040401099a2, k30, k30, k145 + 0xf000000000078001c40000001e0000000, 0x5ba514732a700000e19659b9060005a3c3a72a4f8e7168f3bbabb3007c02feff310eae0002d1e200b339b9062d784e16661447c7923c2410ba11f2827847d27f847c7923c2410ba11f1e48f09042e847c7ec7847f45611f1e48f09042e847c74e8f08f8e702d1e1d395330ebc7c738168f08f8e9d1e1d39527c75432cb643ed1f1ce2d1e124c0a23e3a74784d6afa3e39c6583ae03d1be3c91e11f336f08fe8ac23e66de11f1fb1e11f336f08f99b7847ccdbc23e93fc23e66de11f2827847ccdbc23e4507847ccdc1ca7a9197b13662ac, k32, 0x2b3fb02b40067f60002b4263fb000000567f6614f4c0ad0ae9e9800015aaa8427f60015cb17b00567f60acfec0159fd82b3fb000acfecacfec0159fd82b3fb01bb4cccacfec002b3fb0acfec0000acff167f6567f600159fd8000ad0173fb056826a7bb9fd959fd800567f60000567f759fed9fd800159fd82b3fb0002b41607ce000567fb67f60000acff214f4c000ad0019fd80ad146498f0772b, k32, k145 + 0xefffffffffff8fffc400f7fffe4000000, k33, 0x2b3fb02b3fb002b3fb2b4263fb000000567f6614f4c0acfec0614f4c15aaa8427f60015cb17b00567f60acfec0159fd82b3fb000acfecacfec0159fd82b3fb01bb4cccacfec002b3fb0acfec0000acff167f6567f600159fd8000ad0173fb056826a7bb9fd959fd800567f600005684c7f6159fd80567f60000015a084fedb07ce0159fd8567f6002b3fb000030a7d13fb159fd80ad146498f0772b, k33, k30, 0x3b9b059aca77360b35943b9b059aca03b9b059aca03b9b068935287735cf9aca77386e282a87735cf9aca00002cb4178773597b9aca00eea6c2d350b44a5f70bdcd68b9ad1735943b9aca00ee6b280ee6b45cd6702173cd0eec5de8140000ee6b2f73594f5de817bb8e0ac769, 0x26129401e6f3025fbcc7981e61e607987980f320bf8f379800f307983cc0f307980f31e603cc3d4339c4, k439, 0x1e76c801e6f3025fbcc7981e61e607987980f320460f379800f307983cc0f307983cc1e607983d4339c4, 0x18af6c81e6000025fbcc7981e61e607987980f3370e0f379800f379803cc79807987981e61e603d4339c4, 0x3ccf301e679801e681180f31e60575b980f30798593be63d39f9801e63d0bf01e72ffcde6f30b2a1e5, 0x3ccf301e679801e681180f31e60445f980f30798463fe63d39f9801e63d0bf00f42ffcfccf308ca9e5, 0x370f6c81e6000025fbcc7981e61e607987980f3370e0f379800f379803cfcc0079bcc01e6f3003d4339c4, k440, k439 - 0x797ffff0d00000000000000000, k439 + 0x798001e5ffffe1a0000000000, k30, 0x10000000108000000100080000420008000080020000800080000800200002000400001001000001004000010000004010040000008008000080400000080080000204210b6326, k30, k30, 0x46220000020100000200040000420008000200020000100080001000200002000c444020000200080000080040040080100c4400020002000010000800100400000201098f9c26, k153 + 0xf000200007ff7fffe7fff8003c0004000, k32, k32, k33, k33, k30, k30, k30, k4, k4 + 0x10000, k5, k4 + 0x10000, 0x3cc7980f379803cc81180f31e600f37980f307983cc1e63cc079801e61e9cc01e6001e7e6f3815b345, 0x3ccf300f379803cc81180f31e60445f980f30798463fe63d39f9801e63d0bf00f42fde9ccf308ca9e5, k5, k5, k5, k4, k80, 0x1e616c80000001e603cc7981e61e607987980f31e600f379800f300003d398007b66001ed98003d4339c4, 0x1e76c801e6f30079bcc7981e61e607987980f320460f379800f307983d398007b66001ed98003d4339c4, k80, k80, k80, k4 + 0x80000]]⟩
private def g0102 : PLift (Goal 0 1 0 2) := ⟨solve0 []⟩
private def g0103 : PLift (Goal 0 1 0 3) := ⟨solve0 [k41, 0x2400048100814000300804000100804000001e3, k41, k429 + 0x3cc031a7f0000000003cc00007961a1da9c00788d001e5ffffffffffffffffffffff860e0, 0xee820c4089e0, k429 + 0x798f3000000000003cc000079619ff49de5ff0d0797ff867fffe937fff8865ffff860e0, 0xee820c4089e0, k113, k63, k94, k63, k429 + 0x798f3000000000003cc0000796937f49de5ff0d0797ff8865ffe2197ff8865ffff860e0, k94, k94, k94, k113, k429 + 0x79808cd720000000003cc00007961a78c9c01e50d003cbffffffffffffffffffffffc2ce0, k36, k36, k0, k1, k2, k1, k2, k0, k2, k0, k431 + 0xd8a8c000000000000000000000d4a0003528000d4a0779a001de6800779a000000000, k430, k431 + 0x3b1a8c000000000000000000003ada000eb68001c7a0779a001de6800779a000000000, k429 + 0xf3007aafc00000000003cc0000796219749c1e5f0d0797fffffffffffffffffffffff860e0, 0xae82084089e0, 0x7823ff28007823ff28000861c4680007823ff28000782400166b2800012a05f20000861c46800012a05f20000861c4680000ee6b36e6b4898a67f735940003d77a05ee6b2f735940000ee6b47aa3b665a0bc00010c388d0000f5de8140000ee6b47aa3b5ee6b2f7359892f0c9, 0xae82084089e0, k63, k64, k63, k64, k64, k64, k293 - 0x3cbffff868000078f74fffffffffff0d01e270be1a0f2fffc8f1e1a6a53cc0, k89, k89, k72, k71, k72, k71, 0xc0004000300000000000000000a00000008000200020000800080001000200002000400002000800004000800004002000010080000020200000080800000100000000201090ff426, 0x41000000044000000410000000410008000020020000000280000200200000002840040000800008020001400002000000204004200004010800040000008040008000400f3727, k72, k70, k72, k72, 0x1ee821c4089e0, 0x1ee821c4089e0, k0, k1, k2, k1, k266, k269 + 0x7980001e5ffffc3400000000000000000000000000000, k2, k0, k2, k0, k89, k89, k72, k71, k72, k71, k72, k70, k72, k72, 0x1040053100404010001084042001040041099a2, 0x2040093100404010002084082002040081099a2, k0, k1, k2, k1, k266 + 0x3cbfffe1a00003cc00000000000000000000000000000, k269, k2, k0, k2, k0, k60, 0x8400108100844000900804000100804000001e3, k60, k66, k66, k74, k3, k74, k3]⟩
private def g0110 : PLift (Goal 0 1 1 0) := ⟨solve1 [[k190 + 0xff003fc000000000000000], [], [k190 + 0x2000000000ff003fc000000004000000], [k103, k188 - 0x1ffffdfffffffffffc00003fe00fffff80, k103, k102 - 0x10000, k105, k188 - 0x1ffffdffffffffffe000003fe00fffff80, k105, k27, 0x25f8f300f300f30799e67981e61e607987980f303cc03ccf300f33cc03d398007987981e6f3003d433304, k27, k79, k53, k79, k53, k362 - 0xe3d0001e600000000000000000001a940006a4ffffcad7ff86bcbfff95afff10cc00000000, k184 + 0x800020000804000100000000000004000, k79, k79, k79, k7, k145, 0x41010020401008008000200002200109922, k157, k0, k68, k362 - 0xe3d000000000000000000000000016c80005b1fffda07fff86bcbfff95affe1dcc00000000, k68, k0, k68, k0, k27, 0x410100404010080082002000042001099a2, k27, k79, k53, k79, k53, k130, k362 - 0xe3cfffc3400000000000000000000f300003cbffff8e17ff86bcbfff95affc37cc00000000, k79, k79, k79, k7, k8, k8, k0, k42, k79, k42, k79, k0, k79, k0], [k104, k106, k104, k102, k105, k107, k105, k106, k188 + 0x20000010000000000002000000080, k106, 0x1008060100404010100080042004040101099a2, k169, 0x20100a010040401010008008200404010109ba2, 0x4020100404010100080002004040101099a2, 0x402012010040401010008010200404010109da2, k166 + 0xff0001bff03ffff0000000, k169, k171 - 0x80001fffffffffff000, k180 + 0x7fffffffffbffff0000000, k107, k40, k65, k40, k1, k59, k69, k59, k65, k65, k69, k1, k69, k1, k107, k18, k18, k1, k43, k78, k43, k78, k1, k78, k1], [k250, k428 - 0x3cc1de58cffffffffffffffffff8661a7a35c69e5fe1a1e9cbffffffffffe9199ffffc34540, k299, k428 - 0x3cbffff0cffffffffffffffffff8661a7a35c69e5fe1a1e9cbffffffffffe9199ffffc34540, k313 + 0x1e50d0000000000000001e23400000000, k92 - 0x8000, k176 + 0xffffe0000006ff81ffdffffdfffffef80, k92 - 0x8000, k79, k362 - 0xe3c8e1bc468000000000000000001e50d00794340006a4fffe56bfff95affe1dcc00000000, k79, k362 - 0xe3c8e1bada0000000000000000001e23400788d00005b1fffe56bfff95affe1dcc00000000, k86, k306 + 0x3cbffffff8e181e4937fff8e181de6bcbfe1ddb1126bccf30b6400, k86, k79, k79, k79, k79, k357 + 0x788cffffc33fffe19ffff868000000000000000, 0x8844e20030020401000108004200802220109922, 0x402e20070020401000108008200402220109d22, k129 - 0x20000000008000200002000001080, k315, k130 - 0x20000008000000000002000000080, k358, k320 + 0x3cbff1c3000003c4e08ee6797fff8e181e41dcbff8a5b20b1dccf30b5d40, k130, k362 - 0xe3cfff49bffffffffffffffffffffffffffffffffe2197ff86bcbfe1af2ffe1dcc00000000, k62, k61, k62, k61, 0x1008083210020401001008200201002200109922, k61, k61, k171 - 0x180000000000c007f801fc3ffe0ffff000, k366, k84 + 0x10000, k173 + 0x800020000803ff7fbfe08000100007000, k84 + 0x10000, k79, k384, k79, k386, k86, k86, k79, k79, k79, k79, k100 + 0x10000, k123 - 0x1bfff8000000000000, k100 + 0x10000, k2, 0x90000020240012000100008000420000908000100020000400080001000200002000000800400010008000008004000020010020000010002000040008000100400000201090c5c26, k79, k96, k96, k79, k2, k79, k2, k84 + 0x10000, k179 - 0x8040200000000001000, k84 + 0x10000, k79, k79, k86, 0x40006000100000000200010000400100008000200020000800080001000200002000c000020020000080080000040080000100c0000020200000080000000100400000203090ffc26, k86, k79, k79, k79, k79, 0x16b82024509e0, k115, 0x16b82024509e0, k2, 0x80080020200210010000800040002000908000100020000400080001000200002000000800400010008000008004000020010020000010002000040008000100400000201098c5c26, k7, k7, k2, k7, k2], [k104, k106, k104, k102, k105, k107, k105, k106, k106, k107, k40, k65, k40, k1, k59, k69, k59, k65, k65, k69, k1, k69, k1, k107, k18, k18, k1, k43, k78, k43, k78, k1, k78, k1], [], [], [], [], [k249, k313 - 0x1a940f2f0d000000000000000001e5e1a0797868000d4a00000000000000000000000f300, k317 + 0xf3000000000000000000001de6800000000000000000000000000000000000000000, k313 - 0x16c80f2c34000000000000000001e586807961a0000b63ffffffffffffffffffffffcea40, k313 - 0xf2868000000000000000001e50d00794340000000000000000000000000000000000, k313 + 0xf119ff49bfffffffffffffffffffe937fffa4e0000788cffffffffffffffffffffffff0d00, k313 + 0x1e5ff0ee5ffffffffffffffffffe1dcbff877300000f2ffffffffffffffffffffffff0d00, k317, k313, k313 + 0x7799ff2b5fffffffffffffffffffe56bfff95b00003bcd00000000000000000000003bcd00, k313 + 0xf119ff867ffffffffffffffffffff0cffffc340000788cffffffffffffffffffffffff0d00, 0x1f53000798044580016c81e61e607987980f30001e9cc007a73001e9d398007b66001e607983d433304, 0x7735943b9b4135943b9b41359403b9b4135943b9ad1735944a817c80ee6ee1aca0001ebbd0280ee6ee1aca00002cb41780ee6b28003b9ae7cd65430e2340003d788ebb280430e23400003b9ae7cddc3d075940773594ee6b2f73d075940773594ee6b2f73597b9acbdd1f7f0c9, k353 + 0xfa79a03cc000000005b200007961a78c9c01e5fe1a3cc0000000000000000f300040fec0, 0x1e603cc7980f30f3025f800111600f55f803cc0088b0002269b303cc3d3983cc1e702303cc3cc1f1245, k231 - 0x16c803cc0000000000000000000000000000000000000000000000000000000000000000, k401 + 0x71d90cbffffffffffffffffffe2197ff8865fff8e1800779a001de68001c7a000000000, k383 + 0x7983cc1e6000000000000000000003cc0000f2fffe56bfffffffffffffffffffffffc34000, k307 + 0x1e600000003ca1a222a1a003ca385fffffffffff8e1800204ad1fc0, k307 + 0x3cc00000007961a20441a0079656bfffffffffffa4e0002600cb8c0, k353 + 0x3cc0000f3000000005b200007961a1da9c00797e1a1e60000000000000000f30003cb940, k353 + 0xf300003cc000000005b200007961a78c9c01e5fe1a3cc0000000000000000f300040fec0, k353 + 0x1e60000798000000005b200007961af249c03cbfe1af300000000000000000f30003dac40, k355, k357 - 0xf11a0000000000000000001e234000000001e7e60001e60000798001d6d000000000, k360, k353 + 0x7980001e600000000005b2000079656bf49cf2fffe56c000000000000000000f3000797940, k361, k356, k231 - 0x3bccffffffffffffffffffffe19ffff86807961a000000000000000000000000000, k332, k316, k231 - 0x3cc0000000000000000000000000000000000000000000000000000000000000000, k359, k231 + 0x75b40000000000000000000f300003cc000000000000000000000000000000000000, k383 + 0xf3000000000000000000001e60000797e1a1e6000000000000000000000000000, k383 + 0x3cc000000000000000000007980001e5fe1a3cc000000000000000000000044580, 0x800200010001900020006400020019000800004002000080008000080020000200040000040320000800c800010032000010088000004080000080800000082a0000020421087b26, k385, k389, k387, k383 + 0x3cc000000000000000000007980001e5ffe21980000000000000000000000000000, k388, k383, k388 + 0x1e6000000000000000000000000000000, 0x40000000000000480000000000000100100000000000001040000000000000010100000000000004010000000000000010100000000000001001000000000000014000000000010000100000000000400004000000002200000100000000000400004000000002000000100000000001400004000000018200000100000000000400000000000882000000010000000080000000440000020000000100000000088000000400000020000000110000022000000113040000020000000000000020080000000000800008000000000200000208000000002000008000000000020000000400000008000018200000000020000800000000002000028010000000020000200000001000000848bda3aa31a2f, k397 - 0x7943401e50d003ca1a00000b63fffffffffffffe1a000, 0x798003ea6000f6cc0025f80f31e602d979803cc0088b00023206c8408c07983cc1e73ef03ccf30989245, k375 + 0x1a940000000001a93ffe1be6000000001c7a3528000d4a0003529c7ab6400, 0xacfec0000030a7a60000002b6aefb000000afb2bb0000002b6aefb000000ad29ffb000000d83e70000acff6cfec0002b3fdb3fb0108e616acfec0002b3fdb3fb000567f6acfec0002b3fc64cd6d08e61600567fa23985abecaed59fd80acfec000000361a6bed59fd8059335b42398580056801266b600567f602b3fb0159fedf657600567fb67f6000159fd8567f60015a00499ad964cd749bdba12b, k451 - 0x5fffffffe8000000000000000000000380000000000000003800000000001fffc0ffd880000000000000001c00000001c0000001bfffe0001bfff7fffc0003c00, k397, k398, k405 - 0x1e6000797ffffffffa4e0003ea5fffe90f22ce9ec61e6079470bf955e5df4ae827cae7306a8a20, k407, k407 + 0x3cc0000f300001e5ffffffffffff868000000000000, 0x100000008800000044000000204000000280000800200004e0080002000200000800000040003dc1dee0e000040000001020000100000000801ee00040000800040080004101b5727, k390 + 0x3ca1a0000000b5c680e3d0000ba0a19ffe19ffff8e1800f307a6c40, k405 - 0x1e6000797ffffffffa4e0003ea5fffe90f2e329ec61e600003cbf955e5df4aefbfcae73079ba20, 0x40000002100000008200000010400000028000200020000800080001200200000400000440000001100008402600231000800004000200010010800020062000040080004404eeca7, k407 + 0x7943401e50d003ca1a00001a940003527ffffffe1a000, 0x80007000000010000000000000000040008000200020000400080001000200002000400002000800008002000004004000010080000020200000040800000100000000201090fdc26, k407 + 0xf2c3403cb0d007961a00001a93ffff867ffffffe1a000], [0x100806030020401010008400204002100109922, 0x100080420100404010100084002040041001099a2, 0x10100a050020401010008400204002100109f22, k14, k61, k14, k2, k48, k79, k48, k61, k61, k79, k2, k79, k2, 0x402012090020401010008400204002100109d22, 0x100402020100404010100084002040041001099a2, 0x404022110020401010008400204002100109922, k170 + 0xc000200003c000f0000000, k184 + 0x2000020000810000400004000000004000, k171 - 0x7c801fc3fff0ffff000, k84, k87, k84, k79, k85, k79, k85, k86, k86, k79, k79, k79, k79, k100, k97, k100, k2, k99, k79, k99, k96, k96, k79, k2, k79, k2, 0x4040203010020401010008400204002100109922, k84, k114, k84, k2, k48, k7, k48, k7, k2, k7, k2], [k453 + 0x1fffff0001ffffc000fffff0002000050000000100000000300000000200080053e0280004f7ffc0053efffe803fe0240006fe010001bf7fe0000ff0008003fdfddf115901, k425, k13, 0xa582024509e0, k13, k13, k62, k62, 0x4001100050040401000208008200204020109ba2, 0xd6776b3b8404120220202010100040000480002000200002000800010002000020000004020000004080000020100000040100d6770020040400020020200100004000201212fbd26, 0x8001200050040401000208008200204020109ba2, 0x1000050040401000208008200004020109ba2, k426, k456, k20, k61, k20, k61, k176 + 0xffffdfffffffff7fffdffffdfffffef80, k61, k61, k123 + 0xfffe40000000000000000, k176 - 0x8000200000000001000, 0x10000000900000008100000008400000028000080020000400080000800200004000800040000000400028000400000010000820001000020010000200050000200040002004b6327, k20, k61, k20, k61, k177, k61, k61, k125 + 0x1ff807fdfffffffffff000, k177, 0x12080481002040100400810020080212010d922, 0x502804081004040100400810020c00430010d9a2, 0x12100881002040100400810020040213010df22, k79, k79, k168 - 0x17fffdffffffd0000ffff83fdd0fffff80, k171 - 0x180000000000c007f801f83ffd0ffff000, k79, k79, k79, k7, 0x41010020401008008000208002000109922, k0, k68, 0x4006a40010000100008000000020020008000200020000800080001000200002000d480020004000080010000040000000100d4800020040000080100000100000000201090ffc26, k367 + 0x1e586800000001e58e180001e5ffffc340003cb2b595ac37ccf22b59629800, k68, k0, k68, k0, k246 + 0x16c80005b200007980000000000000000000000000000000000000003cc000, 0x410100404010080082002080040001099a2, k291 + 0xf302411fffc330d007961a00797fff108f3fc4333cc03bcdd0daa53529daaa3d36a1ff3f, k79, k79, k445 - 0x7f83ffff9fe20400080a410003ffffc400000003fffffffc3fffffffcfff8000403ff800301f78001c0fff800401f7e0007f03f8002c01fe001bf0ffe003c020200dcc8ff, k79, k79, k79, k7, k141 - 0x80801ff800000001000, k0, 0x7984459e60f3079825f84bf1e603cc7980f30f30f303cc3ccfa98003ea6000fa992ffdb30f307a3245, k79, 0x27de000fa980025f84bf1e612fc7980f30798f303cc3ccfa98003ea600007992fc0f30f307a2825, k367 + 0x1e586800000001e5868000000000000000003cb2b595ac3400f22b595b0000, k79, k0, k79, k0], [0x100806030020401010008400204002200109922, 0x442210020401010008400204002200109922, 0x10080a050020401010008400204002200109922, 0x402010020401010008400204002200109922, 0x402012090020401010008400204002200109d22, k91, k97, k91, k79, 0x18e82044409e0, k79, 0x18e82044409e0, k86, k86, k79, k79, k79, k79, 0x402022110020401010008400204002200109d22, 0x8040603030020401000108004204002200109922, 0x80404000500404010002080082080042001099a2, k129 - 0x80001f8000000001000, 0x402412090020401000408010204002200109d22, 0x403010020401000008200204002200109922, 0x402422190020401000408020204002200109d22, 0x403810020401004008200204002200109922, k170 + 0xc000200003c001f0000000, 0x1008082410020401010008400204002200109922, k84, k87, k84, k79, k85, k79, k85, k86, k86, k79, k79, k79, k79, k100, k97, k100, k2, k99, k79, k99, k96, k96, k79, k2, k79, k2, k180 + 0x80002000078001e0000000, k84, k115, k84, k2, k48, k7, k48, k7, k2, k7, k2], [k427 + 0x797fffa4e0000f302d16800f300000f1293aead93af2ff86b8f621cfd9075b7cc1e2433079bcc0, k427 + 0x7980001e60000f2fff868016c80001e40ad3527e1af30eb69a9807cb1a0ef4e941e25260f376e0, k11, k443, k11, k11, k45, k92, k45, k84, k84, 0x182024009e0, k427 + 0x7980001e60000f2fff868016c80001e40ad71e7e1be60eb6b8f807cb1a0ef4ac81e25260f376e0, k429 + 0x5d060016c8000000003cc00007961be586803cb0d00f2fffffffffffffff86bcbfff95740, k455, k18, k18, k47, k47, k47, 0x400002000800004004000020004000028000000020001c0c0800000202000080000000400038181000c004040001000000084000000008001c0c0400000200400080004004f5727, k85 + 0x10000, k85 + 0x10000, k47, k25, k25, k79, k53, k79, k53, k447 + 0xff7fffffa00000000ffe00000000003ffffffff7800000040000000077ffbffffffff88000007c00000001800000081fffbefffc000800020003e0002000800042041c200, k79, k79, k79, k6, k145, k239, k157 - 0x800000000000, k0, k79, k367 + 0xf286800000000f28e180001e5ffffc340001e51c28e1437cde51c28e91800, k79, k0, k79, k0, k25, k25, k79, k53, k79, k53, 0x80007000000010000000000002000060008000200020000200080001000200002000400002000400008002000004004000010080000020000000020800000100000000201090fbc26, k79, k79, k79, k6, k8, k8, k0, k42, k79, k42, k367 + 0xf286800000000f2868000000000000000001e51c28e143401e51c28e18000, k79, k0, k79, k0]]⟩
private def g0111 : PLift (Goal 0 1 1 1) := ⟨solve1 [[k190, k193 + 0x7000000000000, 0x10001402050020401000108004200102008109f22, k190, 0x10002402090020401000108004200402010109d22, 0x10044403110020401000108004200802220109922, k192 + 0xfffdfffffffef7ffbdffbfdfffffef80, k193, k188 + 0x2000000010000400fc01ff0000080, k194 - 0x80001fffffffffff000, 0x1008060100404010001080042100040041099a2, 0x20100a010040401000108004210004008109ba2, 0x402012010040401000108004210004010109da2, 0x8042020100404010001080042100040201099a2, k166, 0x4020100404010001080042100040001099a2, k169 - 0xff0003bff03fffd0000000, k171 - 0xff0807c1f03fff8ffff000, k180 - 0x7f001fbff07ffe20000000, k195 + 0xffffdfffffffef7ffbdfbffe17fffef80], [], [k190 + 0x4000000000000000, k195 + 0x11fffdfffffffef7fffdffffe1bfffef80, k190 + 0x20000000000000004000000004000000, 0x10001c0207002040100010800820030200c109f22, 0x10002402090020401000108008200402010109d22, 0x10002403110020401000108008200402220109d22, 0x10002402110020401000108008200402020109d22, k188 + 0x100007fffc003f0000000, k193 + 0x4000000000000000, k193 + 0x200000000000000004000000040000000, 0x104007310020401000108008200802660109922, 0x18040243010020401000108008208002600109922, 0x10200b390020401000108008200402670109d22, 0x1030600f390020401000108008200c02670109d22, 0x408013210020401000108008201002640109922, 0x408223210020401000108008201002640109922, k159 + 0xffffffffffff0fffc8000c00630000000, 0x1040043010020401000108008208002600109922, 0x20400820100404010002080082080046001099a2, 0x4000202010020401000108008200002400109922, k195 - 0x80001fffffe80001000, k143, 0x401012050020401000108008200202408109f22, 0x402a220f002040100010800820050241c109d22, 0x40082207002040100010800820010240c109922, k180 - 0x7e001f7ff87ffa20000000], [k190, k244, 0x1dcd65000007ea8ed40003d77a0500007ea8ed400009502f9ee6b29dcd68b9aca7735a2e6b2bb9acdb9aca7735a2e6b287735cf9aca01dcd6500773d0759401dcddc447ab28077394daca00773d075940077359400001dcd73e6b28ee88f565001dcd73e6b281deb6ef4928828, k310, k322, 0x159fd80acfec0159fd82b3fb0159fd8159fd802b3fb0567f600567f6159fd800567f6567f602b3fb00acfec0acfec00acfec2b3fb00acfec0acfec0159fd82b3fb002b3fb0acfec002b3fb159fd800056800cfec000159fdd67f6000567fcc1f38000568213fb000056800cfec00005680b9fd80000ad0173fb00000ad145fd80000acfec2b3fb0015a084fec00002b3fb2b3fb0002b602aa9de3bcd72a, 0x10001c0205002040100010800c200102008109f22, k188 - 0x400010000000, k188, 0x144007110020401000108004200802220109922, k119 - 0x200000000000000000, 0x14400b110020401000108004200802220109922, 0x2010020401000008000200002200109922, k127 - 0x200000000000000000, 0x402010020401000008000200002200109922, k180 + 0x78001e0000000, k188 + 0x10000000, 0x2010020401000008000204002100109922, 0x402012090020401000408010204002100109d22, k127 + 0x8000000003ffff00000000, 0x404022110020401000808020204002100109922, k184 + 0x2000020000800000000004000000004000, k181, 0x8200000020800000100000000208000000120001000080004001a00000004000140000000500000002680000004800010004000100008000100048000200000000000abca7, 0x140007010020401000108004204002200109922, k120 - 0x80001ffff8000000000000, 0x24000a0100404010002080082080042001099a2, 0x2010020401000008000204002200109922, 0x402012090020401000408010204002200109d22, k127 + 0x4000000000000, 0x406022190020401000408030204002200109d22, 0x4020100404010000080002080042001099a2, k180 + 0x78001e0000000, k230, 0x20100000080400400100000800208000000020000800080002002200000004000440000001100000002602000004800040002000100008000200050020400000000000eeca7], [0x10002402090020401000408010210002400109d22], [0x108806010020401001108220210002400109922, k322 + 0x7a720d0007906807961a00f286f5b78f466933794378f3fc35e5fa4fa940003976f43f, 0x8040243010020401008008200208002240109922, 0xf33cc0f3079898d307980799e607987980f3007983cc0f30f379803cc00799e60799e600f33d46eac4, k119, k168, k119, k168 + 0x10000000, 0x8040243010020401008008200201002040109922, k416 - 0x3cc1de67ffffffffffffa4dffff86800000000002d886803c467ffa2fa00000000000903a80, 0x80400420100404010080082002020040801099a2, 0x442010020401000008200204002200109922, 0x10880a010020401001108220210002400109922, 0x108a66030020401001108220200102004109922, 0x108a6e050020401001108220200102008109922, k127, k180 + 0xffffdffffffffffffffffbfdfefffff80, k127, k127 + 0x3ffe20000000, k416 - 0x3cc1e5ffffffffffffffa4dffff86800000000002d886803c467ffa2fa00000000000903a80, k180 + 0xffffe00000000000000037fe0dfffff80, k127 + 0x4000000000000, 0xf6cc003cc1e6102307980799e607987980f3007983cc03ccf379803d398002046001ed98003d4411c4, k127 + 0x10000200000000, 0xf33cc0f307981f5307980799e607987980f3007983cc0f30f379803d398002046001ed98003d46eac4, 0x402010020401000008200210002400109922, k168 + 0xfc003f0000000, 0x1008082010020401001008200210002400109922, k180 + 0xf8003e0000000], [0x10002402110020401000408020210002400109d22], [], [], [], [], [k247, k252, k247 + 0x3cc00000000000000000000000000000000000000000000016c80005b2000079800408c0, k247 + 0x1a940000000000000000000000000000000000000000000003528000d4a0003528000f300, k254, k247 + 0x38f4000000000000000000000000000000000000000000000eb68003ada00071e80000000, k251, k248, k253, k402, k244 + 0x1de680006a5001de76f346a8bcd000ef343cc352800361ac3435462442300, k401, 0x8008000100020000200080000200208000008020000020080002400200000200010024000040000200100400000400900008000080100010000200040000200000010000a3b27, k295 + 0x3cc0f3000000000005b20000797ffff49c00000000797f8687980001e5f86879803cb940, k297, k298, k298 + 0xf300000000000000000000000000000000000000000000001e600007980002d8fffcad80, k300, k295 + 0xf3000f3000000000005b20000797ffff49c00000000797f88660000797ff88660003cb940, k301, k296, k247 + 0x1e5e1a000000000000000000000000000000000000000000000000000000000000000000, k298 + 0x1e5c34000000000000000000000000000000000000000000000000000000000000000000, k234, 0x3ccf300f33cc03ccfa9801e7e6001ed9801e60f300003cfcc00f301e60408c003db30003cde6132685, k235, k314], [0x100806030020401004008100210002400109922, 0x100080420100404010040081002100044001099a2, 0x10100a050020401004008100210002400109f22, 0x402012090020401004008100210002400109d22, 0x100402020100404010040081002100044001099a2, 0x404022110020401004008100210002400109922, k170 - 0xffff03ffc10000000, k184 + 0x2000020000804000100010000300004000, k171 - 0xc007f801f03ffc0ffff000, 0x4040203010020401004008100210002400109922], [], [0x100806030020401004008200210002400109922, 0x804062310020401004008200200102004109922, 0x8040243210020401004008200208002240109922, 0x402062310020401004008200200102008109d22, k120, k170, k120, k170 + 0x10000000, 0x8040243210020401004008200201002040109922, 0x80400420100404010080082002020040801099a2, 0x442210020401004008200204002200109922, 0x10080a050020401004008200210002400109922, 0x100b07830020401004008200200102004109922, 0x100b0b850020401004008200200102008109922, k128 - 0x8000200000000001000, 0x8040303810020401004008200200402010109922, k128 - 0x8000200000000001000, k180, k181, 0x303810020401004008200204002200109922, 0x402012090020401004008200210002400109d22, 0x603010020401004008200210002400109922, 0x402022110020401004008200210002400109d22, 0x402010020401004008200210002400109922, k170 + 0xfc003f0000000, 0x1008082410020401004008200210002400109922, k180 + 0xf8003e0000000], []]⟩
private def g0112 : PLift (Goal 0 1 1 2) := ⟨solve0 []⟩
private def g0113 : PLift (Goal 0 1 1 3) := ⟨solve1 [[k16, k147 + 0x7000000000000, k16, k12, k141 - 0x8040200000000001000, k12, k8, k18, 0x140005030020401008008200200102200109922, k18, k147 - 0x1fffe000000f0003bfff0ffdfffffff80, 0x11000601004040100200808021000408010b9a2, k27, k145, k27, k8, 0x102006090020401010008400200402010109d22, 0x1400050300404010100084002100042001099a2, 0x104006110020401010008400200402020109922, k147, k141 + 0xfff837fe0ffffffffff000, 0x11000601004040101000840020200408010b9a2, 0x1008040300404010100084002100040041099a2, k29, k141 + 0xfff837fe007ffffffff000, k29, k10], [], [k16, 0x14000b230020401010008400208002240109922, k16, k12, k150 + 0x3fffffffe00000000, k12, k8, k18, k150 + 0x1ffffffffe00000000, k18, k27, k157, k27, k8, 0x10200a090020401010008400200402010109d22, k34, 0x140009030020401008008240208002200109922, k34, k34, 0x10800b230020401000408010201002240109922, k143 - 0xfe00000000000ffe08000000200000000, 0x10800b230020401000408020201002240109922, k24, k24, k300 + 0x788d0000000001de6800000000, k27, k304, k27, k150, 0x10200a110020401010008400200402020109d22, k143, 0x10200a090020401000408010200402410109d22, 0x10880a010020401001108220201102400109922, 0x10200a190020401000408020200402420109d22, 0x10100a050020401004008100200202408109f22, k305, 0x10080a070020401004008200200102408109922, k150 + 0x200000000, 0x10800a210020401010008400201002040109922, 0x10800a410020401010008400201002080109922, k29, 0x10200b3b0020401010008400200402670109d22, k29, k10], [k12, k432, k12, k12, k19, k34, k19, k431, k23, 0x4010020401000108004200802000109922, k23, k9, 0x1048201300404010008080402001040041099a2, 0x108000000420000001080000004200080000000a000000028000000120000000200008002400110000000240000000200090000c000000110000000200024000200010000a3b27, 0x205020150040401000808040200204008109ba2, k113, k115, k114, k113, k115, k113, k12, k429 + 0x88b000000000003cc00007961a78c9c01e50d003cbf867fffe937fff8865ffff860e0, k12, k12, k19, k34, k19, 0xf30798000000c5707980f31e607987980f30003cfcc01e6f3003cfcc00003cc0001ed98003d4328e4, k431 + 0x5b2000000000000000000000005b200016c80001e6000000000000000000000000000, k23, 0xf6fffb7fc000400200000000000002000080002000200004000800004002000020000004020000008080000008100000040100f6ff8020000200040001000040000000202210fd926, k23, k9, k12, k12, k0, k1, k2, k1, k2, k0, k2, k0, k429 + 0x1e61023798000000003cc00007961af249c03cb0d00f2fffffffffffffffffffffff953e0, k430, k429 + 0x7983db4e60000000003cc00007961dcb49c0f2f0d01e5fffffffffffffffffffffffc2ce0, k88, k88, k79, k78, k79, k78, k460, k79, k79, k79, k79, 0x4a9f49e5000ee6b2f7368447fe6dcd66a1b2c4e7f8411fe7cb4179dcd68b9aca7735a2e6b2bb9acdb9aca7735a2e6b287735943b9acbdcd6503b9ae7d2ff4b8359f3d163ff2f7394dbb86b9f359403b9b41359403b9ca6d6500ee7a0eb280ee6d04d6500ee6d06b6ef48f7ae8, 0x42000000084000000108000000420008000400320000000280000000200000002400040039000100002000400002000000680004002000010008000000018000000000000fdb27, k0, k1, k2, k1, k293 + 0x1e5fffa6b6d0007d4bff875c2fee3d8e01f56cbe1d564833e293faaee661de776900, k293 + 0x1e5fffa89cd000f6cbff875c2fee3d8e03db6cbe1d5a1433e387024704c3c4861f80, k2, k0, k2, k0, k88, 0x159fd80acfec00000002b3fb0159fd80567f60567f602b3fb0159fd80159fd8567f602b3fb00acfec0acfec00acfec2b3fb00acfec0acfec0159fd82b3fb002b3fb0acfec002b3fb159fd8000567f759fd800159fed9fd8000567f8b3fb0000567fb67f6000567f6567f6000567f600000000ad0173fb00000acfec0000000acfec2b3fb0015a084fec00002b3fb2b3fb0002b4a8ad1de3bcd72a, k88, k79, k78, k79, k78, k79, k79, k79, k79, k12, k12, k0, k1, k2, k1, k293 + 0x1e5fffa6b6d0007d4bff8763c7ee3f7401f5a97e1d564833e293facd4661de776900, k293 + 0x1e5fffa89cd000f6cbff8763c7ee3f7403dba97e1d5a1433e387026564c3c4861f80, k2, k0, k2, k0], [0x400812030020401000108004210002400109922, 0x4080120100404010100080402100044001099a2, 0x401012050020401000108008210002400109f22, k45, k45, k42, k43, 0x2040000002100000020001000021000080002000200002000800020002000020008000010020000010000200100000800100808000200400000208080002004000002012b0f2726, k43, k48, 0x25f83cc3cc0f307983cc7981e61e61a947981e60004fbc0012fc000408c3cc5b20f307980f31e616cb145, k48, k42, k49, 0x440011090020401008008200210002400109922, k49, 0x408012210020401001008040210002400109922, 0x4000100100404010100080002100044001099a2, 0x41001201004040100200808021000440010b9a2, 0x402010090040401010008010210004400109da2, k54, 0x4000100100404010010080002100044001099a2, k54, k44], [0x804a22030020401000108004210002400109922, 0x1e612fc1e60f307992fc7981e61e607987980f31e6003d39800f307983d398007b66001ed98003d433304, 0x402a22050020401000108008210002400109d22, k90, 0xf6cc00f3f3000f6cc798007b6600025f80079803cc3cc12fc0003cc3cc0b640007983cc07983cc2a85, k90, k76 - 0x10000, k76, k79, k76, k79, k79, k79, k79, k362 - 0xe3c8e0c9c00000000000000000001e50d00794340006a4ff86bcbfe1af2ff86bcc00000000, k80, k362 - 0xe3c8e0c9c00000000000000000001e23400788d00005b1ff86bcbfe1af2ff86bcc00000000, k77, 0xf6cc00f3f3000f6cc798007b66003d398007987981e679bcc007981ed983cc1e60f3079800f30b8e85, k77, k80, k80, k80, k80], [0x400822030020401000108004210002400109922, 0x404022310020401000808060200102004109922, 0x440023290020401008008240208002240109922, 0x402022390020401000408060200102008109d22, k164, k159, 0x400022210020401000008040208002200109922, k159 + 0x10000000, 0x440023290020401008008240201002040109922, k167 - 0x8040200000000001000, k360 + 0xef340000000000000000001de6800000000000000000000000000000000000000000, k164 + 0x4000100000000, k167 - 0x8040200fffe40001000, 0x400022210020401000008440204002200109922, k164, 0x400822050020401000108008210002400109922, k45, k45, k42, k43, k357, k43, k48, k355 + 0x1e600b640000016c80000797ffe2197ffff0d0000006c0, k48, k42, k49, 0x400021090020401000008200210002400109922, k49, k159 + 0xfc003f0000000, k159 + 0x20000000000000004000fc003f0000000, k54, 0x408023290020401001008640210002400109922, k54, k44], [], [], [], [], [], [k83], [k3], [k83], [k3]]⟩

/-
FAR nonhalting certificates for write-1 transition at state 1 blank, hole at (2, 1).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/
private def g1000 : PLift (Goal 1 0 0 0) := ⟨solve0 [k200 + 0x4000000000100083c020c000300001000]⟩
private def g1001 : PLift (Goal 1 0 0 1) := ⟨solve0 [k202 + 0xc0083c020f0003c0001000]⟩
private def g1002 : PLift (Goal 1 0 0 2) := ⟨solve0 [k200 + 0x100083c020c000300001000]⟩
private def g1003 : PLift (Goal 1 0 0 3) := ⟨solve1 [[k41], [0xcc82204089e0, k95 + 0x20000, 0xcc82204089e0, 0xcc82024089e0, 0x200800100204008000100804000040001069a2, 0xcc82024089e0, k63 - 0x8010000, k63 - 0x4000000, 0x200800100204008000101004000040001069a2, k63 - 0x4000000, k291 + 0x79800000000001e6d4a03cc000000000000000079800000000000000000, k292, k292 + 0xf2ffff868f3003ca19ffffffffffffff0d00000000000, k291, 0x7981e60007980799e601e67980798f300f33cc03cc798079800007980001e9cc003d1d3b04, k66 - 0x70000, 0x2400048100c64008100814000208840100805e3, k66 - 0x70000, k95 - 0x20000, 0x2400048100d84008100814000220900402051e3, k95 - 0x20000, k268 - 0x2045fffcea3fffbc218007961ae3d71f72ff682f300ef33ffff0bfe4980001de7a180, k95, k95, k95, 0x2400048100c04008100814000280c02010081e3], [k41], [0x1e626fa300b6604693aa2981e61e601e67980799e6003d39803cde60079801e61e601e7e60079bdd36d84, 0x1e6455a302233b66118ff981e61e601e67980799e60079f9803cde60079800f33cc0799e600f33dd377a4, k36, k111, k36, k0, k57, k72, k57, k72, k0, k72, k0, k37, k63, k37, k1, k57, k71, k57, k63, k270 + 0xeb680000001e2a606d88d0007595c5bb65f1889eb6f5b65f1885340, k63, k71, k1, k71, k1, k39, k94, k39, k2, 0x80004180200600600001809800006126008000040020000200080000800200001000000802000004008000010010000020020003000020008000080190000100600000201310e6ca6, k72, k64, k64, k72, k2, k72, k2, k37, k63, k37, k1, k57, k71, k57, k63, k63, k71, k1, k71, k1, k268 + 0xf2ffffe1a00000000017b367ff869e51c2ac68d0097d0d0000003cc0f401b661a1c91a83a0, k290, k268 + 0xf2fffffe19ffff49c001460e7ff867ff58e8671c30f2f2b5ffffc70c0f4094e8001c7ae0460, 0x7d4c001f530003ea679803cde613ef79807980088b000222cf303cc1ed983cc1e702303cc3cc1e98c5, k290, k267, 0xc00040003000000002000000004000000080002000200004000800008002000010004000020008000080010000100020000200c0000020300000080a00000100400000202210ff4a6, k268 + 0xf2fffffe19ffff0df30137399ff868789c28856d5c16bccfffffc34f3f3fa79a001c7ae7de0, 0x7d4c001f530003ea679800111613f34580798f30f303cc409ba98001ed9800f4e7026cfcc3cc1f1245, k38, k94, k38, k2, k58, k72, k58, k64, k64, k72, k2, k72, k2, 0x2400088100c04008100814000480c01010081e3, k421, 0x2400088100c04008100814000480c02010081e3], [k60], [0x14c82024809e0, 0x8400108100c7c008002858040900814000201e3, 0x14c82024809e0, 0x14c82024089e0, 0x14c82024089e0, k68, k69, k72, k69, k349 - 0xf4e60001e6000069b82016c8f2c22d7032bda72c356fd27ca6bcb5f37c7be58496ac0, 0x3ba23d59400ee88f56500077447ab28077447ab280077447ac166b2fa08c3c080a7735de817c83b9b059aca0003c8935283b9aca003d77a050000f60bb4006d4773597b9ad1ea8ed400007735cf9e83acbdcd65ee6d0c4b861dc3d075940773597b9aca7735a2e7b0491ed1d889, k72, k68, k72, k72, k93 - 0xbfc0000, k73, k93 - 0xbfc0000, k68 + 0x8080000, 0x8400108100de40080209c0400900904002051e3, k68 + 0x8080000, k323 - 0xf4e5fffbd8dfffc3033ff8a4a1af2ff88601130ee5bba7ffffffefe0529e419764ec0, k73, k68 + 0x80000, k73, k73], [k60], [0x1e626fa300b6604693aa2981e61e601e679807980079bcc007d4c001ed9801e61e601e7e60079bdd36d84, 0x306a6c8111bb230691e67981e61e607987980798007a73001e6f3001eda41a4079bcc007a91603d067844, k347, 0x1e6a07a3029c7ea617caa981e61e601e679807980079f98007d4c001ed98025fbcc097fe6025fbdd377a4, 0x1e7ee8b007d6a7e70ca17981e61e601e679807980079bcc007d4c001ed9803cc1e63cc1e607983dd36d84, 0x20476c801ebb220461e67981e61e607987980798007a73001e6f3001ed987980799e600799e603d067844, k327 + 0x31583404be0d012f834000025f0680e4c30025f0862340, 0x2d90f300f33cc2d900007981e61e607987980798007a73001e6f3001ed9bcc007a730007a73003d067844, k428, k428, 0x1e6821a300b67ea63891c181e61e601e67980798001e9cc01e9cc003d39801e61e601e7e60079bdd36d84, 0x306a6c80f34459ed98007981e61e607987980798007a730007a73003d3a41a4079bcc00799e603d067844, 0x1e6455a302233b66118ff981e61e601e67980798003d39801e9cc003d39800f33cc0799e600f33dd377a4, 0x1e6821a30222fea617caa981e61e601e67980798003d39801e9cc003d39801e63cc0799e602d93dd377a4, k349 - 0x1e5fffe1268007b660016c70cffe25641eda73000f6bcd07a6f4ae67e25260f2fc40, k347, k419, 0x1ed9f98079c459f541167981e61e601e67980798001e9cc01e9cc003d3981e601e7e601e63cc03dd36d84, 0x222c0003cc3cc25f8f307981e61e601e67980798001e9cc01e9cc003d398f3001f53001e7e6003dd36d84, 0x1e6a07a3029c7ea617caa981e61e601e67980798009859802634c009859801e63cc01e7e60079bdd377a4, k347 + 0xf2fffffffffffe1a7983cc0f300003cc0000000f3000000000007983cc0, k416, k418, k417, k327, k325 - 0xf300001e600000000007aafc016c8000000000004bf000000000000000003cc00000f30000, k344 + 0xf11a0002d900002dccbff867e2186e9886688a8a4b0569a5814e45a1b2f944298a100, k325 - 0xf300001e6000000000000000016c7fffffffffe19ffffffffffffff867858c0d0000f30000, k348, k323 + 0xf2ffffe1a0000ef34016d3640075b4f21d23779a3cc779abdd803cc00101fad61dcd8ae360, k167 - 0x8fff7c0007fff4bf802f1f3fc7f1027bf, k420, k167 - 0x8fff7c0007fff4be802f1f3fc7f1027bf], [k66], [], [k66], [], [k74], [k3], [k74], [k3]]⟩
private def g1010 : PLift (Goal 1 0 1 0) := ⟨solve1 [[k200 + 0x20000000000107fc420c000300001000], [0x207820c4089e0, k203 + 0x3000040000000, 0x207820c4089e0, k188 - 0x20000000007ffff7f7fe003fe010002f80, k106, k201, k106, k203, k203 + 0x1000040000000, k201, k21, k61, k21, k61, 0x2d97983cc0000f3000025f85b31160000798079800904bcc222c0001e603cc5b302301e60f30000003c85, k172, 0x2d90003db3000f3000025f85b38ae0000798079800904800222c0001e603cc5b20f301e60f30000003c85, k61, k61, k172, k111, k174 - 0x20000800000000000000000004000, k111, k21 - 0x10000, k61, k21 - 0x10000, k61, 0x46820c4409e0, k97, 0x46820c4409e0, k61, k61, k87, k97, k87, k111 + 0x8000200000000, k140, k273 + 0x3cc0000f2ffffe1a000000000000000000000000000, k149 + 0x7ffffffff00000000, k111, 0x2d97983cc0000f3000025f85b311600007980f3000904bcc222c0001e603cc5b302303cc1e60000003c85, k173, k162, k173, k111, k179 - 0x200007fffffffffffffffffffc000, k111], [k200 + 0x40000000000207fc820c000300001200], [k103, k453 + 0x7ffff0001ffffc0007ffff0001ffffe000fffff800400002ffffffffe0040000fe0200004f7ffc0013efffe803fe080000bfe000010ff7fc001fff0fe801ffe0bdefbd701, k103, k102 - 0x10000, k102, k15, k61, k15, k2, k79, k61, k186, k61, k186, k79, k2, k79, k2, k102, k14, k61, k14, k2, k48, k79, k48, k61, k187, k61, k187, k79, k2, k79, k2, k8 + 0x10000, k61, k8 + 0x10000, k0, k68, k320 + 0x1e234000000001e22c6bccf300f2ff86bccf4e60008118788c0d00088b3cc0, k61, k61, k68, k0, k68, k0, k14, k61, k14, k2, k48, k79, k48, k129 - 0x200007ffffffffff8000000004000, k61, k61, k79, k2, k79, k2, k8, k273, k8, k0, k42, k79, k42, k320 + 0xef34000000000ef2c6bccf300f2ff86bccf30000079803bcd00000811bcc0, k79, k0, k79, k0], [k200 + 0x80000000000407fd020c000300001400], [k201 + 0x8000c000300000000], [k200 + 0x100000000000807fe020c000300001000], [], [k200 + 0x20000000000100800020c000300002000], [], [k200 + 0x40000000000200804020c000300001000], [], [k203 + 0x8000f0003c0000000], [0x1800041100204008008104804100044001069a2, 0xcf821e4089e0, 0x40900808100204008040105004040040801069a2, 0xcf821e4089e0, k65, 0x40100808100204008040101004040041001069a2, k65, 0xee6b2bb9acaee6b36e6b45cd66dcd653b9acaee6b2bb9acea817d061e62aac6a00002cb417800046c7d00187128e6b28000438558f1cd65077359401ddc4bb498797da13ec735941dcd6500773597b9aca077368483a17bc6454d8594000ee6b290c38c8a9b0b2f7399a88b09, 0x40800808100204008040105004010040401069a2, 0x40800808100204008040105004020040801069a2, k97, 0x40100808100204008040101004040041001069a2, k97, 0x2800081100204008008104804100044001069a2, k101, k433, k101, k0, k1, k2, k1, k255 + 0xd4a0000000000d48937ffe385fffe95294d4a000, k2, k0, k2, k0, 0x4800104100204008020105004100044001069a2, k306 - 0x5b1ffe12680005b5cbe1249a00003cbe1a0000000000016c7ff849621040, 0x8800204100204008020105004100044001069a2, 0x10800408100204008040105004100044001069a2, 0x20800808100204008040105004100044001069a2, 0x40801000100204008000104004100044001069a2, 0xf3000222c0007d4c0025f825f9e600025f825f8f318ae3cc3cc03cc97e79862b9e6097e79825f9302e05, 0x10f821e4089e0, 0x2000080008000200048000800080002800000012000000048000400060000000408000002100010001200040000200000080000c000400110000000200010000200010000a3b27, 0x10f821e4089e0, k68, k69, k79, k69, k79, k68, k79, k79, k391 + 0xb64f3000000000003ca919af31c7a0007799c33e1a6c0], [0x20982104089e0, 0x2b3fb00000000acfec0567f602b3fb00acfec0acfec0567f602b3fb0159fd80acfec01b07ce2b3fb002b3fb0acfec00acfec2b3fb000567f6acfec00acfec2b3fb000567f6acfec00159fd959fd8002b3fb567f6000acfec159fd8002b3fdb3fb000567f62b3fb000567f6567f6000acfec00000000acfec00000002b3fb567f60000ad553f6000015a02e7f60000159fe583e70002b5ac2b3dfd841a2a, 0x20982104089e0, k27, k121 - 0x200007fffffdfffffffffffffc000, k27, k79, k53, k79, k53, k130 - 0x200007ffff7fffdffffffffffb000, k79, k79, k79, k7, k107, k27, k27, k79, k53, k79, k53, k184 + 0x1000000000008008200200000000009000, k79, k79, k79, k7, k107, k274 + 0xb640002d900003cc000000000000000000016c800, k350 + 0xb640002d900003cc000000000000000000016c800, k217 - 0x79800016c80005b200007970cffffc33ffff867ffffffffffffffff867ffffc34000, k381 + 0xb640002d900003cc000000000000000000016c800, 0x38f5c7a0f344583cc1e67981e61e607987980798f300f30f300f379807a63d0079bcc00820b003d067844, k409 - 0x16c80005b20000797fffffffffffffffffffffffffffffffffffffffc34000, 0x1e61a940003cc00001e67981e61e607987980798f300f30f300f3798079f980079800008118003d067844, k26, k96 + 0x8000000, k26, k79, k52, k79, k52, k67, 0x1004020101002040080801020040400410010e9a2, k67, k184 + 0x1000000000008008200204000000009000, k79, k79, k79, k7, k246 + 0xb640002d900003cc000000000000000000016c800, k441 + 0x140000000500000000000000005100003fe040000fff38000000040000ff807ff80000fff000001ffe000141ffe0000000000000, k291 + 0xf302411fffac68d001e419ffffffff1bf33fc70c3cc0788dd0daa53529daaa3d3677c1bf, k79, k79, k320 + 0x79800000000007980001e60000797ffff0d0000000000, 0x7983cc1e9db3079f987980799e601e67980798f300f33cc03cc7980798f30079bcc01eea9603e17d304, 0x1e6079879bea60f37987980799e601e67980798f300f33cc03cc7980798f30079bcc01eec7c03e1f6b04, k79, k79, k79, k7, k26, k96 + 0x8000000, k26, k79, k52, k79, k52, k130 - 0x200007ffff7fffdf7ffffffffb000, k67, k67, k79, k79, k79, k7, k25, k25, k79, k53, k79, k53, k320, k79, k79, k79, k6], [k12, 0x1808044100204008020104804060040801069a2, k12, k8, k18, 0x1208048100204008040101044048041001069a2, k18, 0x1800042100204008010104004010040401079a2, 0x1800040100204008000104004100040001069a2, 0x1800044100204008020104004020040801069a2, 0x1808040300204008001104044100040041069a2, k28, k140 - 0x7ffff800000000000, k28, k8, k441, 0x200001001000008022000010180100048000040020000200080000400200001000000001002000008008002010020010020000020010000100080000200100000400201252c6c26, 0x2000100020010000080040000080104008000040020000800080000400200001000800000800080004008000010020000020000800008010000040008000100020000204210a5c26, 0x2000100100010000080040000080104008000040020000800080000400200001000800000800080004008000010020000020001000008008000040020000100040000204210a5c26, k442, k273 - 0xf20d003cc0000f2056bcc3adaf2ff86bcc3ea60f307983c85260f3079bcc0, k12, 0x2810088100204008040105084040040801069a2, k12, k8, k18, 0x2010080100204008000100004000041001069a2, k18, 0x25f800204600081180025f80f31e60f325f80f3079930b4e63cc07983cc007e3f001e9cc007a73079ee05, 0x2800082100204008010104004010040401079a2, 0x2800084100204008020104004020040801069a2, k28, 0x2840081100204008008104204008044801069a2, k28, k8, k12, k433, k12, k0, k1, k2, k1, k257 + 0xd4a0000000000d48937ffe385fffe943645b2000, k2, k0, k2, k0, k45, 0x8000400081004000204000000200000800004002000040008000100020000100080000080200000400000002000000002000000000828c800040080000200100000200c10a5726, k45, k42, k43, k46, k43, k424 - 0x7970d000000000000f2867fffe1a00f27eebcb297af2ff86bcb2d3e6800779dca37e6800000000, k46, k46, k42, k306 + 0x3ea60000000003ea60000000003cc00000000000000000fa9fd88c0, 0x8800200100204008000104004100044001069a2, 0x40801008100204008040105004100044001069a2, 0xf3000222c0007d4c0025f81e61e600025f81e607996c81e63cc07987987985b21e607987981e60f36e05, k84 + 0xffc8000, 0x2000080008000200048000800080002800000026000000098000400060000000910000000440010001100040000400000010000c000400110000000200024000200010000a3b27, k84 + 0xffc8000, k79, k78, k79, k78, 0x1e602046000799e6025f80f31e60f325f80f3079930b4e63cc07983cc007e3f001e9cc007a73079ee05, k79, k79, k79, k79, k393 + 0xf3000000000003ca919af31c7a0007799c33e1a6c0]]⟩
private def g1011 : PLift (Goal 1 0 1 1) := ⟨solve0 []⟩
private def g1012 : PLift (Goal 1 0 1 2) := ⟨solve0 [0x1800040300204008100104004100044001069a2, k196 + 0x80400000000000008000200000000001000, 0x280008050020400810010400410004400106ba2, k196 + 0x401fffffffff0107c04200000000001000, 0x1800201100204008008100804001040041069a2, 0x140801008100204008040100804040040801069a2, 0x2800201100204008008100804002040081069a2, k137 - 0x4000100000000, 0x20800804100204008020100804004040101069a2, k137, 0x20800804100204008020100804008040201069a2, k199, k199 + 0x1000040000000, k137, k259 + 0x7906801e41a007902b5e5fc35e5ffc35e600ef3400ef35e428f51e7bae740, k265, k196 + 0x803fffffffff0207c08200000000001200, 0x1800040300204008001100044001040041069a2, k259 + 0x7980001e6000075b7cbed04f2ffc37cbf0ccad7ffcad81e5cad0a47f740, 0x280008050020400800210008400204008106ba2, k136, k136 + 0x400010000000, k136 + 0x100000000, k136 + 0x800020000000, k136 + 0x4000100000000, k265 + 0xf300003cc0000f30001e5ffff0d00001e5ff0d00007983cbf0d0f30798000, k136 + 0x8000200000000, k265 + 0x1e5ffff0d00001e6000000000000000000000000000, k196 + 0x1007fffffffff0407c10200000000001400, k196 - 0xfff82ffdfffffffffff000, k196 + 0x200ffffffffff0807c20200000000001000, k196 + 0x401ffffffffff1007c40200000000002000, k196 + 0x803ffffffffff2007c80200000000001000, k199 + 0x8000f0003c0000000, 0x1801a0d100204008068105a04001040041069a2, k259 + 0x1e600000000001e5cad7ffcad7fffcad0a47f740, 0x2801a0d100204008068105a04002040081069a2, k138, k259 + 0x1c7a0000000001c7a00000000000000071ec82400, k139, k259 + 0xd4a0000000000d4a3cbfffe1a00003e9e77e6400, k138 + 0x4000100000000, k259 + 0x7961a0000000079628f3400ef34000ef338e143400, k138 + 0x8000200000000, k259 + 0x3ca1a000000003ca382340075b4001e2338e143400, 0x1800040300204008001104044001040041069a2, k262 + 0x1e600000000001e5cad7ffcad7fffcad0a47f740, 0x280008050020400800210408400204008106ba2, k138, k262 + 0x1c7a0000000001c7a000000000000000eb704e400, k139, k262 + 0xd4a0000000000d4a3cbfffe1a00003dab704e400, k138 + 0x4000100000000, k262 + 0x7961a0000000079628f3400ef34000ef338e143400, k138 + 0x8000200000000, k262 + 0x3ca1a000000003ca382340075b4001e2338e143400, 0x480010090020400810010400410004400106da2, k198 + 0xc0083c020f0003c0001000, 0x8800201100204008100104004100044001069a2, 0x10800402100204008100104004100044001079a2, k197, 0x20800804100204008100104004100044001069a2, k197, 0x40801008100204008100104004100044001069a2]⟩
private def g1013 : PLift (Goal 1 0 1 3) := ⟨solve1 [[k16, k16, k12, k140, k12, k8, k18, k140 + 0x80000000000000000, k18, k27, k145 - 0x200007ffff7fbfe00000000003000, k27, k8, k19, 0x1ed9801e61e602e119180799e6079879807980f303cc5b21e60f3079803cc1e63cc0f303cc3dc43664, k19, k17, k18, 0x1020048b0020400806d10100400404010106da2, k18, 0x1020040100204008100100004004040101069a2, 0x1ed9801e61e602e119180799e60798798079807983cc3cc1e60f3079803cc1e63cc0f303cc3dc43664, 0x1020040b0020400810010004400404010106da2, k35, 0x1e60001e61e601e607980799e6079879807980f307980799e6000079803cc3cc3cc0f303cc3dc44084, k35, k18, 0x1200048300204008100104004100041001069a2, k19, 0x3ced9007d88c02e837980f31e601e679807981e60f307983cc1e607980f307983cc1e607983d59fe64, k19, k17, k18, k145 - 0x1000200008007f7f3fe00000000003000, k18, 0x3ccf3007d88c02ede9980f31e601e6798079807983cc7983cc0f3079803cc1e63cc1e607983d59ea24, k35, k145 - 0x200007ffffffdfe00402000004080, k35, k18, k140 + 0x10000380010000000000000, 0x1008040300204008100104004100040041069a2, k29, k140 + 0x10000380000800000000000, k29, k10], [0x111600f37d4c3f2fa316c81e61e601e679807980079bcc007d4c001ed9801e61e601e7e60079bdd36d84, 0x11160f307d99d86fb770181e61e601e6798079811163cc079bcc26eb79801e61e601e7e60079bdd36d84, 0x204603cc7d4cf5d9f344581e61e601e67980798003d39801e9cc003d39801e63cc01e7e60079bdd3f124, 0x111600f37d4d322fa353881e61e601e6798079800981cc007d4c009859801e61e601e7e60079bdd36d84, k445 + 0x700000003dfff0000efffc0005a0000000000000000000000000000000000000f80400003c0000001e00000003c0000000000040000bfffffffe7fffffffdfffffffe20000, 0x2000100000401000001040000080100008000040020000800080000400200001000080000801000004000800010002000020000008008000100040000080100000200204210a5c26, 0x2000100000408000001040000080100008000040020000800080000400200001000020000800080004004000010030000020000008008000100040000080100000200204210a5c26, 0x10000080004040000010580000e614020800004002000080008000040020000100008000040020000100200001000400002000000800400010001000008010000020020421081c26, 0x10000004002000080020400040e410007800004002000080008000040020000100000008040000100100000081000000202000000800400002001000020010000040020421081c26, k445 + 0xf00040003e0000000f00000003a000000000000000000000000000000000001ff80000007c0200001e000000c3c00000000000000004002000000000000000000001e02000, k445, k446, 0x10000080002000100020401000e410070800004002000080008000040020000100000080040000200100002001000004002000000800400002001000020010000040020421081c26, 0x20001000004080000020440000c411620800004002000080008000040020000100008000040100000200080001000200002000000800400004002000020010000040020421083c26, k445 + 0xf000403ffe00000fff00000403a000000000000000000000000000000000007ff800007ffc02001ffe000003ffc00000000000000004002000000000000000000001e02000, 0x10230000f6cc027ed307981e61e601e6798079800003d39803cde60079800799e60799e600f33dd36d84, 0x204604bf7d4c3f99f353881e61e601e679807980079f98007d4c001ed98025fbcc097fe6025fbdd3f124, k268 + 0xf2fffe1a00002da6c81a921a00f2fff58e8671c316c72b5ffc3f64f2158ae164310ac01de0, 0x344436a57d4c3d57e016c81e61e607987980798007a730007a73003d3980352f9801e6798079bd067844, 0xf30000003cc02607307981e61e601e6798079800003cc0003cc000079800001e60001e600003dd36d84, 0xa20000002880144000000400001000000080002000200004000800010002000010000000010028800040040000200000000200a2000010288000040a20000201000000204410dd726, k269 - 0x1c79fffc33867f8ddb3fe1a810f7cb8450ce9b1434003b1896dea74e1dbced6deaf00, k269 - 0x1c79fffc16197f867fffe1a62b714b0adfff6fb800000001e5fff05867e5fff0cf880, k269 - 0x1c79fffa4e797f8e17ffe1a62b714b0adfff6fb7fff4d8c1e51c1939ad0a3851c2880, 0x2400050100c04010100814000480c01010081e3, 0x2400050100c04010100814000480c02010081e3], [k16, 0x10000000080000000220000000480028000040020000800080000400200001000800000802000004008000010020000020002000008000000040400000100080000204210a5c26, k16, k12, k149 + 0x7ffffffff00000000, k12, k8, k18, k149 + 0xfffffffff00000000, k18, k27, k156, k27, k8, k19, 0x1ed9800f379804c719180799e6079879807980f303cc5b21e60f3079803cc1e63cc0f303cc3dc43664, k19, k17, k18, 0x2020088d0020400806e10100400404010106fa2, k18, 0x2020080100204008100100004004040101069a2, k259 - 0x16c7ff1497fff86f97f869e5ff86fc58f889ef7ada2d8f886603c833ffff2b60003bbff2c1, 0x2020080d0020400810010008400404010106fa2, k35, k259 - 0x16c7ff1497fff86f97f869e5ff86fc58f88a24a2d763bf886603c833ffff2b60003bbff2c1, k35, k18, k34, 0x3d3b661119cc054130f80799e6079879807980f307983db4e60f3079bcc003db4e60f6cc003dc47d44, k34, k34, k149 + 0x100000000000000000, k24, k24, k27, k27, k149, k19, k279 + 0xf300000000000000000000000000000, k19, k17, k18, k153 - 0x1000000000007f7f1fe0000001ffff000, k18, k279, k35, k156, k35, k18, k148 + 0x208008200000300001000, 0x202008090020400800410010400404400106da2, 0x1bd5484ce602b6ea1e8dea7893661a4feff8c14f008951c32918e28a78e2eeefe629e0112a317000000000037a918e28a78044a8c5c000000001bd48c71453c0225462e0000000006f5231c514f008b0ed4471453c0233307438a29e0181f548c514f00896d600c71453c024152638a27c67be6d9817053c02257dd718e28a780451817f1c514f00b3105e29e7da0337f72f4638a29e0112a317000000001bd48c71453c1fb71b66598fc2479e0b718e28a780c1e53dbdb78e09a846f5be365a2c0ac8492c38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e0113126931c514f00c0faa4628a78045876a238a29e01208d5d38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e011381bb638a29e014a4c2fe28a78044aa8308c71453c100f8c66a29e0112a4d448c71453c39ce5f108a78044a8ccb5231c515078409318e989b0bfd5cfcb2fb0dfb1732313fa78044a8c93a918e28a7804823574e28a780451817f1c514f38326a6e0a78044a8c77d48c71453c0225462e000000000dea4638a29e0112a31700000000037a918e28a78044a8c5c0000000006f5231c5155f5ac6ddccf0089518c5ea4638a29e0112a31700e061ad2fe2975b76661bb34a528a78044a8c93a918e28a780607d5231453c02254d23231c514f00897b4a52a9e7da11222f7da29e0112a31714df6954f5aa4a63092ec7df9a7781e45bb68da7a918e4022f45d7f5e5b0bfd4f12a46b843c2606044a8c5c06f5231c5f3946c2d2cde49cccf7112a317001bd48c74bfcd904dedae44a8c5c0006f5231c514f0089518b80000000037a918e28a78044a8c93a918e28a85ee90c4fe9e0112a3f5a4638a29e1ce72fbfee54e4afbe324a8c5c00037a918e28a78044a8ccb5231c5186a9a2379089927333dc44a8c5c0000dea4638a29e0112a31700000000001bd48c71453c0228f868a70b31f8809c6afe8a78044a9c038effb6f1c82a1e10c2dd2930d1d028c5c00000dea48e27bd697b8b0c0dd6d3eddc137e60b9953c4cc3a, k155 + 0x380000000, 0x201008050020400804010100400204400106ba2, 0x801000008004000024010000050040800004002000080008000040020000100002000040000800400002001002084002008000000400080004080200010200000020423085c26, 0x201008050020400808010200400204400106ba2, k149 + 0x300000000, k29, k279 + 0x798002045ffffffffffffffffffe1dcbff86f97ff0ee6000000001e60009ff1800003cc0, k279 + 0xf300003ee2c00000000000000000079800098d30000f300000000001e60009ff1800000000, k153 + 0x3ffffffffffa07fe8200000060001200, k278 + 0xb640002d900003cc00000000000005b200016c800, k153 - 0x800000000003f800fdffffffbfffec00, k153 - 0x1000000000007f7f1fdffffffbffff000, k155, k280, k153 + 0x8400000000038080e0200000168001200, k156 + 0x60000000, 0x2040091500204008080102004008040a010eba2, k155, k29, k10], [0x1e61e60f30b6511688b53881e61e601e67980799e6003d39803cde60079801e61e601e7e60079bdd36d84, k289 - 0x5c8c7f0d000000019ac7ac067fffe19ffff8e185c8d720d003cc1e60f3000, k12, k111, k12, k0, k47, k79, k47, k79, k0, k79, k0, k19, k19, k1, k47, k78, k47, k268 + 0xf2868000001d7c2a54a500006a50075b4f306a5f28ddb4d2c092700, k78, k1, k78, k1, k34, k112, k34, k2, 0x8000400c2006000300018000c0006100308000040020000200080000800200001000000802000004008000010010000020020003000020008000080190000100600000201318e6ca6, k79, k79, k2, k79, k2, k19, k19, k1, k47, k78, k47, k78, k1, k78, k1, k268 + 0x13e76800001e51c2ac68d0097d0d0000003cc0f401b661a1c82783a0, k289, k268 + 0x1022fffffffffff49c001bf8e800f2fff58e8671c316c72b5ffffc70c0f4094e8001c7ae0460, k293 + 0x1e5fffa89cd017bb00016c619f863ba9e60f303add5a146fb0870228a4c3c4861f80, k289, k268, k268 + 0x1022fffffffffff0df301bfe9a00f30789c28856d5c903ccfffffc34f3f409a9a001c7ae7de0, k293 + 0x1e5fffa4e00017becc016c70c7ee3f7403dba97e1d5a1433e387026564c3c4869900, k23, k112, k23, k2, k48, k79, k48, k79, k2, k79, k2, 0x2400090100c04010100814000480c01010081e3, k421, 0x2400090100c04010100814000480c02010081e3], [k45, k318 - 0x3c83f64e2ddf2ff867fffe1a00000003c824cfffbf743ca13598baac6db1ff0d797fc2a62c21, k45, k45, k50, k56, k50, 0x4008100100204008001100044100040001069a2, k311 + 0xb2743cc0eb772fe937ffffffffff867ff2aa9bfe1819ff2b6001a93a4ee3cf05a4bfffe18b60, 0x4008100b0020400800110004410004010106da2, k55, 0xf30000f3003ccf3007980799e607987980798001ed9801e7e6001ed9807983ccf300f300003dc44084, k55, k45, k45, k306 - 0xb63fffffe1267ff8e17ffe19ffff8e1f9058d1e452f47942c6ddb0d4829400071e7fc2cec3c1, k45, k45, k50, k56, k50, 0x401010050020400800108008400002400107f22, 0x1e605b23cfd39903237980f31e601e67980798007a73001e9cc003d3987980799e601e63cc03d5e0724, k55, k311 + 0xb2747980e3cfffe937ffffffffff867ff49467fd2519ff49c0003cbc34e3cf10cbffffe19580, k55, k45, k45, k45, k42, k43, k43, k48, k48, k42, k49, 0x420010890020400806410100410004400106da2, k49, 0x4000100100204008100100004100044001069a2, 0x402010090020400810010010410004400106da2, k54, 0x4000100100204008020100004100044001069a2, k54, k44], [k90, k415, k90, k90, k90 + 0x8000, k92 - 0x8000, k90 + 0x8000, 0x4000000480000000000020000000010080000000480c00000000080012000000000004800020001082400000012000000200004800480000002400000092008000400000000080000010000000000800000400000000020000010000000040000000400000000400000010000000001000000400000000080000010000000000800000000000010000400000000000100040000000000004000400000000008000200000000000080001000000000000200080000000000010001000000000000100010000000100000000004000001000000000400000040000000004000080000000002000000800000000010000002000000000800000100000000010000001000000000100098380804a608ddd85a2e, 0x8209008100204008001100044100041001069a2, k414, 0x8209008100204008001100044100041001069a2, k91, 0xf307a7307b6702307ab7580799e607987980798001ed9801e7e6001ed9bd3983dc4160f710583dc44084, k91, k92, k81 + 0x40000, k173 + 0x7fffffffffffffffffffbffff00000000, k77 - 0x70000, k82, k77 - 0x70000, k81, k81, k82, k82, k82, k82, k90, 0x8211008100204008002100084040040801069a2, k90, k90, k90 + 0x8000, k92 - 0x8000, k90 + 0x8000, 0x8211008100204008002100084000044001069a2, k412, k91, k413, k91, k92, k90, k90, k76 - 0x10000, k76, k79, k76, k344 + 0x1e5fffffe1dcc1de772fff8a4bf8e18005d051c28865c3b983cc0, 0x2d1ec66a15c73805a3c3a72a4f8e70168f63350ae39cb47b19a8571ce0168f0e9ca93e39c168f63350ae39c0168f63350b981447ccdc76b6aea549f2827847d27f847c7923c2410ba11f1ce00003865966e6e9e11f49fe11f1ce0168fbd712ec7923c23e39c00b5e13856c6700001c337faf68873805a3c3a72a4f8e9d784e15b19c00005a3c23e66de11f7cbfe621d5c00005a3c3a72a5ad5f47ccdbc23e3b28f1f87eff8e705a3c7e2b07681b45611f336f08f8eca3c7e1fbfe39c5a3c23e66de11f2283c23e39c0b47deb94a3a27ec88d, k79, k79, k79, k79, k80, k77, k344, k77, k80, k80, k80, k80], [k45, 0x3cc01e6f42ffcdfa0fbf80f31e601e67980798003db30007d4c001ed9a6791fa17e01e679803d59fe64, k45, k45, k50, k56, k50, 0x8008200100204008001100044100040001069a2, k306 + 0x3c83502a88d00eb68001e6000071e06bcfca1a408b869ed9086235c985fff8a4c03d59bf9f, 0x8008201300204008001100044100040201069a2, k55, 0x3cc01e6f34494dfa1fe280f31e601e67980798003db30007d4c001ed98798079a22c1f00ec1bd5dca64, k55, k45, 0x8040201100204008008100804001040041069a2, 0x100000000800000002020000004080208000040020000800080000400200001000020000800000004004000010000800020002000008000000040400000100080000204210a5c26, 0x8040201100204008008100804002040081069a2, k162, k163, 0x8200209100204008040100804010040401069a2, 0x8200209100204008040100804020040801069a2, k163, 0x10000800020800000206548000419520800004002000080008000040020000100001000080100000100ca90010002a000200001000080020000100200001032e4000204210a1c26, k162 + 0x8000200000000, k162, k45, k331 + 0xb640002d900003cc00000000000005b200016c800, k45, k45, k50, k56, k50, 0x8010200100204008002100084000044001069a2, k320 + 0x79bd3980fa79a00ef33ff2b6000075ac6ae09801ad0b86bd39656837c64e00f156c03d5a3c7f, k55, k330 + 0x3cc0103220d00f2867fe1a000078feefa529bbad0b86bd37a18418209ef4098c3d35c209df, k55, k45, k45, k45, k42, k43, k43, k48, k48, k42, k49, k162 + 0x80010000400000000, k49, k54, k54, k44], [0x1e61e60f30b6511688b53881e61e601e679807980079bcc007d4c001ed9801e61e601e7e60079bdd36d84, k345, 0x1e697e4bf29c54e20f353881e61e601e679807980079f98007d4c001ed98025fbcc097fe6025fbdd3f124, 0x1e7e610237d4c5b302409c81e61e601e679807980079bcc007d4c001ed9803cc1e63cc1e607983dd36d84, k324 + 0x7980001e60000798000071f7301e600f316d730798000, k349 + 0x1e5ffffffffffe19ffff867ffff0d0000000000, k349, 0x1e67980f30b645b22d953881e61e601e67980798001e9cc01e9cc003d39801e61e601e7e60079bdd36d84, k345, 0x1e67983cc222d1160f344581e61e601e67980798003d39801e9cc003d39801e63cc0799e602d93dd3f124, k453 + 0xfe007f000380202409120409063ffffe3ffffffffffffffff3ffffffff00000007e4000007fbffc001fffffe80400003fffffe40007fffbfc0200000108400000001f9f800, k345, k419, k324, 0x1e697e4bf29c54e20f353881e61e601e67980798009859802634c009859801e63cc01e7e60079bdd3f124, k345 + 0x16c7ffffffffffe1a7985b20f300003cc00000016c800000000007983cc0, k416, k418, k417, k324 - 0x1e5c33ffff0cffffc33ff8e17f849ae3cfe937f7cfe340, k325, k349 + 0x3cbfffff0d797f49dc7ae3d3cbfc35a8d4c13debae911ae3d7980, k326, k346, k324 + 0x3db2fffffe2930f3079803cc798007906bcde600f37906bcc97dca0, k167 - 0xfff7bfffffff4bf802f1f3fc7f1027bf, k420, k167 - 0xfff7bfffffff4be802f1f3fc7f1027bf], [], [], [], [], [k83], [k3], [k83], [k3]]⟩
private def g1100 : PLift (Goal 1 1 0 0) := ⟨solve1 [[0x20682204089e0], [0x20c82204609e0], [0x20682204089e0], [0x20682024089e0, k188 - 0x1bfffdfffffffff7f7fe003fe00fffef80, 0x20682024089e0, k106 - 0x8010000, k106 - 0x4000000, k188 - 0x1bfffdfffffffff7dffe003fe00fffef80, k106 - 0x4000000, k22, k22, k75, k51, k51, k445 + 0x7c0000201dfbfffff5befffb00003bfffffff800800003bffffffff0020003bfc020000fe0200033effffffffe020000bffc8000cffe1fffefff07ffffffe1bdef33701, k75, 0x3ccf300f37981e61e607987980f303cc0f30f303cc3cc079800007a73001e6f3003dd37b04, k75, 0x11000441004040100081020040080402010a9a2, 0x8041004040100801020040000420010a9a2, 0x21000841004040100081020040080402010a9a2, 0x41004040100001020040000400010a9a2, k126, 0x1e6003d39800f3798016c800097e0f3079800088b0f3222c3cc03cc001e612fc7983defc00f307be6605, k126, k174 + 0x400000000000000180000000000000000, k22, 0x8041004040100801020040000420010a9a2, k22, k75, k51, k125 + 0x8000200000000000000000, k51, 0x40041004040100801020040000420010a9a2, k75, k125 + 0x8000200000000000000000, k75, k140 + 0x400020000800000380000000000004000, k148 + 0x4000200008000084001ffffff00005000, 0x41004040100001040040000400010a9a2, k330, k160 + 0x4000200008000083c0200000000005000, 0x1e6003d39800f3798016c800097e0f307980008118f320463cc0798001e612fc7983db3000f307b6ce05, 0x401010041004040100401040040400410010a9a2, k125 + 0x3ffffffffe00000000, k174 + 0x400000000008000380008000200000000], [0x20482204109e0], [k106 - 0x5fc0000, k106 + 0x30000, k106 - 0x5fc0000, 0x2482024509e0, k61, 0x2482024509e0, 0x482004409e0, k125, 0x40041004040100001000040000420010a9a2, k61, k61, k125, k174 + 0x400000000008000180000000200000000, 0x20c82044609e0, 0x20c82184609e0, 0x20c82044609e0, k106 + 0x30000, k106 + 0x30000, 0x20c82104609e0, 0x2c821c4609e0, k98, 0x2c821c4609e0, 0x41004040100001020040000420010a9a2, k59 + 0x50000, k98, k59 + 0x50000, k67 + 0x8020000, 0x20010400300844000880c01008008980102055e3, k67 + 0x8020000, k87 + 0x20000, k98, k87 + 0x20000, 0x20c82104609e0, k273 + 0x1e5f0cff10cbfed132fff0ef52c33c70b2b607947081614c1eb87167addbcdeb6c440, 0x80000401000008002000010002000018000000420000008080000800200000010100008000400000401000400004000200000080800001010000002000100002000400020a3b27, k427 - 0x3cbffff0d000000007983cc000000000000000000000000000000000000a20, k427, k374 - 0x1e600000000001de772ffe292fff876f52603cbfffe126f983adbd71bf00], [0x20482204109e0], [k422 - 0xe3cffffffffffffffffffffff867fffe1a001e233ffffffffffffff8680000000000, 0x1e60079f983cc1e600f37981e61e607987980f3000f3f3003cfcc00f379803cc7980f31ed98003de2ab04, 0x7983cc01e60f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0xb73643e9ef3e6829a3c29875e3e3a1ba514732a70000b47847c7380000168f09ad5f47c73b2c1d43007c00005a3d8cd4e006b7ca09e11f49fe11f1e48f09042e847c8a0f08fbb8e11f1fb1e11fd15847c7923c2410ba11f1d9478487bb047c74e8f0950a68456e935f50f8e7000000b47847c7380000b478487bb047c74e8f08fa4ff08f9141e11f1d3a3c243dd8254c8c8f8e7b479a6c54ea52559afa87c738000005a3c23e3a74784d6b275c4bb1ce00b47847c7380000168f08f8e868f09261059764a738005a3ef89973ba826fa56c, 0x7983cc00000f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, k216, k217 - 0xe3cfffffffffffffffffffffffffffffffff0cfffffffffffffffff8680000000000, k373, k374, k403, 0x1e600f37983cc1e600f37981e61e607987980f3003ccf300f33cc01e67980f307983cc1ed98003dd37b04, k242, k408 + 0x3cbffffffea2b000000000000000000003bcd000ef34003bcd0003cc0000f30003cc0000000000, k281 + 0xd4a000000000000000000038f4000e3cffe52f3ffff1c2fffc70bff868000000000, k380 + 0x6a4ffffffffffffffffffffffffffffff49bfffd26ffffc3400000000000000000000000000000, k311 + 0x3bcd000ef34003bcd0000000000000000000000000000, k366 + 0x38f4e3c95affffffffffffffffffff49c0b612702d849c03cfcc0000f300005b1ffff7ee800, k340, k372 - 0xb640002d900003cc00003cc0000f30000000000000000, k380 - 0xb640002d900003cc00000000000000000000000000000, 0x81000000304200000c100000020f00800004002000080008000100020000200000100040000400800001001003e84002000010000400040008080108010200400020421086426, k236 + 0x12fcd4a0f2ffffe1dcbff8772fff10cfca8453cbbf743ca8be8075ac681c7829371e45f8af81, 0x201000001108c000024000000040c008000100020000800080001000200002000002001000010008000020010039800020000200010001000080800600102000000204210c6426, k255 + 0xf2ffffffff0d0003528001c7a0003564cf2dfba0f300003ca188fb4f157b33ca9344311e0e0, 0xf300f3f300f30f3016c8003ea601e6798003cfcc007d4c3cc03cc798007d4c001e6079879fb790dd85, 0x400200001001800002004000004000c008000200020000800080001000200002000400002001000008002000010030000020004000020010000080840000102000000204210e6426, k374 + 0x3bcd003bcd0003bd479a0000000001de67fffe19b4100, k242 + 0xb640002d900003cc00000000000000000000000000000, k281 + 0xd4a0000000000000000000ef34003bccffe8fb3ffff2b5fffcad7ff868000000000, k311 + 0xf20d003c83400788d0000000000000000000000000000, k340 + 0xb640002d900003cc000007980001e6000000000000000, k217 - 0xe3cffffffffffffffffffff0cffffc33ffff867ffffffffffffffff8680000000000, k372, k380, k374 + 0xf3000e3d00000f4c7a0000000001de67fffe19b4100, k404, k273 + 0x1e5f0cff1497fed225fff10db2c33c70b2b60794ad4168e41eba5767ae188deb6c440, 0x100000801000008001000008002000018000000820000400080001810200000020100000200400100002000582804000400000104000000400080002058280004000800040abca7, 0x25f800079800016c83cc1e6001ed98003d398f303cc4bf0798798007980003db300079800002ea5, k427 + 0x1e5ffffffffffffffffffffffffffe1a00003cc00000000, k374 + 0x788d001d6d0007890ada0000000007906801e428e4100, 0x800000010001000020004000040000f008000040020000800080001000200002000080000401000008002000010024000020008000004100000080a0000010240000020421086426], [0x20c82204209e0], [], [0x20c82204209e0], [], [0x20482204409e0], [0x2482204509e0, 0x8482204409e0, 0x2482204509e0, 0x3cc0f30f30f303cc16c80799e607987980799e600025f83cc1e60001f533cc0f30f300f31e60f32a85, k60 - 0x20000, 0x14c82024609e0, k98, 0x14c82024609e0, k125, k96 - 0x3fe0000, k98, k96 - 0x3fe0000, k86 + 0x20000, 0x8010100300584008020840400880901002051e3, k86 + 0x20000, k330 + 0x1e5867fcad800078ffdbf2dff6bfff95b005eeaffaf5ad251af20ede732740, k96 + 0x8020000, k98, k96 + 0x8020000, k60 - 0x20000, k331 + 0xf305be93bfe1af3000031ba9038eecf4cffe172acc63087241c7ad49fc6c5c981, k330 - 0x797ffff0cfffffa4e79803cbffff86e2b70d20460000797ff27950236a53cde50df3079bfea0, 0x100000400400008001000010004000018000040020000800080000100200001000008000080100100000200400000200002008004000100010000200040000200004004200a3b27, 0x3cc01e6f300799e6016c803cde604bf79807981e6f30079bd398f300f4e63cc07990230f303cc1e98c5, k318 + 0x798000000000000f6cc000000000000000000000000001e60f30000, k318, 0x8482204409e0, 0x8482204409e0, k87 + 0x8020000, k97 + 0x8020000, k87 + 0x8020000], [0x20482204409e0], [k271 - 0xe3cfffffffffffffffffffe19ffff867fffffffffffffffffffffff8680000000000, k310 - 0xb273fffff1c2ffe1a797f869e5ff0d7981d70cc0b274001dea4c03c46805b04f27ffc5f8af81, 0xfa980040aa600f3f37981e61e607987980f30f300f37d4c3cc1e607987980799e601ed9bcc3dd37b04, 0xf31e604093980f3f37981e61e607987980f30007a73001e9cc003d39800f379803cded99e63dd74704, k311, 0xf30000408c000f3f37981e61e607987980f300000f300003ccf30079bcc007a73001ed98003dd37b04, 0xf3f300408c000f3f37981e61e607987980f3003ccf300f33cc01e679807987981e61ed98003dd37b04, 0xfa980040aa600f3f37981e61e607987980f301e60f307983cc0f307983cc0798f301ed9bcc3dd37b04, k311 + 0x1e50d00794340000000000000000000000000000000000, 0xf3f300408c000f3f37981e61e607987980f303cc0f30f303cc3cc0798f30079bcc01ed98003dd37b04, 0x1e702307d4fdb300f37981e61e607987980f30001f530007d4c001ed980079f981e61ed9879bdd37b04, 0x3cd1160f6d3a7300f37981e61e607987980f30007a73001e9cc003d39801e67983cc1ed99e63dd74704, k216, k403 + 0x798000000000000000000000001e60000797fff1c30003cc00000000000000000000000, k320 - 0xf300f2ffc70c0062b7fff10d2a4ffff867fc3aa4ff0cffffff866fec2fffc33e1a2a0, 0xf300f3f300f30f3016c80f31e601e67980f303cc007d4c3cc03cc01e7e63cc0798007b6607983cea85, 0x3cc0f30f6cfcc1e6f37981e61e607987980f30001f530007d4c001ed980079f9801e7ed9879bdd37b04, k337 + 0x797ff1c2ffffffffffffffffffff86f97fe1be5ffe1dcbffe385fff8e18077b8600000000, 0x3cc7980f6cc001e6f37981e61e607987980f3000f3f3003cfcc00f379803cc7980f31ed98003de2ab04, k328, k340 - 0x38f4000e3d0003ad9ffff867fffe1a000000000000000, 0xacfeeb3fb00056d5ef97e2000ad553f600002b3fb1037e2005695b7a6ac0005680e53d5b3fb000567f6acfec002b3fb2b3fb000567f6acfec0159fd82b3fb002b3fb0acfec002b3fb000acfec0159fd80acfec0acfec567f600159fd8acfec0567f600acfec0acfec00acfec0acfec00159fd80572c698fec002b40067f60000572c6019fd8159fd8acfec002b4a809e66b602b4072b465b369f2a, k351, k341, k352, k328 + 0xf300003cbffff8680003cc0000f300000000000000000, k329, k330 - 0x797ffff0cfffffa4e79803cbffff0d62b70d20460000797ff279502371ebcde41af3079bfea0, 0x3cc01e6f300799e6016c803cde6088b7980f301e6f30079bd398f301e9cc3cc0f310231e603cc1e98c5, k318 + 0x798000798000079800000f6cc00000000000f2ffff8680000f31e60f30000, k320 + 0x797ffffffff0cfffc33ff8680000ef2c680003cc003cc0001e5ffc37d3996d72fffffffffd60, k380 + 0xf300003cc00016c800000000000000000000000000000, k374 + 0xef34000000000ef5250d00788d001e51479bde680077a92885e67e19b4100, k404 + 0xf300003cc00016c800000000000000000000000000000]]⟩
private def g1101 : PLift (Goal 1 1 0 1) := ⟨solve1 [[0x20a82024809e0], [0x20c820c4089e0, k107 + 0x8050000, 0x20c820c4089e0, k195 - 0x10000000000001fff88008000080000000, k107 - 0x8000000, k107 + 0x8030000, k107 - 0x8000000, k107 + 0x8010000, k107 + 0x8010000, k107 + 0x8030000, 0x2882184509e0, k94, 0x2882184509e0, k94, 0x4882184609e0, k82, 0x4882184609e0, k65 + 0x8030000, 0x20040400900814000202c00048080f01002011e3, k65 + 0x8030000, k82, k82, k82, k6 + 0x8040000, k107 + 0x8030000, 0xc0440020000800080002000100000000108000602220000000880000000200000001000460220001000000002400000002200040006022100010000400008000400000400020fff27, 0x97a340088b0004e4ff981e61e601e67980f321a35f379bccf3079879f9b52f9800008118f33d433844, 0x4000101004040100001008040000400010a9a2, 0x4882184709e0, k82, 0x4882184709e0, k82, k82, k82, k4 + 0x8000000], [0x20a82024809e0], [0x20a82024089e0, 0x5968a635940ee6d04d65059682f0000165a298d65055ae834e6b2bb9acdb9acaee6b36e6b29dcd68b9aca3b9ad8e6b287735cf9acdc1200826b281dcd650003bd665b86b28077394dacdba9b1dd7816d58ea6fe64ca3ba9b0ee1ad17624817800ee71acee181ddc8842893a68, k240, 0x76f53092adadb73fa7f5bbe779881944800003b3fcefa782c6762065896c9d21eca5dc24000ecff3c42c0680a20652f9fe77d3c1633b1032c7f3cbe24135b190000854f91a2e471b440000ed75bb6a28c487899888fc41de627cd0bde6223f1077989f342f798854844ef3179a82de620db919de63e04f97988281473bccb749c1e62082b1e779a5b92bf9881cf87cef386b226e6206c79f9de7fa63899881a317f3bd3a8c403479da1ddd28096eca2400003b3fcef310328900000767f9de6206513d9fe86687558740680a20652f9fe77988194659fe7b4c7e837903289767fa54e1a6113edcaa819456cff43343aa88606513d9feb2706c8eda239c6142f57988194480000767f9de620651200000ecff3bcc40ca2400001d9feee181f7a6865123b3fcefa782c6762065887f9de627cd0bde6215211596c2843ac19449d9fe77b6217bc188197fc1c70f76572a1fcd7708c2eb0, 0x3cc7980f379803cc811800097e00044580007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, k309, 0x20003f1c00000000080000000000000001000001000000000020008000000000000400000400000000008008000000000000100200000000000002000200000040000000100000001000000004000000040000000080000001000000001000000040000000020000001000000000400000040000000008000001000000000100000040003c0000100000000000000004000000000000000080000000008000001000004000000000020000000001000000400004000000000008000100000000000100007e3e00000000100000000000000004000000000000000080000000000000001000100000000000020000020000000000400020000000000008000004000000000100120900807fff7be77d72e, k321, k457, 0x40020000100100000200600000400c0008000200020000800080001000200002000040002000100008008000010021000020040000020100000080400000100180000204210e6426, k458, 0x3cc79825ff9803cc811800097e00053880007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x798007b660079f9800811800097e03cc798000798408c0012fc0003cc3cc0b640007983cc088b4497685, 0x20a82024089e0, 0x20882004009e0, 0x20882004109e0, k30 + 0x48000, k94, k30 + 0x48000, k5, k79, k130 - 0x7ff81ffdfffffffffff000, k64, k64, k79, k79, k79, k5, 0x20882004109e0, k31, k94, k31, k5, k58, k79, k58, k64, k184 + 0x1000020000800008000204000000005000, k64, k79, k79, k79, k5, k141 + 0xffffffffffffffff80000800000000000, k94, k152 + 0xfffffffffffffffe00000800000000000, k5, k79, k64, 0x8000040100000800200001000200001080000000a0000000280004000200000002000110000000500000001400000004400008004000100010000200010000200008002441a3b27, k64, k79, k79, k79, k5, k31, k94, k31, k5, k58, k79, k58, k130 - 0x7ff81ffdf7fffffffff000, k64, k64, k79, k79, k79, k5, k30, k30, k4, 0x4882004109e0, k79, 0x4882004109e0, k79, k79, k79, k4], [0x20c82044809e0], [k108], [0x20c82044809e0], [], [k107 - 0x7f90000], [], [k107 - 0x7f90000], [], [k108], [0x2c821c4809e0, 0xc882184089e0, k93 + 0x20000, 0xc882184089e0, k121, k65, k93, k65, k93 - 0x20000, 0x2040040900584008080811000220918402055e3, k93 - 0x20000, k278 - 0x1e5867fe93800016c7ffffff0cf10930bc434a9403bca231d3749c199f19e56f711bf, k93, k93, k93, 0x2c821c4809e0, 0x1ec821c4089e0, 0x1ec821c4089e0, k79, k78, k79, k78, 0x10004000040080000100100000400108000040020000800080000100200001000080000009000100002000400002000000200804000010010000020000008020004004209a3b27, 0x798f301e63cc03cc811803cde604bf7980798798f301e63ccf6cc001ed9800f4e7024e9cc3cc1e98c5, k79, k79, k79, k79, 0x4882184809e0, k80, 0x4882184809e0, k65 + 0x70000, k65 + 0x70000, k80, k80, k80, k6 + 0x80000], [k108], [k30, 0x14400501004040100201008440a80408010a9a2, k30, k30, 0x1ed9800b862c025f87981e61e607987980f3000f3f3003cfcde711d9803cc7980f31e603cc3de2ab04, k145 + 0xf000000000078081c42000001e0001000, 0x1f53000ba48c025f87981e61e607987980f3001e6f30079bcde804d980f307983cc1e607983dd37b04, k32, k32, k145 + 0xefffffffffff907fc420f7fffe4001000, k33, k246 + 0x38f4000000016c80005b200007981e60b647982d997fe9cc000000000000071e7ffda0800, k33, k30, k241 - 0x2d8fffffffffff0cffffffffffffff8681e586800016c7c340000, 0x8000000101000000207fc001e40f0008000040020000800080001000200002000000000400000008008000010021fe002000000800400010008000020010000040020421086426, 0x3b9b059acaee6c166b283b9b059aca03b9b059aca03b9b068935287735cf9aca1dcd73e6b287735cf9aca000ef599328773597b9aca0007823ff9f35943b9acbdcd68b9ad1735943b9aca00077360bacc9b58711a0001ddc4bb9f3597b9aca000077360b3d07597bb8dfd0bc9, k241, 0x3ccf300f33cc01e6811803cde60904f980f30798f303cc3cc8118001e9cc007b67024e9cc3cc1e8ea5, k241, k30, k271 - 0x3c46800797ffffffffffffffffffffffffffc340001e5867ffffffff0cfffff868000000000, k30, k30, 0x79f9802251f8044587981e61e607987980f3000f3f3003cfcde76cf9803cc7980f31e603cc3de2ab04, 0x95ae1010452c0408c7981e61e603cc7980f3386793322a59e6003d3a617087a0a960f4e6003d4ad164, k287, k153 + 0xf000200007ff807fe81ff8003c0005000, k32, k32, k33, k288, k33, k30, k30, k30, k4, k4 + 0x10000, k5, k4 + 0x10000, 0x798f301e63cc03cc811803cde6088b7980f30f30f303cc3ccfa98003d39800f4e7026cfcc3cc1e98c5, k5, k5, k5, k4, k80, k328 + 0x3cc0006a5000000000000000000000000000000000f6cc007980001e600000000000000000, k80, k80, k80, k4 + 0x80000]]⟩
private def g1102 : PLift (Goal 1 1 0 2) := ⟨solve0 []⟩
private def g1103 : PLift (Goal 1 1 0 3) := ⟨solve1 [[k41], [0xcc82204089e0, k95 + 0x20000, 0xcc82204089e0, 0xcc82024089e0, 0x4008101004040100001008040000400010a9a2, 0xcc82024089e0, k63 - 0x8010000, k63 - 0x4000000, k175, k63 - 0x4000000, k175, k175, k66 - 0x70000, k93 - 0xdff0000, k94, k93 - 0xdff0000, k94, k93 - 0xbfe0000, k93, k93 - 0xbfe0000, k93 - 0x8000000, 0x24000481000740002209c0400808900102011e3, k93 - 0x8000000, k291 - 0x5b1fffffdbee0079517de9c24f40002d8ff95a2b4292c9e50f2d2521845900, k93, k93, k93, 0x2400048100074000280c42000808c10110081e3, k66 - 0x70000, 0x213ac7a7980f3007a7307981e61e601e67980f30007a730007a73003d39f980079800008118003d433844, 0x8400000108000000210000000210008000000060000000880000008200000001000800080010000400020400000020002000100020000410000001000240004000400020a3b27, k291 - 0x5aa67fffd4560079340ffe5a8c00003cbff1c22b60f2e9380f295b07983de0, k268 - 0x20460000eb67ffff68200f29cf56b77a9200e2032f2b8d800e6750db3251ad3f6d180, 0x2400048100054000280c41001008c18210081e3, 0x2400048100054000280c42001008c10210081e3, k95 - 0x20000, k95 - 0x20000, k95, k95, k95], [k41], [k243 + 0x1e5e1a07978681e5e1a000000000000000000000000000, k266 - 0xef33ffffe56c000b63fffe56bffe1bde6801dd751e7dea48529cc0, k283 + 0x1e586807961a01e5c34000000000000000000000000000, k36, k116, k36, k0, k57, k72, k57, k72, k0, k72, k0, k37, k63, k37, k1, k57, k71, k57, k63, k63, k227, k71, k1, k71, k1, k39, k94, k39, k2, k72, k64, k64, k269 - 0x5b20000006a4fe3a0940006a4fe388d90000b54d1e98f3fffc3400, k72, k2, k72, k2, k37, k63, k37, k1, k57, k71, k57, k63, k63, k71, k1, k71, k1, k268 + 0xf2fffffe19ffff10cc0001a93ff0d7971c28e08d03cbf0d1c76ad7fff4ab2864ad5fb8fa460, 0x108000000880000002080000004100080000000a00000040800000112000000020010002000101000000104030000200040001040000008000200020402c0004000800040adca7, k290 - 0x5e727ffff0d00079179da586bffffffffff2bca53db3d4a0003529e60f3000, 0x2400088100054000480c41001008c10210081e3, 0x2400088100054000480c42001008c10210081e3, k38, k94, k38, k2, k58, k72, k58, k64, k64, k72, k2, k72, k2, 0x10104007310020401000108004400802660109922, k94, k437, k0, k70, k64, k64, k70, k0, k70, k0, k228, 0x80066aa8000080200000200080000800008000200020000200080000800200002000000402000001002000002008000002020080060020000080020000200080000000201110fbb26, k116, k436, k0, k72, 0x1ecc32340001e600f3007981e61e601e67980f3003ccf3003ccf301e679fb2947981e607980003d8f2844, k72, k0, k72, k0], [k60], [0x14c82024809e0, k93 - 0x4038000, k70 + 0x8060000, k93 - 0x4038000, k174, k68 + 0x8010000, k68 + 0x8040000, k68 + 0x8010000, k70 + 0x8020000, 0x840010810005c000802990040220980402015e3, k70 + 0x8020000, k349 - 0xf4e60003c375016e56d01e429285106a238da72e1bda227cae54b66cfa95c7ae3cc40, k68 + 0x8040000, k68 + 0x8000000, k68 + 0x8040000, k68 + 0x8040000, 0x14c82024809e0, 0x14c82024089e0, 0x14c82024089e0, k68, k69, k72, k69, k349 - 0xf4e60003c468016e47a01e4292d17bd032bda72c35caf27cae54b5f37c7ba94d09ec0, k323 - 0xf4e6000002d8ffff2b60001e5f95afffffc24cfe1a1de6b8f5c78fe0c852233e11840, k72, k68, k72, k72, k93 - 0xbfc0000, k73, k93 - 0xbfc0000, k68 + 0x8080000, k68 + 0x8080000, k73, k68 + 0x80000, k73, k73], [k60], [k243, k372 + 0x1d6e5d4ffffffffffffffffffff0d1e5fc34797f869e603528000d49fff8e18000000000, 0x3cde6012fc1e617d9d981e61e607987980f30001f530007d4c001ed9801e67980799e600f33dd74704, k243, k312, k403 + 0x16c8e3d00000000000000000000001e60000797f0d1e6000797ff0ee5ffc340000000000, 0x1e6f3007d4c1e617bb7981e61e607987980f30001f530007d4c001ed980f307983cc1e607983dd37b04, 0xf379803cfcc1e616c87981e61e607987980f30001f530007d4c001ed987980799e601e63cc03dd37b04, k223, 0x100100000410400801041002004184008000040020000800080001000200002000001000400004008000010010001e4002000000800400002008000008010000020020421086426, 0x1e7e6007b66001e7e6798003ea60004458003cc01e60f3222c0001e63cc0b640007980f307983cc2a85, 0x2001000010108008000400020001cc008000100020000800080001000200002000002001000010008000020010001800020000020010000100080000200100000400204210c6426, k325 - 0xf300001e60003cb8681aa6fc01e2340000000102e6401e6d6851c21490a6a6f20d016c8000, 0x1e7e6007b66001e7e6798003ea60004458003cc01e6000222c0001e63cc03cc1e60003cc1e600002a85, k323 + 0xf2ffffe1a000000000000f300000000222fcc0000f3000001e60f30f396093f129316c8360, k167 - 0x90003b000f07d4f07c3b9f1ff7f1027bf, k167 - 0x90003b000f07d4f07c3b9f3fe7f1027bf, k243 + 0x5b200016c80001e6000000000000000000000000000, k229, k283, k224, k312 + 0x5b200016c80001e6000000000000000000000000000, k343, k342, k225, k372 + 0x1d6e5d4ffffffffffffffffffff0d797fc35e5ff86bcbffffffffffffff8a4c000000000, k403 + 0x16c8e3d00000000000000000000007980001e5ff0d3cc03cbffffffffffa4e0000000000, k243, k284, k217, k219, k218, k220, k344 + 0xf119ffff0df2fefe0cbff10ca2186e98869db28a4a4fa1433e3860f28a4bfff870100, k167 - 0x90003b000f07d4f0783b9f3ff7f1027bf, k221, k167 - 0x90003b000f07d4f0783b9f3fe7f1027bf, k312 + 0xd4a0003528000d4a07943401e50d007943400000000, k222, k342 + 0x3528000d4a0001a940788d001e234007906800000000, k226], [k66], [], [k66], [], [k74], [k3], [k74], [k3]]⟩
private def g1110 : PLift (Goal 1 1 1 0) := ⟨solve1 [[k190 + 0xff003fc200000000000000], [k454], [k190 + 0x2000000000ff003fc200000004000000], [k103, k188 - 0x1ffffdfffffffff7f7fe003fe00fffef80, k103, k102 - 0x10000, k105, k188 - 0x1ffffdfffffffff7dffe003fe00fffef80, k105, k27, k27, k79, k53, k79, k53, k184 + 0x800020000804008100200000000005000, k79, k79, k79, k7, k146, k121, k158, k0, k68, k369, k68, k0, k68, k0, k27, k122, k27, k79, k53, k79, k53, k131, k79, k79, k79, k7, k8, k8, k0, k42, k79, k42, k367, k79, k0, k79, k0], [k104, k106, k104, k102, k105, k107, k105, k106, k188 + 0x20000010008000200002000001080, k106, 0x10080601004040101001000440040401010a9a2, k171, 0x20100a01004040101001000840040401010aba2, 0x40201004040101001000040040401010a9a2, 0x40201201004040101001001040040401010ada2, k166 + 0xff0801c1f03ffff0001000, k169 + 0x8000200000000002000, k171, k180 + 0x80080001ffbffff0001000, k107, k40, k65, k40, k1, k59, k69, k59, k65, k370, k65, k69, k1, k69, k1, k107, k18, k18, k1, k43, k78, k43, k368, k78, k1, k78, k1], [k422 + 0xf300003cbf0d0f2fe9380000000000000001da9c00797fe1be6000797a4e1e6006ac97ff49abc0, k21, k61, k21, k61, k179, 0x7980001e600007981e61e607987980f300000f300003cc1e6079800007a73001e9cc003dd37b04, k61, k61, k173 + 0x800020000804000000008000100008000, k118, k179, k118, k427 + 0x7983cb2b60002d8fe1268007980000f10ad63aae1bad0b86b96d7ffc3b980001e9c8343dd7851f, k15, k61, k15, k2, k79, k129, k61, k61, k79, k2, k79, k2, k422 - 0xf2ffffffffffffffffffffffffffffffffff2b5ffffffffffffffffc340000000000, k20 - 0x10000, k61, k20 - 0x10000, k61, 0x4682084409e0, k86, 0x4682084409e0, k61, k61, k86, k96, k86, k20 - 0x10000, k61, k20 - 0x10000, k61, 0x4682084409e0, k86, 0x4682084409e0, k61, k61, k86, k96, k86, k27, 0x603008081004040100401010040400420010e9a2, k27, k79, k53, k79, k53, k168 - 0x17fffdffffffcff80ffdfc3fde0fffdf80, k367 + 0x71e8000000000716e7ffdfc92fff867ffe1ae3cf86b8e4d002d8f8496340, k171 - 0x180000000000bffff7fffc3ffe10000000, k79, k79, k79, k7, k121, k2, 0x5a3e9d4ef009f9230b08f8fd8f08fe8ac23e66de11f336f0969b22cdc83b47847c738000168f08f8fd8f08f8fd8f09ad5ffc3f7fca09e11f49fe11f2827847d27f847c8a0f08fbb8e11f1fb1e11fd15847c8a0f08fbb8e11f1d9478487bb047c74e8f0948146a81408a800f9c89659bea9c23e66de11f2827847c7380000168f08fbb8e11f2827847c7923c23e93fc254c8c8f8e7b479847ce204fc91859b0b7c78e702d1e11f1ce000005a3d8cd42b8e700b478a2035be39c5a3c23e39c000002d1e6c2df1e39c05a47798f9d1862bb176c, k79, 0x100008001010ee000200038000400e00800008002000080008000100020000200001000080010000800020001003dc00020010000008100000080f77000101c00000204210a6426, k366 + 0xb640002d900003cc0000000000001e5ffff7ee800, k79, k2, k79, k2, k27, k122, k27, k79, k53, k79, k53, k131, k79, k79, k79, k7, 0x14080501004040100801020440890420010a9a2, 0x20100801004040100001000040000420010aba2, k2, k46, k79, k46, k79, k2, k79, k2], [k104, k106, k104, k102, k105, k107, k105, k106, k106, k107, k40, k65, k40, k1, k59, k69, k59, k65, k65, k69, k1, k69, k1, k107, k18, k18, k1, k43, k78, k43, k78, k1, k78, k1], [k422 - 0xf2c33ffffffffffffffffffff867fffe1a001e233ffffffffffffff8680000000000, k416 + 0x8118001e5ff0d797fe9380005b2000079800f300003cc0000f300003cc0000f30079bcc004cdc40, 0x7983cc01e60007981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, k271 - 0xf30000000000000000000000000000000000f2fffffffffffff867f8680000000000, 0x7983cc00000007981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0xfa9800408c000fa987981e61e607987980f30f300f33cc03ccf30079803cc7980f31ed98003dd37b04, k216 - 0xf300000000000000000000000000000000000000000000000000000000000000000, k328 - 0xf2fffffffffffffffffffffffffffffffffffffffffffffffc34000000000000000, k217 - 0xf2ffffffffffffffffffffffffffffffffff0cfffffffffffffffff8680000000000, k381 - 0x5b1fffe937fffa4dffff868b63f49ed8fd26867fc33fffffffffffffffffffe93800, k375, k410, k390 - 0x1a93ffc35e6001a93f466f651c2ffff49a389529e60d4a71eb51a9730f7c0, 0x1e6001ed983cc1e6001ed981e61e607987980f3003ccf300f33cc01e67980f307983cc1ed98003dd74704, k273 + 0x3cb86820441a00f2ffff49c00000003c74ff431d40c3c83b595aa78906b912bb1f10d5d95bf, k381 + 0x7980797fffa4e00000000005b2000079749bfffd2702d8c3403cbffffa4e000000f2ffff23b3c0, 0xf4e6004105800f4e67980799e607987980f303cc03ccf303cc3cc079803cc1e60f31ed9bcc3d1d26c4, k381 + 0xb63a4e00016c80005b2000079749c0b612702d8c3403ced90000b64000000000016c800, 0xf4e600f745801e7e67980799e607987980f303cc03ccf303cc3cc079807981e61e61ed9f983d1d26c4, k381 + 0x797fffa4e00000000005b2000079749bfffd2702d8c3403cbffffa4e000000f2ffff23b3c0, 0x3cc7983cc5b2079897e7980799e607987980f303cc03ccf303cc3cc0799e6001ed9801ef7e003e1026c4, 0x80080000300200000c008000038420800004002000080008000100020000200000100040000400800001001003084002000010000400040008080108010200400020421086426, k239 - 0xef34003bcd000ef33ff869e5ffffffff86a03e6800779a001de772cadbcc0, 0x10008000110080000240100000400e08000080020000800080001000200002000001000800010008000020010021c00020000100008001000080802000102000000204210a6426, k255 + 0xf307980000000003528002baa0007224cf2dfba0f300003ca188fb4f157b33ca9344311e0e0, k306 - 0x3cbffe1a000003cfcbff849a00003cb8687906801e41a1741060486f1040, 0x1e6000079800025f8003ea60000798003cfcc0003cc3cc03cc798007d4c001e6000079800002a85, k395, k405 - 0x7980001e5f0d03cc3cbffffffffffc340000000000000, k274 + 0x16c80005b200007980000b640002d900003cbfffffffffffffffffffda0800, k350 + 0x16c80005b200007980000b640002d900003cbfffffffffffffffffffda0800, k217 - 0x797ffffffffffffffffffff0cffffc33ffff867ffffffffffffffff8680000000000, k381 + 0x16c80005b200007980000b640002d900003cc000000000000000000016c800, k375 + 0xf3000e3d00000f4c7a0000000001de67fffe19b4100, k409, k406, k405 + 0x79800007980000003cc00000000000000000000000000000000000000000000000000000000000, k274 - 0x3cb0d007961a0071e8001c7a00071e7ff10cbffa5d2fff8a4bf2b66a4c9e6b0d0682ecd063f, 0x7984459e60f3079825f83d3b66001ed98007a730f303cc5b2079879800f300f33db33cc7980f30b245, k306 - 0x3cbffc34000003cbfffe19fffffffffc347906801e41a007905856027740, 0x4458000f3000025f83cc1e6001ed98007a730f303cc5b2079879800f300003db3000798000038c5, 0x1e6000079800025f8003ea60000798003d3980001e63cc07983cc007d4c001e6000079800002a85, k396, k405 + 0xf2fff8a4c00000000000000000000000000000000000000000000000000001e6000000000000, k405], [], [], [], [], [0x100806030020401010008400404002100109922, 0x1001008201004040101001040040400410010a9a2, 0x20100a01004040101001040040400410010aba2, k14, k61, k14, k2, k48, k79, k48, k61, k61, k79, k2, k79, k2, 0x40201201004040101001040040400410010ada2, 0x1004020201004040101001040040400410010a9a2, 0x404022110020401010008400404002100109922, k170 + 0xc000200203c000f0000000, k184 + 0x2000020000810008400204000000005000, k171 + 0x380003c000f0000000, k84, k87, k84, k79, k85, k79, k85, k86, k86, k79, k79, k79, k79, k100, k97, k100, k2, k99, k79, k99, k96, k96, k79, k2, k79, k2, 0x4040203010020401010008400404002100109922, k84, k117, k84, k2, k48, k7, k48, k7, k2, k7, k2], [k13, k21, k13, k8 + 0x10000, k240 - 0x1301b1fffffffff86f97f868f2ff0d797498432d5ff3ff494a4b91e219e9364ee42145abe0c1, k142 + 0x800000000000, 0x1e7e600b640001e7ed981e61e607987980f3003ccf300f33cc01e679807987981e61ee11803dd74704, k20, k20, 0x12080481002040100400810040080212010d922, k242 - 0xe3d00000000000000000003ada000eb67fe385fffff8e17ffe385ff868000000000, k246 + 0x16c80005b200007980000b640002d900003cbfffffffffffffffffffda0800, k141 - 0x7ffff800000000000, 0xa582024509e0, k61, 0xa582024509e0, k61, 0x200020000200080002000200002000280000400200004000800004002000040008801c0002000000010001400002000000120005400420010000200000004200010000801f6727, 0x8001004040100001020040800400010a9a2, 0x20002000020008000200008000200028000040020000400080000400200004000800040002000000010800c00002000000120004000020010000200004004200010000801f6327, k61, k61, 0x603008081004040100401010040c00430010e9a2, k121 + 0x7fffe00000000, k122 + 0x7fffe00000000, k13, k21, k13, k8 + 0x10000, k240 + 0x3c64e01e6000007906807970d00f2868b67bcd2a00c00b6b5b4315de63529b11bdeba541f3f, k152 + 0x800000000000, k281 - 0x1e7e60000000000000000000000000000, k20, k20, 0x12100881002040100400810040040213010ff22, k282, k291 + 0xf302411fffc330d007961a00797fff1bf33fc70c3cc0788dd0daa53529daaa3d363b01bf, k281, k13, k61, k13, k0, k79, k61, k61, k79, k0, k79, k0, k174, k68, k79, 0x2000100010010800020043001800000c08000100020000800080001000200002000002001000010008000020010000040020020000010100000080860000103980000204210c6426, k176, k178, k320 + 0x7970d00000038f3ff6088000ef2d5b000079803c55b00f3000000001013c0d03cc1e5d60, k79, k68, k79, k79, k332 + 0x2d90000b640000000000bce50001aaac8b645b22fb3763c438b2000, k332 + 0x3bcd003c83400b641de680077969e5ef35aaacb8f45b20000b63fffff8680, k320 + 0x7980797fffffffffc33ff49c0000ef2c680001e6007980001e5ffc3b9800f3f20cfffffffd60, k62, k61, k62, k61, k457 - 0x1dffffe000dfffc000e00004000dffffe001fffff8001fffff0003ffffc001ffc3fffffffc3fffeffe3fffdfffe40001c003dfd9fc0017fffe001efecfe001c000dfd6ff800, k61, k61, k168 - 0x17fffdffffffcff80ffdf83fdd0fffdf80, 0x2b3fb2b3fb0164cd6c0000002df3ab0000000acfec0acfec059335b0000000acfec0acfec00d83e700acfec0acfec081bf102b3fb0159fd80acfec02b3fb02b3fb00acfec0acfec00567f602b3fb159fd95f65760567f60159fd8159fd800acfec567f656aa9fb159fd8002b3fb0000056aa9fb159fd80567f600000057d95d8159fd95aaa7ec81bf1002b3fb0000015a28bfb2b3fb0159fdaff410712b, k371 + 0xf300003cbffff0cffffc33ffff0d00003cc0000000000, 0x168f08fb76cd041956973f75c000b5e13856c6700005d0e0502be8f0f66d2addda39c002d23b5b40c39c001694acbb2539c006583a8603c9e11f49fe11f2827847d27f847ca09e11f49fe11f1e48f09042e847c74e8f09260511f1e48f09042e847c74e8f08f8e700b479b0b7c78e702d1e6c2df1e39c0b479b0b7c78e70168f14406b7c7382d1e1d39527c7382d1ec66a15c73802d1ec66b5dadba09d975c82553fb333c3baec11f336f08f99b7847c73da3c243dd823e4507847ccdbc23e3a74784d6afa3e4507847ccdbefb6b54dffa60458c, k172 + 0x20000800000000000000000004000, 0x400110005004040100021000840020402010aba2, k68, 0x3cc007a733cde9cc0081180799e607987980f3000f33cc03cfcc00f379803cc1e60f31edd88c3e2049c4, k79, 0x3cc01e6f33cc03cc01ed981e61e607987980f3003ccf300f33cc01e67980f307983cc1ee11803dd74704, k79, k68, k79, k79, 0xd6566b2b0404120280202010100040000480002000200002000800010002000020000004020000010020000020100000020200d6560020040400020020200100004000201212fbd26, k116, 0xf7777bbb8404120220202010100040000480002000200002000800010002000020000004020000004020000020100000040200f7770020040400020020200100004000201212fbd26, k0, k79, k451, k123 + 0xfffe40200000000000000, k125 + 0x2000080000000000000000, k79, k0, k79, k0, 0x1dcd684de977c8d0a001fadf4fca001e08ffca0001e08ffca000861c46bb9acdb9aca7735a2e6b287735cf9aca7735a2e6b28773594003ba23d59400ee7a0eb2803b9bb86b2803ba9b0b28003ba9b25974ba08806b28fd51f84d653b9acbdcd650ee6d04d653b9acbddcc3ecd0a368, k174, 0x800120005004040100021000840020402010aba2, k68, k79, k176, k178, k79, k68, k79, k79, 0xd6566b2b0004100080002000100040000480002000200002000800010002000020000004020000010020000020100000020200d6560020000400020020000100004000201212fbd26, k116, 0x100005004040100021000840000402010aba2, k0, k7, k7, k0, k7, k0], [0x100806030020401010008400404002200109922, 0x4c2610020401010008400404002200109922, 0x10080a050020401010008400404002200109922, 0x402010020401010008400404002200109922, 0x40201201004040101001040040800420010ada2, k91, k97, k91, k79, 0x18e82044409e0, k79, 0x18e82044409e0, k86, k86, k79, k79, k79, k79, k166 + 0xff083fc1f80001e0001000, 0x8040603030020401000108004404002200109922, 0x804040005004040100021000840800420010a9a2, k129 + 0x8000000000000, 0x40240009004040100041001040800420010ada2, k129 + 0x200008000000000000, 0x80440011004040100081002040800420010a9a2, 0x403810020401004008200404002200109922, k170 + 0xc000200203c001f0000000, 0x1008082410020401010008400404002200109922, k84, k87, k84, k79, k85, k79, k85, k86, k86, k79, k79, k79, k79, k100, k97, k100, k2, k99, k79, k99, k96, k96, k79, k2, k79, k2, k180 + 0x80082002078001e0001000, k84, k118, k84, k2, k48, k7, k48, k7, k2, k7, k2], [k11, k141, k11, k8, k18, k142, k18, k25, k146, k25, k8, k444, 0x3cc3cc0f30f301e625f81e61e60b647981e60004bf00012fc7981e6222c1e60f31a941e61e60f3b245, 0x10000800040008000100010000200028000100020000400080003800200004000000140000000500008001400080004000210001000100014000200050000400040002004aeca7, 0x3cc3cc0f30f301e625f81e61e60b647981e600088b000222c7983cc222c1e60f316c81e61e60f3b245, k239 + 0x1e600000000001e6000000000000000000000000, k271 + 0x1e60000798000000000000000000000007980000000000, k11, k116, k11, k0, k47, k79, k47, k79, k0, k79, k0, k45, k45, k42, k47, k308 + 0x1e7e5ff8e91800000000000000000089a2ffe1dcc00d4a0003ada000eb6800b496c00000000, k47, k308 + 0x1e600000000000000000000000016c80005b1ffffe292fffe56bfff95b0077d6c00000000, k53, k53, k42, k92, k179, k92, k79, k79, k411 + 0x7971c2ffffffffffffffffffff2b5fffcad7ffd362fffc33ffff0d00003cc0000000000, k320 + 0x7970d00000038f3ffda08001e22d5b000079803c55b00f3000000799013d0003cc1e5d60, k79, k79, k79, k79, k45, k165, k45, k42, k47, k165 + 0x180000000000000000, k47, k53, k53, k42, 0x40000200100000800200001000400002800000022000000088000600320000400000044000000110000c006602010000008040002000100018080200040220400000084004eeca7, k320 + 0x7980797fffffffffcad7fc37cc01e22c6bcc00021445c6bccf2ffd2707996ec120000fa9f6e0, k330 - 0x79807970cff0cf95b79803cbffff0d62b70c2d460000797ff279502371ebcde41af3079bfea0, k332 + 0x3bcd007943401a941de680077969e5ef35ac92b8f4d4a0001a93fffff8680, k332 - 0xf2ff95ecbfe56c00797fc35e960bd3ca536d8351ab60d4856c3cc1ed980, k84, k173 + 0x20000800000000000000000008000, k84, k79, k85 + 0x10000, k79, k85 + 0x10000, k381 + 0x797fff95b00016c80005b200007972b60b60ad82d895b03cc0000000000000f3000016c800, k79, k79, k79, k79, k116, k0, k79, k452, 0x8000000900000004200000010200000028000100020000d00080000400200004000480024002200110008000400010000800010004400080011000200004000400010000801a5d27, k79, k0, k79, k0, k411 + 0xf300003cbffff0cffffc33ffff0d00003cc0000000000, 0x182024009e0, k116, 0x182024009e0, k0, k47, k6, k47, k6, k0, k6, k0]]⟩
private def g1111 : PLift (Goal 1 1 1 1) := ⟨solve1 [[k191, k194 + 0x8000000000000, 0x1000140201004040100011000440020400810aba2, k191, 0x1000240201004040100011000440040401010ada2, k195 - 0x1000040077ffe80000000, k192 + 0xfffdfffffffef7ffbfffbfdfffffef80, k193 + 0x200000000000000, k188 + 0x2000000010800420fc01ff0001080, k194, 0x10080601004040100011000441000400410a9a2, 0x20100a01004040100011000441000400810aba2, 0x40201201004040100011000441000401010ada2, 0x80420201004040100011000441000402010a9a2, k166 + 0x8000200000000001000, 0x40201004040100011000441000400010a9a2, k169 - 0xfef803bdf03fffcfffe000, k171 - 0xff0007bff03fff90000000, k180 - 0x7ef81fbdf07ffe1ffff000, k195 + 0xffffdfffffffef7ffbffbffe17fffef80], [k416 + 0xfa98000000000000000000005b2000079801e6b640798001e600000079db201e600007980000d80, k453, 0x1e6001ed983cc1e60f307981e61e607987980f3003ccf300f33cc1e6079801e67980799e600f33dd74704, k422, k423, k236 - 0x1e5e1a0f2ffffffffffffffffff869e5fe1a797fe1be5ffe2197ff8865ffe21980000000, k274 + 0x79800016c80005b200007978680b621a02d8a4e03cc1c7a00071e7f8865fffda0800, k308, 0x1e607983cc3cc0f30f307981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd37b04, k337, k371 - 0x3cc000000000000000000000000007980001e60002baa000779a001de6800779a000000000, k409 + 0x797ffffffffffffffffffff867fffe19ffffa4dfffc525fff1497ff8866000000000, k236 - 0x1e5e1a0f2ffffffffffffffffff0d1e5fc34797fe1be5ff86f97fe1be5ffc3b980000000, k408 - 0x797ffffffffffffffffffff0df2ffc37cbffe292fffc33ffff0d00038f4000000000, k274 + 0x79800016c80005b200007980000b640002d8a4e03cc779a001de67f8a4bfffda0800, k308 + 0x7980001e6000000000005b200016c80001e6000000000, k229 - 0xf2ffffffffffffffffffffffff0d797fc35e5ffe1dcbff868000d4a00003cc000000000, k337 + 0x7980001e6000000000005b200016c80001e6000000000, 0x7983cc1e60f307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, k371 - 0x3cc000000000000000000000000000000000000002baa00071e8001c7a00075b4000000000, k409 + 0x797fffffffffffffffffffffffffffffffffa4dfffcad7fff2b5fff8a4c000000000, 0x80080001000200002000800002002080000001200000004800024002000000040000a0000001000010002400000002800008000400100010000200024000200000010000a3b27, 0x1000080010100e000204010000410000800008002000080008000100020000200010000080100000800f000010001c000200010000080100000800200001021c0000204210a6426, 0xfa98007980000fa983cc1e600025f80007984bf00014e200025f81e61e60f31a941e60000002ea5, 0x15a203030d5c05684c7f600000acfec0567f6056880c0c357015a203030d5c002b962f602b3fb00acfec0acfec00567f62b3fb000acfecacfec00acfec2b3fb00159fd8acfec002b3fb456061abab3fb002b3fb015a01d6061ab82b3fc59fd8002b3ff56061ab8567f602b3fb00ad0316061ab80acfec2b3fb00056c4c061ab800ae144186ae00acfecacfec0015aaa7ec000002b452388e077961ea], [k190 + 0x4200000000000000, k195, k190 + 0x20000000000000004200000004000000, k188 + 0x200000002080081ffc01ff8001080, 0x1000240201004040100021000840040401010ada2, k192 + 0x1e0000000, k192, k188 + 0x1000081ffc003f0000000, k193 + 0x4200000000000000, k193 + 0x200000000000000004200000040000000, 0x104007310020401000108008400802660109922, 0x3bcec7a7980f308127307981e61e601e67980f30007a730007a73003d3a63d0079f98008118003d433844, 0x20400a01004040100021000840080448010a9a2, k436 + 0x7980000000f30000000000000000000000000000000000000000790e18001e6007980000000000, 0x41001201004040100021000840200460010a9a2, 0x81020201004040100021000840200460010a9a2, 0x408023e100204010001080084010027c0109922, 0x1040043010020401000108008408002600109922, 0x204008201004040100021000840800460010a9a2, 0x4000202010020401000108008400002400109922, k195 + 0x180000000, k144, 0x40101201004040100021000840020440810aba2, 0x805202010040401000210008400a0442810aba2, 0x40082207002040100010800840010240c109922, k180 - 0x7df81f7df87ffa1ffff000], [k191, 0x76f285c37ff449a185679fe7798819448000076f285c37ff449a18567aeb76d44dd512240076baddb5137544890001d9ff6497bd6088ca2b6baddb513754489001daeb76d44dd512240000b1bf6cd9327199779888fc41de627cd0bde6223f1077989f342f798854844ef3179a82de620db919de63e04f979888fc41de627cd0bde620a051cef32dd27079881cf87cef386b226e6206c79f9de7fa63899881a317f3bd3a8c402dfedf7b47628272ca2400003b3fcef310328900000767f9de6206513d9fe866875510c0ca2b67facb61423b00b19d88194be7f9de6206512767fa54e1a6113edcaa819456cff43343aa88606513d9feb10c70440f9bd0e044e77988194480000767f9de620651200000ecff3bcc40ca2400001d9fe77b6217bc1881b1e7e9538690dd019448ecff3be9e0b19d8819534ff596c2843ac19449d9fe77b6217bc188197fc1c70f58b742a6456d32510b0, k244, 0x40000000110000000240000000500008000200020000800080001000200002000000002000001008008000010020010020000000020000000080400000100180000204210e6426, 0x3ccf300f33cc03ccfa9800097e00044580007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x3b9aca000001e449a94003bb897650001e449a9400079126a5ee6b2bb9acdb9aca1dcd73e6b2bb9acdb9aca3b9ad8e6b2877359400000773594000003b9aca3b9b4136826b28077394de83ad8e6b2800000ee6c166b2807735940000ee88f565000ee6fd017c81deb6ef56544e8, k310, 0x400000001010000002040000004100008000200020000800080001000200002000000002000010008008000010020100020000000020000000080400000100180000204210e6426, k322, 0x3ccf3025fbcc03ccfa9800097e00053880007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x1000140201004040100021000840020400810aba2, k189 - 0x400010000000, k189, 0x14000601004040100011000440080420010a9a2, 0x8201004040100001000040000420010a9a2, 0x20400a01004040100021000840080420010a9a2, 0x2010020401000008000400002300109922, k128 - 0x8000200000000000000000, 0x40201004040100001000040000420010a9a2, k182 + 0x78001e0000000, k189 + 0x10000000, 0x2010020401000008000404002100109922, 0x40201201004040100041001040400410010ada2, k128 + 0x3ffff00000000, 0x404022110020401000808020404002100109922, k184 + 0x2000020000800008000204000000005000, k183, 0x800000011000000024000000050000800004002000080008000100020000200000000040000000800800001002000002000008000400100008000200010200400020421086426, 0x140007010020401000108004404002200109922, 0x8201004040100001000040800420010a9a2, 0x24000a01004040100021000840800420010a9a2, 0x2010020401000008000404002200109922, 0x40201201004040100041001040800420010ada2, k128 - 0x80001ffff8000000000000, k166 + 0x70801c1f80001e0001000, 0x40201004040100001000040800420010a9a2, k182 + 0x78001e0000000, k230, 0x4000200010001800020006000040010000800020002000080008000100020000200040000200100000800c000010030000020040000020100000080200000103000000204210e6426], [0x1000240201004040100041001041000440010ada2], [k422 + 0xd4a0007980001e600007980000000000], [k192 + 0x60001800f8003e0000000], [], [], [], [], [], [0x100806030020401004008100410002400109922, 0x1001008201004040100401010041000440010a9a2, 0x20100a01004040100401010041000440010aba2, 0x40201201004040100401010041000440010ada2, 0x1004020201004040100401010041000440010a9a2, 0x404022110020401004008100410002400109922, k170 - 0xffdf03ffc10000000, k184 + 0x2000020000804008100210000300005000, k171 - 0xbffff7fff03ffc10000000, 0x4040203010020401004008100410002400109922], [k242 + 0xe3cffffffffffffffffffffc525fff149801c7a0007978681e5e1a00000000000000, k229 - 0x1c7a0000000000000000000000000797fc35e5fe1a3cc000000000000000000000000000, k214, 0xf307983cfea61e6f307981e61e607987980f30f300f33cc03ced90079803cc7980f31e603cc3de2ab04, k245 + 0xf30000006a500f2fc341e52b5ffffc33ffd273528003527d273529e60f300, k371 + 0xf2ffffffffffffffffffffffffffffffffffffffffff8772ffe1dcbff86f9800000000, k411 - 0x5b200000000000000000000000000000000000000000071e8001c7a00075b4000000000, 0x3ccf300f379801e6fa9803cde60538f980f30798f301e63cc7d4c001e9cc007b67025dccc3cc1e8ea5, k281 + 0xf11a000000000000000000000000000000001a9400788d001e233fff868000000000, 0xa1080000384210000e1085084100008000080020000800080001000200002000001000800004008004210010030840020000008008000020080000080100000200204210a6426, 0x1000800011eeee00027bbbbdddd0000800008002000080008000100020000200000100080001000800f77701003dddc020000010008000100080000200100000400204210a6426, k204, k205, k278 + 0xf2fffc340002d90000798798ef2e4e3bda86bfc712a4f95caa40687e638f1825c1, k206, k207, k371], [0x100806030020401004008200410002400109922, 0x8040e2710020401004008200400102004109922, k175 + 0xffffffffffffffffffffffffe80000000, 0x80408201004040100801020040020400810a9a2, 0x8201004040100801020040000420010a9a2, k171 - 0x7fffe80000000000000000, 0x8201004040100801020040000420010a9a2, 0x10080c2610020401004008200400402020109922, 0x80402c3610020401004008200401002040109922, k175 + 0xffffffffffffffffffff9fffe80000000, 0x4c2610020401004008200404002200109922, 0x10080a050020401004008200410002400109922, 0x100b07830020401004008200400102004109922, 0x7983cc0f30f307981e61e607987980f30f300f33cc03cc798079800007a73001e679803dd37b04, 0x100b0b850020401004008200400102008109922, k128, 0x8040303810020401004008200400402010109922, k128, k182, k183, 0x303810020401004008200404002200109922, 0x40201201004040100801020041000440010ada2, 0x703810020401004008200410002400109922, k166 + 0x7f081fc2000003e0001000, 0x402010020401004008200410002400109922, k170 + 0x20fc003f0000000, 0x1008082410020401004008200410002400109922, k182 + 0xf8003e0000000], [k237, 0x1e63cc0b64f302d907981e61e607987980f30003db3000f6cde679f9801e67980799e600f33dd7c084, 0x1e60000b640002d907981e61e607987980f300000f300003cde60079800007980001e600003dd37b04, k237 + 0xf2e1a03cb8680f2e1a00000001e600003cb8680000000, k242 + 0x3cc00e3cffffffffffffffffffffc525fff149801ab260000eb68003ad9f86f9800000000, k238, k237 + 0x3ca1a00f286803ca1a00f286803ca1a00f28680000000, k237 + 0x7961a01e586807961a03cb8680f2e1a01e58680000000, k245, 0x800000010100000020400001e410000800004002000080008000100020000200000000040000000800800001002000002000000800400010008000020010000040020421086426, k245 + 0x2d8fffffffffff0cffffffffffffff8681e586800016c7c340000, 0x3ccf300f379801e6fa9803cde60cd0f981e60798f303cc3cc8118001e9cc007b67024e9cc3cc1e8ea5, 0x7980f3222c3cc4bf07981e61e607987980f30001f530007d4de61ed980079f9801e7e60079bdd37b04, 0x40000000100008000240000000500008000200020000800080001000200002000000002000000008004000010020000020000000020000000080400000100180000204210e6426, k277, k271, k285, k273 + 0x3cc0002d8e1a00f2ffff49c00000003c74ff431d40e2283b5a4cb489433c5250cf10d5d95bf, k286, k277 + 0xf286803ca1a00f286803ca1a00f286801e50d00000000, k272, k237, k277 + 0x3cc000000000000000000000000000000000000000000000000000000000000000000, k204, k205, k278 + 0xf2fffc340006a500016c8f30ef30343bdac37fc712a4f95caa4086de638f1825c1, k206, k207, k328 + 0xe3d000000000000000000000000000000000f300007980001e600000000000000000, k411]]⟩
private def g1112 : PLift (Goal 1 1 1 2) := ⟨solve0 []⟩
private def g1113 : PLift (Goal 1 1 1 3) := ⟨solve1 [[k16, 0x11000601004040101001040040a00408010a9a2, k16, k12, k141, k12, k8, k18, k142, k18, k147 - 0x1fffe000000eff83bfdf0ffdfffffdf80, 0x11000601004040100201008041000408010a9a2, k27, k146, k27, k8, 0x10200601004040101001040040040401010ada2, 0x14000503004040101001040041000420010a9a2, 0x104006110020401010008400400402020109922, k147 + 0x200000000000000, k141 + 0x10000380010000000000000, 0x11000601004040101001040040200408010a9a2, 0x10080403004040101001040041000400410a9a2, k29, k141 + 0x10000380000800000000000, k29, k10], [k319, k322 + 0x3c835c89300001e586807961a00f2869aa2f3466c0c1e23b5b3fc3b97fa4fa940003a07507f, 0x1e603cc7d4c01e6f316c81e61e607987980f30007a73001e9cc003d3980079f9801e7e60079bdd7c084, k319, k321 + 0x3c469c89300001e586807961a00f2868b72f342a00c00b6b5b3fc3b97fa4fa940003a17737f, 0x1e600007d4c01e6f307981e61e607987980f300000f300003ccf3007980079f9801e7e60079bdd37b04, 0x1e61e607d4c01e6f4ed981e61e607987980f3003ccf300f33cc01e67980079f9801e7e60079bdd74704, 0x1e6f3007d4c01e6f307981e61e607987980f301e60f307983cc0f307980079f9801e7e60079bdd37b04, k327 + 0x1e601c8ef12fffffffff86800007981e14f40cad40ef723aa486bd31c9bd8b5e219b529acff, k327 + 0x1e601c8ef12fffffffff8680000798f2b4f40cad40c7943aa486bd31c9bd8b5e219b529acff, k229 - 0x1c79ffffffffffffffffffffffe1a797f869e5fe1a3cc000000000000000000000000000, 0x3cc00f3f6cc01e6f362b81e61e607987980f30001f530007d4c001ed9801e67980799e600f33dd37b04, k339, k333, k334, 0x3cc0798f6cc01e6f381181e61e607987980f3000f3f3003cfcc00f379801e67980799e600f33de39e04, k328 + 0x1c883d000000000000000000000000000000000000000001e60000797f868f300000000, k338, k340 + 0x1c883cffffffffffffffffffffe19ffff867fffd26fffffa4dfffe937f868f300000000, 0x20001000008080000020440000c411620800004002000040008000100020000200008000040100000400080001000200002000000800400008004000020010000040020621085c26, k340 + 0x1c883cffffffffffffffffffffe1a0002d900029c3fffffa4dfffe937f868f300000000, k350 + 0x1c894e60016c80005b200007980000b640002d900003cbf2b5fffcad7f868f2ffda0800, k328 + 0x1c883d000000000000000000000000007980000f30000001e60000797f868f300000000, k319, k210, 0x3ccf6cc01e6f307981e61e607987980f30007a73001e9cc003d39800007980001e601e63dd7c084, k208, k212, k214, k208 + 0xf300003cc000079800000000000000003cc0000000000, k211, k209, k408, k213, k408 + 0x2d90000b640000f30003cc0000f30000000000000000, k215, 0x7d4c001f53000222c7980011160026718000f3f3097e3cfcc00f301e60f6ea603db30003cde6142045, k269 - 0x1c79fffffcad8007001ffffda0348b479e162c67ff2b9529a1b53338038d7851c2880, 0x2400050100074000480e41001008c18110081e3, 0x2400050100074000480c42001008c10110081e3, k268 + 0xf2fffe19fffff149800027ddff0d7971c28e08d0797f0d1c76ad7fff4ab2864ad5fb8fa460, 0x108000001020000001100000002200080000000a000000408000001aa000000020010002000101000000104038000200040001040000004000200020402c0004000800040abca7, 0x40002000100010000800040000180180008000200020000800080001000200002000080002000200008000800010002000020006000020018000080060000102000000204210e6426, 0x2400050100054000480c41001008c18210081e3, 0x2400050100054000480c42001008c10210081e3, k408 + 0x1e50d007943401e50d0003cc0000f2fffc70c000000000, 0x222c001f53000222c79800111601e679800111600016c83cc1e601e60f33cc0f30f300f3079c826a85], [k16, 0x24000905004040101001040040800408010a9a2, k16, k12, k151 + 0x7fffffffe00000000, k12, k8, k18, k152, k18, k27, k158, k27, k8, 0x20200a01004040101001040040040401010ada2, k34, 0x24000905004040100801008040800420010a9a2, k34, k34, 0x21000a01004040100041001040200420010a9a2, k152 + 0x200000000, 0x10800be70020401000408020401002380109922, k24, k24, k27, k287 - 0x797ff867fffffffffffffffffffffffffffffffff11457ff95affdff6bffc3b9800000000, k27, k151, 0x20400a01004040101001040040080402010a9a2, k144, 0x20200809004040100041001040040440010ada2, k271 - 0x3cb0d00f30000000000000000000000000000000000f2fffffffffffff867f8680000000000, k158 - 0x5fffffffc20000000, 0x20100805004040100401010040020440010aba2, k281 + 0xf300000000000000000000000000000000001a94000000001e233fff868000000000, 0x10080a070020401004008200400102408109922, k151 + 0x200000000, 0x10800a210020401010008400401002040109922, 0x10800a410020401010008400401002080109922, k29, 0x20400a01004040101001040040080448010a9a2, k29, k10], [k236 + 0x1e5e1a07978681e5e1a000000000000000000000000000, k268 - 0xf28680003cc00f2682f3062c72ffe1af2fe1dc46800ea7579bc4880a45fc0, k275 + 0x1e586807961a01e5c34000000000000000000000000000, k12, k116, k12, k0, k47, k79, k47, k79, k0, k79, k0, k19, k19, k1, k47, k78, k47, k227, k78, k1, k78, k1, k34, k118, k34, k2, k79, 0x3cc007a7307981e61e607987980f300798f301e63cc0798799e60079f9801e9cc003dd37b04, k215, k268 - 0xf2867ffe93800f2859c26fb526ffff1c2e388d8e1a0b54d79b8f41e5d5d00, k79, k2, k79, k2, k19, k19, k1, k47, k78, k47, k78, k1, k78, k1, 0xf30798000000c5707980f31e607987980f30003d39801e9cc003d39800003cc0001ed98003d59f0e4, 0x108000000840000002100000004200080000001200000040800000112000000040010002000101000000104030000200040001040000008000200020402c0004000800040adca7, k289 - 0x6f887ffff0d000f2a02c784a1ffffffffff2bca55c8d54a0003529e60f3000, k459, 0x2400090100054000480c41001008c10210081e3, 0x2400090100054000480c42001008c10210081e3, k23, k117, k23, k2, k48, k79, k48, k79, k2, k79, k2, 0x4010020401000108004400802000109922, k116, 0x3cbffff0d00000001e607981e61e601e67980f30007a730007a73003d3a72f86f981e607980003d433844, k0, k79, 0x10800000108000000108000000420008000080020000000280001000a00000002800040000801040088001400088000400010000802020014000200050020200020081004ae327, k79, k0, k79, k0, k228, k9, k116, k9, k0, k47, k79, k47, k79, k0, k79, k0], [0x400812030020401000108004410002400109922, 0x41001201004040101001008041000440010a9a2, 0x40101201004040100021000841000440010aba2, k45, 0x8000880020000200000020800200022000800000012000000048000400260000000400010002000050001000140000000400080000c000400110000000200010000200010000a3b27, k45, k42, k43, k43, k48, k48, k42, k49, 0x44001109004040100801020041000440010a9a2, k49, 0x408012210020401001008040410002400109922, 0x40001001004040101001000041000440010a9a2, 0x41001201004040100201008041000440010a9a2, 0x40201009004040101001001041000440010ada2, k54, 0x40001001004040100201000041000440010a9a2, k54, k44], [0x804a0203004040100011000441000440010a9a2, k81 + 0x40000, k179 - 0x8000000008000200000000, k77 - 0x70000, k82, k77 - 0x70000, k81, 0x101000001004000001010000002020008000002020000000280000020600000020000100800001100000001404080002000201004000010000200010040c00020002000140cdca7, k81, 0x77536165007753616500773770d65007753616500077536173e6b28003bd664ca0001ebbd028003bd664ca00002cb4178003b9aca03b9ae7cd65430e2340003b9bb86b280430e23400003b9ae7cddc3d075940773594ee6b2f73d075940773594ee6b2f73597b9acbdd1f7f0c9, k82, k82, k82, k82, 0x80520205004040100021000841000440010aba2, k90, k90, k76 - 0x10000, k76, k79, k76, k344 - 0xeb680103f7a00eb69e328c8188d00075b5cebe8001c7ae3d779a000757740, k327 - 0xf11a0001e50d00f1eea0075b3fc34f2ff0924d0000b64038fb97f0cffe19c3c8abbc0, k79, k79, k79, k79, k80, k77, k77, k80, k80, k80, k80], [0x400822030020401000108004410002400109922, 0x4040227100204010008080e0400102004109922, k167 + 0x6000000000000, 0x80402011004040100081008040020400810a9a2, k165, 0x81002201004040100201008040040401010a9a2, k165 + 0x8000200000000, k159 + 0x400000000000000080200000010000000, 0x4400236900204010080082c0401002040109922, k167, k165 + 0x4000100000000, k167 + 0x200000000, 0x4000226100204010000084c0404002200109922, k165, 0x400822050020401000108008410002400109922, k45, 0x400000001000080002040000004100008000200020000800080001000200002000000002000010008008000010020100020000000020000000080400000100180000204210e6426, k45, k42, k43, k43, k48, k48, k42, k49, k165 + 0x180010000400000000, k49, k159 + 0x20fc003f0000000, k159 + 0x20000000000000004020fc003f0000000, k54, 0x408023f900204010010087f0410002400109922, k54, k44], [k236, 0x3cc3cc12fc1e60f344581e61e607987980f30001f530007d4c001ed9801e67980799e600f33dd7c084, k236, 0xf300f3408c1e60f390481e61e607987980f30001f530007d4c001ed9803cc7980f31e603cc3dd37b04, k408 + 0x1c79fffffffffffffffffffffffff2b5fffcad7fff2b5ffcad7fff2b6000000000000000, k319 + 0x1c7a00f30000000000000000000000000000000000000000eb68003ada00071e80000000, k223, 0x100008000410020801040082004100208000040020000800080001000200002000001000400004008000010010001e4002000000800400002008000008010000020020421086426, k323 + 0xf300000000000000797e1a797d26e9383cc0000, 0x100008001010080802040102000100e08000080020000800080001000200002000001000800010008000020010001c00020000010008000100080000200100000400204210a6426, k325 - 0x3cb8681a97cc01de680000000102e6401e6d6851c21490a6a6f20d016c8000, k323, k323 + 0xf300000000222fcc0000f3000001e60f307a0c8b4e42930798360, k167 - 0x10003b000f07d4f07c3b9f1ff7f1027bf, k167 - 0x10003b000f07d4f07c3b9f3fe7f1027bf, k236 + 0x5b200016c80001e6000000000000000000000000000, k229, k275, k224, k306 - 0xb2745b2e3c867fe2197ff867ffff149f9058d1e452f47942c6f947048650d0079433c228a6c1, k336, k335, k225, k408 + 0x1c79fffffffffffffffffffffffff867fffe19ffff49c038f4000e3cfffe1a0000000000, k236, k276, k217, k219, k218, k220, k349 - 0x3cb0d016c43401de7728680b6234ff42c35ac92b96e54a6c37a95a94d42680, k167 - 0x10003b000f07d4f0783b9f3ff7f1027bf, k221, k167 - 0x10003b000f07d4f0783b9f3fe7f1027bf, k308 + 0x1e50d0797ffffffffffffffffff8772ffe1dcbffe29300779a001de6800779a000000000, k222, k337 + 0x1e41a1e5fffffffffffffffffff8a4bffe292fffe38600779a001de6800779a000000000, k226], [], [], [], [], [k83], [k3], [k83], [k3]]⟩

end OMA.BB4HoleS2

open Turing Turing.BusyBeaver in
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro a b c q u v N h107
  have h11 : N 2 1 = none := rfl
  have hAlive : ∀ r s, ¬ (r = 2 ∧ s = 1) →
      ∃ r' w d, N r s = some (some r', Stmt.write w d) := by
    intro r s hne
    fin_cases s
    · cases hs : (v r).2 with
      | write w d => exact ⟨(v r).1, w, d, by simp [N, hs]⟩
    · have hr : r ≠ 2 := fun h => hne ⟨h, rfl⟩
      cases hs : (u r).2 with
      | write w d => exact ⟨(u r).1, w, d, by simp [N, hr, hs]⟩
  have hm : OMA.BB4HoleS2.Matches N (OMA.BB4HoleS2.baseTable a b c q) := by
    intro r s m hget
    fin_cases a <;> fin_cases r <;> fin_cases s <;>
      simp [OMA.BB4HoleS2.baseTable, OMA.BB4HoleS2.Table.get] at hget <;> subst hget <;> rfl
  have hg : OMA.BB4HoleS2.Goal a b c q := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases q
    exacts [OMA.BB4HoleS2.g0000.1, OMA.BB4HoleS2.g0001.1, OMA.BB4HoleS2.g0002.1, OMA.BB4HoleS2.g0003.1, OMA.BB4HoleS2.g0010.1, OMA.BB4HoleS2.g0011.1, OMA.BB4HoleS2.g0012.1, OMA.BB4HoleS2.g0013.1, OMA.BB4HoleS2.g0100.1, OMA.BB4HoleS2.g0101.1, OMA.BB4HoleS2.g0102.1, OMA.BB4HoleS2.g0103.1, OMA.BB4HoleS2.g0110.1, OMA.BB4HoleS2.g0111.1, OMA.BB4HoleS2.g0112.1, OMA.BB4HoleS2.g0113.1, OMA.BB4HoleS2.g1000.1, OMA.BB4HoleS2.g1001.1, OMA.BB4HoleS2.g1002.1, OMA.BB4HoleS2.g1003.1, OMA.BB4HoleS2.g1010.1, OMA.BB4HoleS2.g1011.1, OMA.BB4HoleS2.g1012.1, OMA.BB4HoleS2.g1013.1, OMA.BB4HoleS2.g1100.1, OMA.BB4HoleS2.g1101.1, OMA.BB4HoleS2.g1102.1, OMA.BB4HoleS2.g1103.1, OMA.BB4HoleS2.g1110.1, OMA.BB4HoleS2.g1111.1, OMA.BB4HoleS2.g1112.1, OMA.BB4HoleS2.g1113.1]
  exact hg N h11 hAlive h107 hm
