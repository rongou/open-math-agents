import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Busy Beaver BB(4) reduction step H2

Proof of `OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2` combining
holeA 0 and holeA 1 branches.
-/

/- Split hole-1 single-hole FAR search by the free blank write bit `a`. -/
-- Credit: @pageman

namespace OMA.BB4HoleA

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
      if Nat.beq cur.state.val 1 && Nat.beq cur.head.val 1 then .halted11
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
    (h11 : N 1 1 = none)
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    {rem : ℕ} {cur : Position} {step : ℕ}
    (hsum : step + rem = 107)
    (hrun : N.multiStep (Machine.init []) step = some cur.view) :
    match stepLoop tb rem cur step with
    | .halted11 => False
    | .done => True
    | .missing q a rem' cur' step' =>
      tb.get q a = none ∧ cur'.state = q ∧ cur'.head = a ∧ ¬ (q = 1 ∧ a = 1) ∧
      step' + rem' = 107 ∧ N.multiStep (Machine.init []) step' = some cur'.view := by
  induction rem generalizing cur step with
  | zero => simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.state cur.head with
    | none =>
      simp only []
      by_cases h0 : (Nat.beq cur.state.val 1 && Nat.beq cur.head.val 1) = true
      · rw [if_pos h0]
        simp only [Bool.and_eq_true] at h0
        have hs : cur.state = 1 := Fin.ext (Nat.beq_eq.mp h0.1)
        have ha : cur.head = 1 := Fin.ext (Nat.beq_eq.mp h0.2)
        have hnone : N.multiStep (Machine.init []) (step + 1) = none := by
          rw [Machine.multiStep_succ, hrun]
          simp [Machine.step, Position.view, hs, ha, h11]
        have hnone107 := Machine.multiStep_eq_none_mono hnone (by omega : step + 1 ≤ 107)
        obtain ⟨r0, T0, hr0⟩ := h107
        rw [hnone107] at hr0
        contradiction
      · rw [if_neg h0]
        have hne : ¬ (cur.state = 1 ∧ cur.head = 1) := by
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
    (h11 : N 1 1 = none)
    (hAlive : ∀ q a, ¬ (q = 1 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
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
  ∀ (N : Machine4), N 1 1 = none →
    (∀ r s, ¬ (r = 1 ∧ s = 1) → ∃ r' w d, N r s = some (some r', Stmt.write w d)) →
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
        checkTree 3 ((baseTable a b c q).set q1 a1 (moves16[i.1]'i.2)) rem1 cur1 step1 (cs.getD i.1 []) == some []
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
      rcases List.getElem_of_mem hm16 with ⟨i, hi, h⟩
      exact ⟨⟨i, hi⟩, h⟩
    have hci := h i
    rw [hsl, hi, beq_iff_eq] at hci
    exact checkTree_sound hci N h11 hAlive h107 (matches_set hm hm_cmd) hsum1 hrun1

private def k0 : ℕ := 0x2204809e0
private def k1 : ℕ := 0xa204009e0
private def k2 : ℕ := 0x42204809e0
private def k3 : ℕ := 0x82204809e0
private def k4 : ℕ := 0x402204009e0
private def k5 : ℕ := 0x442204009e0
private def k6 : ℕ := k5 + 0x40000
private def k7 : ℕ := 0x80a204409e0
private def k8 : ℕ := 0xc02204609e0
private def k9 : ℕ := 0x2002204009e0
private def k10 : ℕ := 0x2042204009e0
private def k11 : ℕ := 0x2082204009e0
private def k12 : ℕ := 0x210a204009e0
private def k13 : ℕ := k12 + 0x8000
private def k14 : ℕ := 0x2142204089e0
private def k15 : ℕ := k14 + 0x38000
private def k16 : ℕ := k14 + 0x78000
private def k17 : ℕ := 0x2182204089e0
private def k18 : ℕ := 0x220a204089e0
private def k19 : ℕ := 0x2412204109e0
private def k20 : ℕ := 0x2422204209e0
private def k21 : ℕ := 0x250a204209e0
private def k22 : ℕ := 0x2522204209e0
private def k23 : ℕ := k22 + 0x8000
private def k24 : ℕ := 0x252a204209e0
private def k25 : ℕ := 0x290a204409e0
private def k26 : ℕ := 0x2922204489e0
private def k27 : ℕ := 0x294a204409e0
private def k28 : ℕ := 0x2982204409e0
private def k29 : ℕ := 0x2d42204209e0
private def k30 : ℕ := 0x2d62204209e0
private def k31 : ℕ := 0x2e0a204089e0
private def k32 : ℕ := 0x2e82204809e0
private def k33 : ℕ := 0x2f0a204789e0
private def k34 : ℕ := 0x420a204109e0
private def k35 : ℕ := 0x4242204809e0
private def k36 : ℕ := 0x4a0a204409e0
private def k37 : ℕ := 0x4c0a204109e0
private def k38 : ℕ := 0x4c62204709e0
private def k39 : ℕ := 0x4c82204809e0
private def k40 : ℕ := 0x4e0a204709e0
private def k41 : ℕ := 0x8002204009e0
private def k42 : ℕ := k41 + 0x10000
private def k43 : ℕ := k41 + 0x40000
private def k44 : ℕ := k41 + 0x80000
private def k45 : ℕ := 0x810a204089e0
private def k46 : ℕ := 0x8402204009e0
private def k47 : ℕ := k46 + 0x40000
private def k48 : ℕ := 0x8412204109e0
private def k49 : ℕ := 0x8422204109e0
private def k50 : ℕ := k49 + 0x30000
private def k51 : ℕ := k49 + 0x70000
private def k52 : ℕ := 0x8442204109e0
private def k53 : ℕ := k52 + 0x30000
private def k54 : ℕ := k52 + 0x70000
private def k55 : ℕ := 0x850a204089e0
private def k56 : ℕ := k55 + 0x18000
private def k57 : ℕ := 0x880a204209e0
private def k58 : ℕ := 0x8822204109e0
private def k59 : ℕ := k58 + 0x70000
private def k60 : ℕ := 0x8882204809e0
private def k61 : ℕ := 0x8c0a204409e0
private def k62 : ℕ := k61 + 0x20000
private def k63 : ℕ := 0x8c22204209e0
private def k64 : ℕ := k63 + 0x40000
private def k65 : ℕ := 0x8c42204109e0
private def k66 : ℕ := k65 + 0x10000
private def k67 : ℕ := k65 + 0x70000
private def k68 : ℕ := 0x8c62204109e0
private def k69 : ℕ := k68 + 0x10000
private def k70 : ℕ := k68 + 0x50000
private def k71 : ℕ := k68 + 0x70000
private def k72 : ℕ := 0x8d0a204409e0
private def k73 : ℕ := 0xa50a204209e0
private def k74 : ℕ := 0x1000a204409e0
private def k75 : ℕ := 0x10022204809e0
private def k76 : ℕ := 0x10042204809e0
private def k77 : ℕ := 0x10082204809e0
private def k78 : ℕ := 0x10442204409e0
private def k79 : ℕ := 0x1080a204409e0
private def k80 : ℕ := 0x10822204809e0
private def k81 : ℕ := 0x10842204809e0
private def k82 : ℕ := 0x10862204409e0
private def k83 : ℕ := 0x10882204809e0
private def k84 : ℕ := 0x1090a204089e0
private def k85 : ℕ := 0x10a0a204109e0
private def k86 : ℕ := 0x10c0a204209e0
private def k87 : ℕ := 0x10c22204609e0
private def k88 : ℕ := 0x10c42204609e0
private def k89 : ℕ := 0x10c62204209e0
private def k90 : ℕ := k89 + 0x40000
private def k91 : ℕ := 0x1880a204609e0
private def k92 : ℕ := 0x18812204809e0
private def k93 : ℕ := 0x18842204609e0
private def k94 : ℕ := 0x18862204209e0
private def k95 : ℕ := k94 + 0x20000
private def k96 : ℕ := k94 + 0x40000
private def k97 : ℕ := 0x18882204409e0
private def k98 : ℕ := 0x18c0a204209e0
private def k99 : ℕ := k98 + 0x40000
private def k100 : ℕ := 0x18c22204109e0
private def k101 : ℕ := k100 + 0x10000
private def k102 : ℕ := k100 + 0x50000
private def k103 : ℕ := 0x18c42204209e0
private def k104 : ℕ := k103 + 0x20000
private def k105 : ℕ := k103 + 0x40000
private def k106 : ℕ := 0x18c62204209e0
private def k107 : ℕ := k106 + 0x20000
private def k108 : ℕ := k106 + 0x40000
private def k109 : ℕ := 0x18d0a204209e0
private def k110 : ℕ := 0x1ad0a204409e0
private def k111 : ℕ := 0x1cc0a204709e0
private def k112 : ℕ := k111 + 0x10000
private def k113 : ℕ := 0x1ce0a204109e0
private def k114 : ℕ := k113 + 0x60000
private def k115 : ℕ := 0x1ef0a204089e0
private def k116 : ℕ := 0x20000400010100084002000040001099a2
private def k117 : ℕ := k116 + 0x8000200000000
private def k118 : ℕ := k116 + 0x8000200000000001000
private def k119 : ℕ := k118 + 0x8000200000000
private def k120 : ℕ := 0x8200004000101001040040000400010a9a2
private def k121 : ℕ := 0x4000000400010100084002000040001099a2
private def k122 : ℕ := k121 + 0x1000040000000
private def k123 : ℕ := k121 + 0x8000040000000
private def k124 : ℕ := k123 + 0x1c0000000
private def k125 : ℕ := k121 + 0x8000200000000001000
private def k126 : ℕ := k125 + 0x1000040000000
private def k127 : ℕ := k125 + 0x8000080000000
private def k128 : ℕ := k127 + 0x180000000
private def k129 : ℕ := 0x4000080402010100084002000040001099a2
private def k130 : ℕ := k129 + 0x8000200000000001000
private def k131 : ℕ := 0x4002000400010100084002000040001099a2
private def k132 : ℕ := 0x40040004000101001040040000400010a9a2
private def k133 : ℕ := 0x4020000400010100084002000040001099a2
private def k134 : ℕ := k133 + 0x8000200000000001000
private def k135 : ℕ := 0x402004020201010008400204002200109922
private def k136 : ℕ := k135 + 0x200000000000000
private def k137 : ℕ := 0x100004002000080500004000000800000001a3
private def k138 : ℕ := k137 + 0x8000000
private def k139 : ℕ := 0x200000001200048100084002100041001059a2
private def k140 : ℕ := k139 + 0x8000200000000001000
private def k141 : ℕ := 0x800000000200008100084002100044001059a2
private def k142 : ℕ := k141 + 0x8000200000000001000
private def k143 : ℕ := 0x1000040000200008100084002100040001059a2
private def k144 : ℕ := k143 + 0x8000200000000001000
private def k145 : ℕ := k143 + 0x20000800000000000000000004000
private def k146 : ℕ := k145 + 0x8000200000000001000
private def k147 : ℕ := 0x1008040201200048100084002100040041059a2
private def k148 : ℕ := k147 + 0x8000200000000001000
private def k149 : ℕ := k147 + 0x20000800000000000000000004000
private def k150 : ℕ := k149 + 0x8000200000000001000
private def k151 : ℕ := 0x100806020120005010008400400102004109922
private def k152 : ℕ := 0x1010040440009000300014000201800040201a3
private def k153 : ℕ := k152 + 0x4000100000000000000000000000000
private def k154 : ℕ := 0x108004200200808050000c000201800040201a3
private def k155 : ℕ := k154 + 0xe1f8387c00078001e3e8203c0e577f
private def k156 : ℕ := k154 + 0x3e1f8387c00078001e0e8203c0e577f
private def k157 : ℕ := k156 + 0x3000000000000
private def k158 : ℕ := 0x108006210020401010008400201002040109922
private def k159 : ℕ := 0x110004400200808050000c000201800040201a3
private def k160 : ℕ := k159 + 0x1ff80803ffff7fffdfeffffbfe0000
private def k161 : ℕ := k160 + 0x10000000000000
private def k162 : ℕ := k160 + 0x2000000000000000400010000000
private def k163 : ℕ := 0x1188046231200c501000840040c8020c410f922
private def k164 : ℕ := 0x20000800004000101001040040000400810a9a2
private def k165 : ℕ := 0x2008080280402010100014000480802010081a3
private def k166 : ℕ := 0x21000820805020101004140004209104040a1e3
private def k167 : ℕ := k166 + 0x1f83afe0f07ffbeffffbdfeefbfbf5fc0
private def k168 : ℕ := k167 + 0x3c200f0780001000044000100806000
private def k169 : ℕ := k168 + 0xf0003c0000000000000
private def k170 : ℕ := k167 + 0x7c401f0f8000100004800020100a000
private def k171 : ℕ := k170 + 0xf0003c0000000000000
private def k172 : ℕ := k170 + 0xff0000003ffffffa010e3f400040
private def k173 : ℕ := k172 + 0x100000000000000000000000000
private def k174 : ℕ := 0x2200088020100800500104004020800804021a3
private def k175 : ℕ := 0x2400090020100800500104004020800804021a3
private def k176 : ℕ := 0x8200208040201008100204008100804001049a3
private def k177 : ℕ := 0x8400210080402010100404010100804001089a3
private def k178 : ℕ := 0x1000082000020401010008400201002080109922
private def k179 : ℕ := k178 + 0x200000000000000
private def k180 : ℕ := 0x10008400001200048100084002008040001059a2
private def k181 : ℕ := 0x10010400404020100900004000004800100001a3
private def k182 : ℕ := k181 + 0x402010080000000000400010000000
private def k183 : ℕ := 0x10080420010400410100084002080040401099a2
private def k184 : ℕ := k183 + 0x8000200000000002000
private def k185 : ℕ := k183 + 0x1fffdfffffffffffffff8ffdfffffff80
private def k186 : ℕ := k185 + 0x200000000000000
private def k187 : ℕ := 0x10200408002010082100004000400800080001a3
private def k188 : ℕ := 0x10400410002010082100004000400800080001a3
private def k189 : ℕ := 0x20010800404020100900004000004800100001a3
private def k190 : ℕ := 0x200208200044001101001040040040401010ada2
private def k191 : ℕ := 0x200408200084002101001040040040401010a9a2
private def k192 : ℕ := 0x20100804020204008100084002040041001079a2
private def k193 : ℕ := k192 + 0x80001fffffffffff000
private def k194 : ℕ := k192 + 0x20000800008000200000000003000
private def k195 : ℕ := k192 + 0x1bfe01fc807ffffffffffcffff40004000
private def k196 : ℕ := k195 + 0x2000000000000000001000040000000
private def k197 : ℕ := k196 + 0x8000205fffffffff000
private def k198 : ℕ := 0x20800800000204008100104004004040101069a2
private def k199 : ℕ := k198 + 0x402000000000000000003c000f0000000
private def k200 : ℕ := k198 + 0x804000100000000000000000000000000
private def k201 : ℕ := 0x31188c46201200048100084004048020c4107922
private def k202 : ℕ := 0x40000000001200048100104004100041001069a2
private def k203 : ℕ := 0x40101004002200080500204008040800088061a3
private def k204 : ℕ := k203 + 0xf8000000
private def k205 : ℕ := 0x80101004002100084100114000420910804021e3
private def k206 : ℕ := 0x80102004002100084100114000420910404021e3
private def k207 : ℕ := k206 + 0x40000000
private def k208 : ℕ := k206 + 0x2ffffc4002f000fc5fef1c0c07fc0
private def k209 : ℕ := 0x80402020010400410100084002080042001099a2
private def k210 : ℕ := k209 + 0x8000200000000001000
private def k211 : ℕ := k209 + 0x1000040000000000000000000000000
private def k212 : ℕ := k211 + 0x8000200000000001000
private def k213 : ℕ := k209 + 0x7000000000000000000000000000000
private def k214 : ℕ := k213 + 0x40000008000200000000001000
private def k215 : ℕ := k213 + 0x1c0000000000000000000000000
private def k216 : ℕ := k215 + 0x80001f8fffe40001000
private def k217 : ℕ := k216 + 0x70001c0000000
private def k218 : ℕ := 0x8040603004020201010008400201002040109922
private def k219 : ℕ := 0x9048243209020241010008400209002240109922
private def k220 : ℕ := 0x100000000000200008100084002100044001059a2
private def k221 : ℕ := k220 + 0x8000200000000001000
private def k222 : ℕ := k220 + 0x800000080001f3fffc00001000
private def k223 : ℕ := 0x100004020000400010100084002000040001099a2
private def k224 : ℕ := k223 + 0x1000040000000
private def k225 : ℕ := k223 + 0x8000200000000001000
private def k226 : ℕ := k225 + 0x1000040000000
private def k227 : ℕ := 0x10000c02020120005010008400201002040109922
private def k228 : ℕ := k227 + 0x200000000000000
private def k229 : ℕ := 0x1000440200024000901001040040080402010a9a2
private def k230 : ℕ := 0x10008402200120005010008400201002040109922
private def k231 : ℕ := k230 + 0xf0003c000000000000000000000000
private def k232 : ℕ := k231 + 0x200000000000000
private def k233 : ℕ := 0x100100804020200808100104004004040101069a2
private def k234 : ℕ := 0x1001040200014000501001040040200408010a9a2
private def k235 : ℕ := k234 + 0x1f0007bfffffffffffe3fff90000000
private def k236 : ℕ := 0x100201008040200808100104004010040401069a2
private def k237 : ℕ := 0x1004040200024000901001040040800408010a9a2
private def k238 : ℕ := 0x100800000000204008100104004040040801069a2
private def k239 : ℕ := k238 + 0x80000000
private def k240 : ℕ := k238 + 0xffffffffffff7fffe0c00037ffff000
private def k241 : ℕ := k240 + 0x8000200000000001000
private def k242 : ℕ := 0x100804004020200808100104004004040101069a2
private def k243 : ℕ := k242 + 0x402000000000000000000c00030000000
private def k244 : ℕ := 0x3cc0000f3000204600081180010231e600f379803cde60079800007980001ed98003dd37b04
private def k245 : ℕ := k244 + 0xf11a003c46800f20d00000000000000000000000000000000000000000000000
private def k246 : ℕ := 0x3cc1e60f3000097e00025f800088b1e600f379803cde60079800007980001e600003dd37b04
private def k247 : ℕ := k246 + 0x16c80005b200007980000000000000000000000000000000000000000000000
private def k248 : ℕ := k246 + 0x7978681e5e1a0797868000000000000000000003cc0000f300001e60000000000
private def k249 : ℕ := 0xf300000000000f300f31e603cc7980f30f31e6003d39800f4e6003d398007b66001e6f3003d433304
private def k250 : ℕ := k249 + 0xf30000000000
private def k251 : ℕ := 0x1e6000222c0001e6000081180007980008119e60079f9801e7e60079f98003cc1e60f300003dc44084
private def k252 : ℕ := k251 + 0x1e41a000000000000000
private def k253 : ℕ := 0x1e6f300b640002d9f30097e00025f87980f31e600f379803cde6007980079f9801e7e60079bdd37b04
private def k254 : ℕ := k253 + 0x1e5e1a00000000000000
private def k255 : ℕ := k253 + 0x1e5ea2afffffffffffff8687980000000000000000000001de6800779a001de680000000
private def k256 : ℕ := k255 + 0x5b200016c80001e6000000000
private def k257 : ℕ := 0x1e9cc01ea08c04c8f783db3003cde60079f99e6003d39803cde6007981e601e7e601e63cc03d59ea24
private def k258 : ℕ := k257 + 0x1e6007aafc00000000
private def k259 : ℕ := 0x2d900007983cc2d907981e61e607987980f31e6003d39800f4e6003d398007b66001e60079bd433304
private def k260 : ℕ := k259 + 0x1e58680000000
private def k261 : ℕ := 0x3ccf300f33cc03ccf3010230004bf00010231e60f325f80f31e600020464bf8118f301e60f307b9745
private def k262 : ℕ := 0x408c001023000408c0010230000f300010231e60f325f80001e600025f92fc0000f30000f300003145
private def k263 : ℕ := k262 + 0xf2ffffe1a01e50d007983db4e50d00000001e60000f3000016ce687cc1e60f306a53cc25c20
private def k264 : ℕ := k263 + 0x1e5ffffc3400000000
private def k265 : ℕ := 0x7980001e600003cc3cc01e60000798001f531e600f379803cde60079800007983cc1e600003dd37b04
private def k266 : ℕ := k265 + 0xef34000798000000000
private def k267 : ℕ := k265 + 0x7980001a940000000000000000000000000000000000000000000000000000f3000000000
private def k268 : ℕ := k267 + 0xef340006a5000000000
private def k269 : ℕ := 0x799e600f33cc03ccf6cc3cd7418f301e600097e0f3445800097e00007983cc0000f300000000003b65
private def k270 : ℕ := k269 + 0xf33cbfffffffffff8e17ffff0d0000000000000000000000000000000000000000000000120
private def k271 : ℕ := k270 + 0x3c46800f3ef35c78fdd71e86a50f2867f1bf34003c4680079069a9b9806a6e600f33dd70a7f
private def k272 : ℕ := k271 + 0x3ca1a00f286801e50d00000000
private def k273 : ℕ := 0x7a73000f4e6003d39bcc6a507980001e60f31e60f362b800097e00025f83cc0000f300000000003b65
private def k274 : ℕ := k273 + 0x1e5ffffc33fff0cfffffffffffffffffffe1a0000000000000000000000000000000000000
private def k275 : ℕ := k274 + 0x797ffff0cf868000000000000f30000000000000000000000000000000
private def k276 : ℕ := 0x8118001023000408c79b4366c80f300000f31e60f362b80001e600025fb15d6c80f30000f300003b65
private def k277 : ℕ := k276 + 0x1022fffdfb9865cdf9383ccf300eb67fffffe1a0003cbffffe93cbf25f9e600006a53cc1dbe0
private def k278 : ℕ := 0x88b0001e600004bf07981e61e607980000f31e6003d39800f4e6003d398007980001e601e63d433304
private def k279 : ℕ := k278 + 0x7961a00000000
private def k280 : ℕ := k278 + 0xf30000000000000000001e60000000000000000000000000000000079800000000044580
private def k281 : ℕ := k280 + 0x1e586801e41a00000000
private def k282 : ℕ := k278 + 0x797ff0d3cbffffe1dcc00001e5fffffffffffffffffffff877300003cc00005b20003cc00
private def k283 : ℕ := k282 + 0x7bdf800000000
private def k284 : ℕ := 0xf37980408c00102a9803ea6000fa987980f31e600f379803cde60079bcc007a73001e7e6003de2ab04
private def k285 : ℕ := k284 + 0x3cbfffffffffe938000000000
private def k286 : ℕ := k284 + 0x1e51497fffffffffffff86bcbfffffffffffffffffffffc525fff1497ffe386000000000
private def k287 : ℕ := k286 + 0x5b200016c80001e6000000000
private def k288 : ℕ := 0x3ccf300f6cc001f62300f4e6003d3987980f31e600f379803cde60079bcc007a73001e7e6003dd37b04
private def k289 : ℕ := k288 + 0x797fffffffffe938000000000
private def k290 : ℕ := 0x3db3000f30f301e63d3981e61e6079800f3f31e6003d39800f4e6003d398007b66001e60f303d433304
private def k291 : ℕ := 0x79801e7e60079f9a24a61ed98007b66000fa99e6003d39800f4e6003cd218379bcc01e61e603d0a7bc4
private def k292 : ℕ := 0x7980f37981e607a73003cc79801ed9803cc799e60079f9801e7e6007980079bcc0798f30079bdc44084
private def k293 : ℕ := k292 + 0x797fffc3400007980000000
private def k294 : ℕ := 0xf33cc03ccf300799e6001e60f3079fb660f3f4e6001ed98008a960001e6f6cc003db4e60798798404c5
private def k295 : ℕ := k294 + 0x3ccf300799e5fff0cf86800f4e6002d9000f11a0051301800001d6d00075b8a660b76b7e8a9e0
private def k296 : ℕ := k295 + 0x1e6000000000000007988118f30f30000000
private def k297 : ℕ := 0xf379803cde600f31e6000f4e6003cc1e60f4e7e60f325f83cc1e60001e612fc0000f30000f300003145
private def k298 : ℕ := k297 + 0x1e51c307980001e51c316c8000
private def k299 : ℕ := 0x1e6003d39800f3f3000001ed98007b66000fa99e6003d39800f4e6003cc000079bcc01e61e603d067304
private def k300 : ℕ := k299 + 0x79800f4e600079800000000000000000b640002d900003cc0f2fffc70bfffe9380057d0e0
private def k301 : ℕ := k300 + 0x798079f9800000000
private def k302 : ℕ := 0x1e679803ccf300f33cc001ebc1303cc1e60f4e7e60f362b80001e600025f83cc0000f300000000003b65
private def k303 : ℕ := k302 + 0x16c8003cc00000000000016c800000000000000000
private def k304 : ℕ := k303 + 0x2d9000000000000000000000
private def k305 : ℕ := k302 + 0xf2ffffe19ffffe19ffffffffffffffffffe1a0000000000000000000000000000000000000
private def k306 : ℕ := k305 + 0xf30003cc0000000000000f3000000000000000000
private def k307 : ℕ := k306 + 0x1e6000000000000000000000
private def k308 : ℕ := k302 + 0x3ccf2fffffffffffa4e003db4e6001e5fff0e8ae00088b000016d7300003cc1e607987983c960
private def k309 : ℕ := 0x79800f4e6003d39800f3010230003ccf3010231e612fc7980f31e603cc7984bf0798f307980f307b9745
private def k310 : ℕ := k309 + 0x1e5ffffc340000001e60000b640001e600007980001e60000797a4de1a0000b63a4e1e60f2fca0
private def k311 : ℕ := k310 + 0x797ffff0d0000000000
private def k312 : ℕ := 0xf30f303cc0f307983cc7980799e601e60f30799e6003d39800f4e6003d398007b66001ed98003d7ff304
private def k313 : ℕ := 0x1e600000003cc1e60f307981e600001e67980799e6003d39803cde6007981e601e7e601e63cc03dd36d84
private def k314 : ℕ := k313 + 0x1e60000000000000000000000000000000d4a000d4a0001a94000000000
private def k315 : ℕ := k313 + 0x797fffe19ffff86800000005b200007980000b640000000000000d4a05b3e60000b64000000d80
private def k316 : ℕ := k315 + 0x1e5ffffffffffffffffffffffffffffffffffffffffffff867fffe19ffff49c000000000
private def k317 : ℕ := k313 + 0x25f7c34f2ff0d097df0d0799115a4e0798000ef70bffc432fff8a687af11fb32ddba94ef2a6b9e1
private def k318 : ℕ := 0x1e60f300003cc1e600007981e600007980000799e600f379800f4e6007987980798798079bcc03d067844
private def k319 : ℕ := k318 + 0x16c7fffe1a000000000
private def k320 : ℕ := k318 + 0xba0c0003527fffe1a000000000
private def k321 : ℕ := k318 + 0x1e6000000000000000000000000000000000000016c7fffe1a000000000
private def k322 : ℕ := k321 + 0xba0c0001e60000000000000000
private def k323 : ℕ := k318 + 0x797c33e1a000000000000000000000797fffffffffffffffffc3b1e8001de68173db40003cc180
private def k324 : ℕ := k323 + 0xf2fffffffffffa4e7980000000000000000000003c4e17ffe2197e8c24bffffffe80
private def k325 : ℕ := k324 + 0x3528000eb68000b64000000000
private def k326 : ℕ := k324 + 0x71e8001de67fffc34000000000
private def k327 : ℕ := k324 + 0x1e605b1867ffffffff49bffffffffffc3b1e8001de68173db3ffffffac0
private def k328 : ℕ := k323 + 0x4bef869e600007980000f2ffffff49bffffffffffff867fffe19ffffffffffffff940
private def k329 : ℕ := k328 + 0x79800000000000000000000000
private def k330 : ℕ := k323 + 0x1e6003cc000001e5fffffffffffffff49bfffffffffffffffffffffffff867fffffff940
private def k331 : ℕ := k330 + 0xef340000000000000000000000000000000000000000000000000000000000000000
private def k332 : ℕ := k331 + 0x7980000000000
private def k333 : ℕ := k323 + 0x3cc2d907987980001e60000797fffff49bffffffffffff868797e1a1e5f868797ffff940
private def k334 : ℕ := k333 + 0x7978681e5e1a00000000000000
private def k335 : ℕ := k323 + 0x79804bef869e600007980000f2ffffff49bffffffffffff8772ffe1dcbff86f980003c540
private def k336 : ℕ := k335 + 0x79f9800000000
private def k337 : ℕ := k335 + 0x788d0000000007aec800000000
private def k338 : ℕ := k323 + 0xf3002dcd3987980001e60000797fffff49bffffffffffff8865ffe2197ff8865ffffff940
private def k339 : ℕ := k338 + 0x1e6000071e8000000000000000
private def k340 : ℕ := k338 + 0x7799f0ede6800779a001de6800000000000000000000779a001de6800779a000000000
private def k341 : ℕ := k340 + 0x779a001de68000000000000000000000000000000000000000000000000000000
private def k342 : ℕ := k323 + 0xf30002d8f8687980001e60000797fffff49bffffffffffffc33ffff0cffffa4dfffffff940
private def k343 : ℕ := k342 + 0x3cc0000f300000000000000000
private def k344 : ℕ := 0x1e688b44580003cc1e60f3204600020460008119e600f379800f4e6003cc01e679801e7e60079bd0679c4
private def k345 : ℕ := k344 + 0x7980001e5e1a00000000000000
private def k346 : ℕ := 0x1e6904c4580798002046f3204600020460008119e600f379800f4e6003cfcc0079bcc01e6f3003d0679c4
private def k347 : ℕ := k346 + 0x7980001a940000000000000000
private def k348 : ℕ := 0x2046f3081180000f30007981e600003cc0000799e600f379801e7e6003d398007b66001ed98003d4ad224
private def k349 : ℕ := 0x25f800f4e6003d39800f4e60f3079930b4e60f31e612fc7980f31e603cc03ccf300f42fc03ccf307b93e5
private def k350 : ℕ := k349 + 0xf2ffffe1a000000000
private def k351 : ℕ := 0x20800000048000000208000000220000100408801000200001000888004002000800000802000102048000008120000000400204000000400220002040880002000201112b6b27
private def k352 : ℕ := 0x3000200008000800850001002100002004000300010001c0002000600004000c0008000018020000040080004380200000600080040000400100001000700002000c0006400e6ca7
private def k353 : ℕ := k352 + 0x800000003ffffffff800000001fffffffffffffffffffffffeffffffffc000000000000
private def k354 : ℕ := 0x800040000000100008000000020001000004002000010004000020004000020020008000020020000040080000040200000200c0000020300000040100000040800000201090fd926
private def k355 : ℕ := 0x800042002000008008000010020000040040002000040002000200020000200020008000020020000020080000100200000100c0000020040000020c00000200400000201210faf26
private def k356 : ℕ := k355 + 0x2000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def k357 : ℕ := 0x1dcd650ee729b5940ee6b45cd650ee6d04d650ee6b45cd650ee6b2800eea6c2ca03b9bb86b2800eea6c2ca00ee7a0eb2800eea6c683aca00ee7a0eb2f7368624d4a00ee7a0eb28000218711a00ee6b281e449a9400775361650001dcd65ee6b45eb32650001dcd651dcf4a8170609
private def k358 : ℕ := k357 + 0xee6b280000000000000000000000000000001dcd64ffffc46536000001dcd65ee6b45cd65000001dcd64fffe2a9d09400
private def k359 : ℕ := 0x2b4a7fec000000afb2bb0000056aa9fb000000ad29ffb000000afb2bb0000000afb2bb0000056aa9fb0000002becaec0000ad146031335b015aaa7ec00000ae58c31335b002becaec2b3fb01853d5becaec00acfec2b3fb002b3fb0acfec0614f56fb2bb015a0313e2aec00acfec0000acfec002b3fb02b9630c4cd6d5a131fd800002b45180b9fd802b554fd8000002b3fb00acfec059f71f112b
private def k360 : ℕ := k359 + 0x567f0955607b554fd541351559fcd85396254d5efc255581ecfeca21933d435f4fd541351559fd7fe7ac2a4c04ffff53013fffffffd4c04fffffff9eb0b3ffffffed13c9cca4ffff5301ecfebfffffffd4c04fffa980953013fffffffffffffffa97f50d26c00000000000000000014f2d94a796ca00000

/-
FAR nonhalting certificates for holeA 0 (write-0 transition at state 1 blank, hole at (1, 1)).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/
private def g0000 : PLift (Goal 0 0 0 0) := ⟨solve0 [k242 - 0x1f1fffc800000080001f03ffc10001000]⟩
private def g0001 : PLift (Goal 0 0 0 1) := ⟨solve0 [k243 + 0xc00037ffffff7fffe0f0003bffff000]⟩
private def g0002 : PLift (Goal 0 0 0 2) := ⟨solve0 [k242 - 0x3f1fffc800000080001f03ffc10001000]⟩
private def g0003 : PLift (Goal 0 0 0 3) := ⟨solve0 [k32, 0x2400048100c1c008100c1c008100814000201e3, k32, k39, 0x8400108100e04008100e04008100864000845e3, k39, 0x1e69159d98003cc02082c0204600020460008119e600f379800f4e6003d398007b66001ed98003d0679c4, 0x20476c88118f300f30008119e620463cc03cc799e600f379801e7e6003d398007b66001ed98003d4ad224, 0x1e9e3bb79800f300f4e600f4e6000f4e6003d399e600f379800f4e6003d398007b66001ed98003d0679c4, k176 - 0x3c000f0000000000000000000000000, 0x1e9e3bb79800f301e7e600f4e6003cde60079f99e600f379800f4e6003d398007b66001ed98003d0679c4, k176 - 0x38200e0000020000000000000004000, k176, k176 - 0x30000c0000000000000000000000000, 0x20476c879807980f30000799e601e61e603cc799e600f379800f4e6003d398007b66001ed98003d0679c4, k176 - 0x2020080000020000000000000004000, k176, k176, 0x2d90f3079800007980003cc1e60f301e61e60799e600f379800f4e6003d398007b66001ed98003d0679c4, k176 + 0x4000100000000000000000000000000, k60, 0x20400408100604008100e04008100984002051e3, k60, 0x20400808100404008100c040081009040040a1e3, k77, k3, k77, k3]⟩
private def g0010 : PLift (Goal 0 0 1 0) := ⟨solve0 []⟩
private def g0011 : PLift (Goal 0 0 1 1) := ⟨solve0 [k242 - 0x3e1f0007c0000080001f03ffc10001000, k242 - 0x1f20000400000080001f03ffc10001000, k242 - 0x3c1e000780000080001f03ffc10000e00, k242 - 0x381c000700000080001f03ffc10000c00, k243 + 0xc00007ffffff7fffe0f0003bffff000, k242 - 0x3018000600000080001f03ffc10001000, k242 - 0x3f20000800000080001f03ffc10001000, k242 - 0x2010000400000080001f03ffc10001000, k242 - 0x4020000800000080001f03ffc10001000, k242 - 0x80001f03ffc0ffff000, 0x1800040300200048100084002100044001059a2, k238 + 0x40200fffc3ffffff7fffe0c00037ffff000, 0x280008050020008810008400210004400105ba2, 0x480010090020010810008400210004400105da2, 0x100801008040201008100084002100044001059a2, 0x8800201100200208100084002100044001059a2, k238 - 0x4000000080001f3fffc80001000, 0x10800402010200408100084002100044001059a2, k141, k199 - 0x20003800000080001f3fffcfffff000, k141, 0x40801008040201008100084002100044001059a2, k243 + 0x7ffffff7fffe0f0003bffff000]⟩
private def g0012 : PLift (Goal 0 0 1 2) := ⟨solve1 [[0x1800040300204008100084002100044001059a2], [k238 + 0x4020ffffffffffff7fffe0c00037ffff000], [0x280008050020400810008400210004400105ba2], [], [0x480010090020400810008400210004400105da2], [0x100801008100204008100084002100044001059a2], [0x8800201100204008100084002100044001059a2], [k238 + 0x40200ffc03fffff7fffe0c00037ffff000, 0x100880402100200408100084002100044001059a2, k238 + 0x80401ffc07fffff7fffe0c00037ffff200, k238 + 0x100803ffc0ffffff7fffe0c00037ffff400, 0x100a01008100201008100084002100044001059a2, k238 + 0x201007ffc1ffffff7fffe0c00037ffff000, k240 - 0x400000000000000000000000000, 0x100080402010200408100084002100044001059a2, k220, k233 - 0x80001f03ffc0ffff000, k220, k236 + 0x7ffffff7fffe0f0003bffff000, 0x8100204040101004100104004100804008061a3, 0x81002040801020041001040041008040100a1a3], [0x10800402100204008100084002100044001059a2], [k240], [k199 + 0xdfffffffffff7fffe0c000300001000], [k240], [0x40801008100204008100084002100044001059a2], [k115, k99, k115, k113, k139, k113, 0x5800960b001200048100084002100040041059a2, k98, k114, k98, k1, k79, k1, k79, k1, k108, k100, k357, k100, k358, k106, k108, k106, k108, k107, k108, k107, k108, k115, k99, k115, k113, k113, k98, k114, k98, k1, k79, k1, k79, k1, k203 + 0x1f00083bffeffffc0c0003f787c400, k203 + 0x5f00183bffdffffc0c0003f78fa800, k100 + 0x70000, k0, k100 + 0x70000, k0, k2, k0, k2, k0], [k84, k86 + 0x40000, k84, k85, 0x802020100012000481000840021000410010d9a2, k85, 0x8000a0100012000481000840021000400410d9a2, k86, k85 + 0x40000, k86, k79, k79, k79, k79, k79, k312 - 0xe3d00000000000000000000d4a000000000000000000000000000000000000000000000000, k84, k86 + 0x40000, k84, k85, k85, k86, k85 + 0x40000, k86, k79, k79, k79, k79, k79, k312, k312 - 0xf3000000000000000000000f30000000000000000000000000000000000000000000000000, k87 + 0x20000, k81, k87 + 0x20000, k81, k81, k81, k81, k81], [k13, 0x1108844220120004810008400204802044105922, k13, k139, k147, k73, 0x1200048100084002008040001059a2, k73, k1, k7, k1, k7, k1, k108, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, k13, k139 + 0x100003fffffffffff3ffff40000000, k13, k73, k73, k1, k7, k1, k7, k1, k206 + 0x200007ffffff0003cdfef3bfc803c0, k206 + 0x600017ffffef0003cdfef3bfcfe7c0, k51, k0, k51, k0, k2, k0, k2, k0]]⟩
private def g0013 : PLift (Goal 0 0 1 3) := ⟨solve1 [[k17, 0x108804220120004810008400204802044105922, k157, k257 - 0x16f95c02c09df1ed98035280006a50000000000002d900003caf4cb24c1a00001e60004f6e60, k154 + 0x82fe1f8f87c00078001e578403c0e57ff, k154 - 0x1f01e080783fff87ffe1c17bfc3f1a801, k155, k157, 0x1180046010200808100084002040020c0107922, 0x108804221120044810008400204802044105922, k154 + 0x823e1f8f87c00078001e578403c0e57ff, 0x2046001e9cc00213a023079801ed981749919e6003d39803cde6003cc79803d1d246f379803d1d3084, k158 - 0xfe80002007ffffffffff36fdfffffbf80, k155, k17, 0x1200048300204008100084002100041001059a2, k147, k154 + 0x13e1f8387c00078001efe8403c0e57ff, 0x1200048300201008100084002100041001059a2, k144 + 0xffffffffffff7fffdfffffffffff000, k155 + 0xc002000000080, k143, k159 + 0x1e1f8787c00078001efe8407c0e77ff, k147, 0x1200048240201008100084002100041001059a2, k143 + 0x800000000000000000000000000000, 0x14000502802020081000840021000420010d9a2, k143, k21, k30, k21, k154 + 0x82fe1f8f87c00078001e0e8403c0e57ff, k154 - 0x1f01e080783fff87ffe1f17bfc3f1a801, k20, k156, k20, k24, k29, 0x97d7750f3f3001e60f2bd8e03ea9cc0000799e600f379801e7e6003cc7980798f301e61e603d8f2a24, k29, k20, k145 + 0xffe03ff7fffffffffffffffffffc000, k21, k30, k21, k159 - 0x1e040783fff87ffe1f17df83f18881, k20, k159 - 0x4001e080783fff87ffe1e17bf83f1a801, k20, k24, k29, k29, k20, k147 + 0xff003fc000000000000000000000000, k28, k145 + 0xffe03ff7ffffffffff07fffffffc000, k28, k11], [0x4804000000410000001000024120000090004200000010800000008400000021000800002002000008008000004020000010000040008000100040000080100000200200894bdc26, 0x42000000108000000208000000220008006600320000200000020001000002000800068032000000008000000020000200000044003000100000000240000000200040002ffb27, 0xacfec0000acff6cfec15a0097518aab30c4901a7f6159fdb1751891f8816fa00c012ea3123f1002b962f6000000ae58bd8000015cb17b000000ae58bd8000000ae58bd8000000ae58bdab3fb000015a084fec0000568213fb0000acff6cfec000567f8b3fb000056800cfec0000568213fb000000ad0173fb00002b7057a600002b4263fb00002b4263fb000002b3fdb3fb00002b4a8ad1be857012a, 0x4804000200010000001000024120000090004200000010800000008400000021000800002002000008008000004020000010000040008200000040800000100000200200894bdc26, k109, k180, k109, 0x40088402201200048100084002010040401059a2, k110, 0x1e60000798003ea600000081180081180008119e6003d39803cde6003cc07983cfcc00f300003d1d3084, k110, 0x844040020114000000000000140a0000000004200000008400000008400000021000800002002000004008000004020000010080040020000000080000280100000000200890ff426, k108, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, 0x4004000402410003003000008120000010001100000008800000020400000041000800001002000008008000004020000010000020008000100040000080100000200200890b5c26, 0xee6b28001dce536d0c49a97b9b4137749ee352f7accd4db4314472651ebbd0280007823ff2800f047fe500007aef40a0001e0900059aca01dce536b2801dd11eaca03b9bb86b28077394daca0077394daca001dcda09aca07736826b28ee7a4a4d4a07736826b281ddc884082e908, k109, k109, 0x4001040240120008810008400200002040105f22, k110, 0xf224d4a01dce536d0c49a97b9b4137749ee352f7accd4db4314472651ebbd0280007823ff2800f047fe500007aef40a0001e0900059aca01dce536b2801dd11eaca03b9bb86b28077394daca0077394daca001ddc883bb52f7713283ad8e7a4a4d4a0777220eed4bddc884082e908, k110, 0x3d77a05000f047fe500003d77a050003d77a0500003d77a05001deb3265007735941dcd66deb3265001dcd651dcd66deb3268b9aca00000ee6b2800003b9aca00000ee6b29dcd68b9aca7735a2e6b2800003b9acbdcd65ee6b280007aef40bdcd65ee6b280007735980308989, 0x222c001f53000222c007a73001e603cc7a731e600007980001e603cc7980001e60f30798000f30a405, 0x204702381181e60f30000799e600f33cc01e6799e600f379801e7e6003d398007b66001ed98003d4ad224, k348, k102, k49, k49, k101, k102, k101, k102, k50, k50, k50, k102, k108, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, 0x8800000104000000090000000220002000100000010000800040002080004000800000002000000008000100020000400080000000200010000800040002000000080004a5c27, k263 + 0x797ff48cd00000003cc0000f20d003c8ad067d45419f515067d26e1a00, k105, k65, k359, k65, 0x222c001f53000222c001f53001e603cc1f531e600007980001e603cc007980001f530007980f30a405, k103, k105, k103, k105, k104, k105, k104, k105, k348], [k17, 0x12000000040002000120000000480028000040020000800080001000200001000800000402000008008000010020000010002000008008000020400000080080000204210a3b26, k17, k21, k30, k21, 0x208008a50020100810008400201004040105ba2, 0x2080080100200008100084002010040401059a2, k20, 0x108008204020040810008400201002040105922, k20, k24, k29, 0x3ea6000f6cc003f9af53079801ed981751299e6003d39803cde6003cc1e603cde600f31e603d1d6d44, k29, k20, 0x3db4e6105fc003cc00798f3099cd980798799e60079f9803cde6003cc7a733d57e00f300003d59f3e4, k278 - 0xf2fc3400000005b1f0d0797ffff49c0000000000000000000000000001e6003cb940, k278 - 0xf3000000000005b20000797ffff49c0000000000000000000000000001e6003cb940, k26, k9, k26, k10, 0x915d2c1e600003cc0beeb46003cde60000799e600f379800f4e6003d7ee967980001e600003d0679c4, k10, k9, k21, k30, k21, k166 - 0x20802fe00800038fffe4008cfc0304841, k20, k166 - 0x208030200800038fffe4008cfc0304841, k20, k24, k29, k29, k20, k13, k13, 0x88b3cc1e600003cc07981e61e601e60000799e600f379800f4e6003d399e67980001e600f33d0679c4, k23, k164 - 0x20000800008000200000000005000, k23, k13, k14, 0x88b3cc1e600003cc07a74e6003cde60000799e600f379800f4e6003d399e67980001e600f33d0679c4, k14, k13, k28, k28, k11], [], [], [0x2d916c879807983cc1e67981e61e601e67980799e600f379800f4e6003d398007b66001ed98003d0679c4], [], [k344, 0x40200000100800000100800000402000d0506800340002000101028000400020008000680020000a0008000080020000200000044028000040020000240280000200201010feb27, k347, k345, 0x1e689a745800f3001e9db3204600020460008119e600f379800f4e6003cc79807987981e61e603d0679c4, 0x1e688de0980000001e6000204600020460008119e600f379800f4e6003d3aec87981e61e600003d0679c4, 0x1e689a745801e6001eda73204600020460008119e600f379800f4e6003cc7980799e601e63cc03d15a9c4, k344 + 0xf30000000000000000000000000000000000000000000000000079879800000000000000000000, k346, 0x1e6915da580000001e6000204600020460008119e600f379800f4e6003d7ee967981e61e600003d0679c4, k344 - 0x3cc00003cc0000f2fffffffffffffffffffffffffffffffffffff869e600001e600007980000000, k344 + 0x1e600000000005b200007980000000000000000000000000000000000000000000000, 0x10200000001000000000800000000000000a000000000000004008000000400000002000000000000000200000020400000001200000000000000288000020000000100020000000000000802000000000000009000000000000004000800000000000020400000000000000208000000000000020080000000000000200800000400000000000200010000000000020000400000000010000010000000000008000400000000004000010000000000080000400000000000800010000000000008000000100000000080001000000000000400000800000000004000004000000002000440000000000010000020000000000100240000000000010000004000000000100040100807068fc1d31a2e, k354 + 0x40000030002000400ffe00040401fc03e3ffff003dffffe040bffffe03effffffffe3fffffffe00000000bfffffffeff407fffffd03ffffdff200001bf82000000017fe5600, k344 - 0x3cbe1a0f2fffffffa4dffff867ffffffffffffffffffff8680000001e5ffff8680000000, k344 - 0x3cc00003cbe1a0f2fffffffa4dffff867ffffffffffffffffffff869e600001e600007980000000, k177 - 0x7c001f0000000000000000000000000, k177 - 0x78401e0000040000000000000008000, k177, k177 - 0x70001c0000000000000000000000000, k177 - 0x6040180000040000000000000008000, k177, k177 - 0x4000100000000000000000000000000, k177], [k45, k180 + 0x220000000000000000003ffe043ffff80, k45, k180 + 0xa2000000000000000000f800100000000, k180 + 0x2000000000000000000f800004000000, k56, k180, k56, k56, k72, 0x1e7e5778cc003d39800002046000408c0008119e600f379801e7e6003db2bbaf9bea61e600003d4ad224, k72, k45, k183 - 0x1df10200007ffffffffff7fffc40004000, k45, k291, k45, k56, k56, k56, k72, k181 + 0x9ffd1dff8780008000203b82148105d7f, k72, k45, k187 + 0x20fe1f0f86000080001cff843f81057ff, 0x10000400100200008100084002100044001059a2, k51, k44, k51, k51, k67, k71, k67, k44], [0x20400410100404010100c040101009040040a1e3], [k45, 0x1000880220120004810008400204802044105922, k45, 0x2000880c201200048100084002100041001079a2, 0x20008800201200048100084002100040041059a2, k56, 0x20008800001200048100084002008040001059a2, k56, k56, k72, k72, k45, k70, k49, 0x1e702307980000f30008119e600001e6097e799e600f379800f4e6003d764007b66001e6f3003d0679c4, k49, 0x1000002000000000008000008000000000080002000000000040000008000000000200002000000000002000000200000000200001200000000002000088200000000100000020000001000000002000000000800001000000000004000000800000400000000400000000020000008000000240000000080000000004000000800000400000000000200010000000000020000400000000010000010000000000008000400000000004000010000000000080000400000000000800010000000000008000000100000000080010000000000000400000800000000004000004000000002000400000000000010000020000000000100400000000000010000004000000000100040100807068fc1d31a2e, k69, k70, k69, k70, k50, k50, k50, k70, k45, k299, k45, k56, k56, k56, k72, k189 + 0xbffe1dff8780008000203b841981079ff, k72, k45, 0x20008800201204008100084002001040041059a2, k189 - 0x1e1c0f87fff7fffe0027c007efa601, 0x1e702307981e60f307a0119e600f31e67980799e600f379800f4e6003d764007b66001e6f3003d15a9c4, 0x20400810002400090100d140100209104040a1e3, 0x20000800000204008100084002020040801059a2, 0x20400810002400090100d140100209108040a1e3, k192, k192, k192 + 0x4000100000000, 0x20000800000204008100084002000040001059a2, k51, k44, k51, k51, k67, k71, k67, k44], [0x20400810100404010100c040101009040040a1e3], [k83], [k3], [k83], [k3]]⟩
private def g0100 : PLift (Goal 0 1 0 0) := ⟨solve1 [[0x20682204089e0], [0x20c82204609e0], [0x20682204089e0], [], [0x20482204109e0], [0x100014000300844000900804000008800100001e3], [0x20482204109e0], [k323 + 0x3ea6003c4687980001e60000797fffff49bfffffffffffffffffffffffff868797ffff940, k342 + 0x1e5d2ad39786807961a001de68000000000000000000003cc0000f2ffffe386000000000, k335 + 0x1e5b44cc00000000000000000000000000000000000000788d001e233ffff95b00000000, k338 + 0x1e5d26f0d3528000d4a000352800000000000000000000779a001de67fffe56c00000000, k330 + 0x1e60000000000000000000000000000000000001e60000000000, k338 + 0x1e5d26f0deb68003ada00071e800000000000000000000779a001de67fffe93800000000, k330, k342 + 0x1e5d2acc1de6800779a001de68000000000000000000003cc0000f2ffffe386000000000, k259 + 0x38f3f10c468797e1a1e5f8687980000000000000000000000000000000000000000000000, k282 + 0x38f400001e2340000000000000000000000000000788d001e233ffffa4e00000000, 0x10230003ccf300f33d3981e61e60798003db31e6003d39800f4e6003d398007b66001e603cc3d433304, k290, 0x8000220000801100004000008800200001a3, k180 + 0x21ef007b90000800020007c0202fc801, 0x20008800220100801100104004008800204021a3, 0x8000220000801100004000008800200001a3, 0x40009000220200801100204008208800209049a3, 0x8000a000220400801100404010208800211089a3, k338 + 0x1e5d26f1c286803ca1a00f286800000000000000000000779a001de68000d4a000000000, k313 + 0x4457c34f2ff0d0b641eda730d4995af8a4c00ef70bffc37cbff877210d57c57b119cad7feeeb501, k330 - 0x3cc0000f2ffffe19ffffffffffffffffffffffffffffffffffffe1a0000000000, k317 - 0xef34003bcd000ef340000000000000000001de76f3b79dbcede76f3b79a00], [0x20c82204209e0], [0x20c0a204709e0, 0x20c62204609e0, 0x20c0a204709e0, 0x20c12204609e0, 0x100014000208900102100984002020860400815e3, 0x20c12204609e0, k313 + 0x4457c34f2ff0d079f7d6c01f34986f915b000fe63fffc33ffffc345b5cde600f119e19ffeeea9c1, 0x20c22204609e0, 0x20c62204609e0, 0x20c22204609e0, 0x140004209020005010008400200802240109922, k108, 0x79bcc01f530003cfcc001e60000798001f531e6003d39800f4e6003cc00007983cc1e804603d433304, k131, k317 + 0xb63ff68997ffe93b15ba4cd7d656b1c30000ef3404262d00038d96ed8f95ad26e3852b5954160, k64, k108, k64, k8, k88, k108, k88, k8, 0x20c42204609e0, 0x10001400028090100210091c002020d80408041e3, 0x20c42204609e0, 0x80000000600000008800000012000000011000004004000080010004000040000100800000402000100008000000120000010000804000010000800020040000020020001482a3b27], [0x20c82204209e0], [k259 + 0x38f3f10cc0000000000000000000000000000000000000000000000000000000000000000, k99, k108, k99, k147 + 0x2f000bc000080001f207c07bf7cc01, k147 + 0x6f001bbffff80001f207c07bffb001, k102, k108, k102, k108, k105, k108, k105, k108, k282 + 0x38f400001e234007961a000000000000000000000788d001e233ffffa4e00000000, k131 + 0x100004000000000000000000000000, 0x10404002080400410100084002010040401099a2, k131 + 0x200008000000000000000000000000, k165 - 0x7c301f0bffff0fffc46000180f85c00, k165 - 0x78301e0c00000fffc46000180f07800, 0x10404002010400410100084002010040401099a2, k131, 0x20404002020400810100084002020040801099a2, k131, k165 - 0x4030100c000007ffc46000180402000, 0x4002080402010100084002000040001099a2, k165 - 0x30000c000007ffc4600017fbfe000, 0x10230003ccf300f33d3981e61e607987980f31e6003d39800f4e6003d398007b66001e603cc3d433304, k290 + 0x788d000000000000000000000000000000000000000000000000, 0x7a73001e6f3007983d3981e61e607987980f31e6003d39800f4e6003d398007b66001e61e603d433304, k111, k108, k111, 0x7a73001e6f325f803cc03ea6000fa98003db31e6003d39800f4e6003d398007b66001e61e603d433304, 0x7a73001e6f325f803cc0f4e6003d398007a731e6003d39800f4e6003d398007b66001e61e603d433304, k102, k108, k102, k108, k105, k108, k105, k108, k61 - 0x20000, k70, k61 - 0x20000, k63, k70, k63, k63, k66, k70, k66, k63, 0x40a204009e0, k108, 0x40a204009e0, k63, k108, k63, k4, k5, k5, k5, k4, 0x3ccf300f300f33cc03d3981e61e607987980f31e6003d39800f4e6003d398007b66001e6f3003d433304, 0x3cc0012fc000f6cc0016c801e7e601e679801e7e600016c83cc1e601e603cfcc00f3f3003cc97e4c1a85, 0x1040a204409e0, k90, 0x1040a204409e0, k87, k90, k87, k78, k78, k90, k78, k78, 0x42001400050100084002000040001099a2, k108, 0x82002400090100084002000040001099a2, 0x8000a00020440010410040c0102208008140a1a3, 0x8000a0002084002041000040102208008140a1a3, k63, k108, k63, k4, k78, k108, k78, k4], [0x20482204409e0], [0x100014000300c04008100814000280c01008041e3], [0x20482204409e0], [k108, 0x43ad1aeab50002d1e135abe8f8e702d1e135abe8f8e8691dada061ce02d1e1795903e39c0c128bcd339f0005a3d8cd4e006b7c74347847c743478fc3f7fc73800b478fc3f7fc8a0f08fe8ac23e39ed1e1d39527cd903a8603c9e11f1d94784930289260511f1ceb478530ebc7c738b47874e549f1ceb478530ebc7c738168f3616f8f1ce2d1e1d39527c7385a3c5101adf1ce05a3c23e39c0000002d4b3003bfce02d1e11f1ce0000002d1e14c3af1f1cf68f08f8e7b47874e549f1ce000000b4784a99191f1d3a41ca7a9063160b0a2c, k70, k108, k70, k108, k90, k108, k90, k108, 0x80000200200010000800000402000009000008100000100400000081000000202000800000402000008008000004020000010080000010200000040800000100002000201090c5c26, k355 + 0x80000000000000000a000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000, k355 - 0x3fc0000003fc000001fc0000001fc0000000000000000000000000000000000000003fc0000003fc000003fc0000003fc00000000000000, k317 - 0x1de6800779a001de6800000000000000000000000000000000000000000000000, k102, 0x40df92cfec0159fdd67f600002becb98fec0056851e75600002ea0a9c0000015a699f382b3fb0567f6002b3fdb3fb0002b3fb0567f6000acff6cfec000acfec567f6000acfeeb3fb2b3fb000159fe2cfec00015a0033fb000159fe2cfec0000568213fb000056800cfec0000567f6000000000572c5ec0ad0173fb000000000567f6ad098ff6cfec00000000567f960f9c002b467cd93cf8517aa, 0x3cc0f30f30f303cc0f31f5300003cc001f531e600044580001e60003ea60000798f301e60f307a2405, 0x80200001010000000808400002009000080100001000400000801000002002000800000402000008008000004020000010080000010200000040800000100022000201090c5c26, k63, k102, k63, k63, k87, k102, k87, k63, k143 + 0x2000200007ffffffffff0000000004000, k108, k164 + 0x1fffffffffffff7fffdfffffff7fff000, 0x100000400400008001000010004000010080080001000200002004000002002000800000012000100008000080020000000410004000040000020100040000400020001012a3b27, k70, k108, k70, k108, k90, k108, k90, k108, k102, 0x40df8d67f60159fdd67f600002b9634c7f60056851e75600002b962f60000015a131fd802b3fb567f60159fdab3fb00002b3fb567f600567f6acfec0002b3fb567f600159fdab3fb2b3fb000159fe2cfec00015a0033fb000159fe2cfec00015a0033fb000056800cfec0000567f6000000000572c5ec15a0033fb0000000005680cf9eb1fe2cfec00000000567fb67f60002b472c96c7e454daa, k63, k102, k63, k63, k87, k102, k87, k63, k108, 0x80200001010000000800400002009000040100020000400080001000001202000800000402000008008000004020000010080000010200000040800000100012000201090c5c26, k63, k108, k63, k4, k78, k108, k78, k4, k355, k317 + 0x797ffff0d0000000000000000b64000000000000000000000000000000, k356, k317]]⟩
private def g0101 : PLift (Goal 0 1 0 1) := ⟨solve0 []⟩
private def g0102 : PLift (Goal 0 1 0 2) := ⟨solve0 [0x2020a204809e0, k234 - 0x1dffebf000fdff900003f1f83c8010a7bf, 0x2020a204809e0, 0x20412204809e0, k234 - 0x1dff8bbff4f7ff900003f1f83c8010a7bf, 0x20412204809e0, k332, 0x20822204809e0, 0x20002204809e0, 0x20822204809e0, k259 + 0x38f4000f2ffffffffffff8687980000000000000000000000000000000007978680000000, 0x1f53000798f307a76d3981e61e60798007a731e6003d39800f4e6003cc0079f9801e7e60079bd433304, k96, k290 + 0x5c12ffffffffffffffffffffffffffffffffffffffff869e5fe1a797fff1c300000000, k58, k58, k94, k95, k94, k96, k95, k95, k95, k96, k282 + 0xf4a9400001e2340000000000000000000000000000788d001e234007906800000000, 0x1044001001400050100084002001040041099a2, k123, 0x2044001002400090100084002002040081099a2, k122, k121, k121 + 0x2000080000000, k121, k124, 0x10230003ccf301026d3981e61e60798003db31e6003d39800f4e6003d398007b66001ed98003d433304, k290 + 0xf300000000000000000000000000000000000000000000000000000788d000000000, k59, k0, k59, k0, k76, k0, k76, k0, 0x20042204809e0, k234 - 0x1df807ff047fff780001f1f23c7f9057bf, 0x20042204809e0, 0x1e60079f9803cde6003cde60f307992fc1e60f31e6102379803cde600f37980f31e612fc7980f30980de5]⟩
private def g0103 : PLift (Goal 0 1 0 3) := ⟨solve0 [k32, 0x2400048100814000300804000100804000001e3, k32, k39, 0x8400108100844000900804000100804000001e3, k39, k323 + 0x3cc031a77687980001e60000797fffff49bfffffffffffffffffffffffffffffffffff940, k342 + 0x77d6c7978681e5e1a001de68000000000000000000003cc0000f300005b20000000000, k335 + 0x427200000000000000000000000000000000000000788d001e234007906800000000, k338 + 0xd86b0d3528000d4a000352800000000000000000000779a001de6800779a000000000, k323 + 0x798f300000001e600001e5ffffffff49bfffffffffffffffffffffffffffffffffff940, k338 + 0x1cb6b0deb68003ada00071e800000000000000000000779a001de6800779a000000000, k327, k342 + 0x77d6c01de6800779a001de68000000000000000000003cc0000f300005b20000000000, 0x2d90f3079800003cc0003cc1e603cc7980f30f31e600f379800f4e6003d398007b66001ed98003d4339c4, k323, k323 + 0x798f2fc340000f300001e5ffffffff49bfffffffffffffffffffffffffffffffffff940, k323, k60, k112, 0x2040040800211804210091c002100814000201e3, k112, k92, k187 + 0x2010080000080001d00003f8081400, k92, k187 + 0x6030180000000001d00003f8100800, k75, k0, k75, k0, k2, k0, k2, k0, k60, k31, k91, k31, k37, 0x80002000001400050100084002100042001099a2, k37, 0x1040053001400050100084002100040041099a2, k57, k111, k57, k1, k74, k1, k74, k1, k96, k58, k58, k94, k95, k94, k96, k95, k95, k95, k96, k31, k91, k31, k37, k37, k57, k111, k57, k1, k74, k1, k74, k1, k307, k306, k297, k297 + 0x3cb2b60f300000f22b60f30000, k298, k59, k0, k59, k0, k2, k0, k2, k0, k77, k3, k77, k3]⟩
set_option maxHeartbeats 0 in
private def g0110 : PLift (Goal 0 1 1 0) := ⟨solve1 [[k227 + 0xff003fbffffffffffff0fffc4000000], [0x10008c02000120005010008400208802044109922, k230 - 0x1f80fffc3fffffffffff9000000000000, 0x1e612fe5f800097e0f3000204600081180010231e6003d39800f4e6003ce148379f9801e61e603d473bc4, k323 + 0x20460f2f86bb53800f300003cbffffff49bffffffffffff86bcba3737fff886600000d800, k342 + 0x1e5e1a07978681e5e1a01e5867ffffffffffffffffffffe19ffff867fffe386000000000, k323 + 0x3ea60f2f86bb53803cc0000797ffffff49bffffffffffff86f97a3737fff8865fffffe500, k331 - 0xf3000000000000000000000000000000000798003e2c7ffffe1a000000a20, k230 - 0x1ff0fffc3fffffffffff9000000000000, 0x80000000a0000000280000000a00000002008000010100000040200400000200000480000002200010000800000012000000080000c000000100008000240000000200010000a3b27, 0xc1c0400020001000080800000300000400200001000800002001000004002000800000402000001008000004020000010031908020004000080100000100020000203190e6426, 0xa05004200204008101000840020a00404010b9a2, 0x44183000100004000200800000500000400200001000800002001000004002000800000402000001008000004020000010031c200200040000801000001000200002031d2e6426, 0x201040200204008101000840020a00404010b9a2, 0x84184000200010000800800002100000400200001000800002001000004002000800000402000001008000004020000010031880020004000080100000100020000203198e6426, 0x4041b0001000040002000800004100000400200001000800002001000004002000800000402000001008000004020000010031a000200040000801000001000200002031b0e6426, 0x101804200204008101000840020b00404010b9a2, 0x805028200204008101000840020a00404010b9a2, k196 + 0x7ffffc0000000, k196 + 0x7ffffc0000000, 0x4001100044120104030001c000601800040201a3, 0x805020200204008101000840020a00404010b9a2, 0x8001200048140204030001c000601800040201a3, 0x108806021120045010008400208802044109922, k219, 0x8cdaec1e60f304bf09ad9460856518001f531e6003d39800f4e6003ce157679f9801e61e603d477884, k133 + 0x8000040000000, 0x10237983cc1e6102307981e61e60798003db31e6003d39800f4e6003ce082c79f9801e61e603d442604, 0x3db4e60f307981f5307981e61e6079800f3f31e6003d39800f4e6003ce139079f9801e61e603d46ff04, k185 + 0x7000000000000, k117 - 0x1c0000000, k195 + 0x9000000000000, 0x2000020001010008400208002040109922, k215 - 0x1c0000000, 0x4680704789ad21caab46baad40000b478530ebc7c74e8f08f8fd8f08f92aad1aeab500003376a985d3fab8e43ad1aeab5000b4a565d929ce0168f0e9ca93e39c0b47deb897639c168fbd712ed3e92f28173cf63c73802d1f7ae25e5982f280d5e625260511f1ce05a3cd85be3c738168f3616f8f1ce168f14406b7c73ad1e14c3af1f1ce05a3cd85be3c7385a3c5101adf1ce05a3ceef68e80bf6263847d27f847c74e8f3616f8f1ce16923544b102fd898e124c0a23e39ed1e777576600f85a3c24c53259b90ba41ca912181d767b3cc, k152, 0x2010080440009000300014000201800040201a3, 0x80200000000000001008501d2000000004020000000000008000040142000000080001005080000000200800000000000010021407080000000100800000000200a10002000000000010000200000000200a1000040000000004000004000000000080000800000010a03840008000000400040000100000010a03840001000000400000000000400010000000000008000400000000000200010000000000400000400000000004000010000000000010000400000000000800010000000000008000000800000000020010a038400000020000000400000000040002000000000004004680e100000008000002000000000080004a0000000000100000050000000001000601a18061c087f585a2e, 0x102100001010000001021080004100000200080010800800002000800200002000800001002000001008000010020000010040000008008000080420000080080000204210b6326, 0x2010040440009000300014000201800040201a3, k181 + 0x3c1e0effa000100005fcffff4020000, k152, k189 + 0x3c1e0effa000100005fcffff4020000, 0x40011000440201000300014000601800040201a3, k152, 0x80012000440401000300014000601800040201a3, k342 + 0x1e5e1a03cb8680f2e1a01e5867ffffffffffffffffffffe19ffff867fffe386000000000, 0x20100000030000000201010000300000200080000800800002000800200002000800001002000001008000010020000010040000008008000080420000080080000204210b6326, k153, 0x10002000050000000400000000500000000080000000200010002000200002000800001002000001008000010020000010000000008008000020100000200080000201210b2726, 0x201008048000a000300014000201800040201a3, 0x201004048000a000300014000201800040201a3, k181 + 0x7c3e1effa000100005fcffff4020000, 0x1004048000a000300014000201800040201a3, k189 + 0x7c3e1effa000100005fcffff4020000, 0x40011000480202000300014000601800040201a3, k153, 0x80012000480402000300014000601800040201a3], [k227 + 0x2ff003fbffffffffffff0fffc8000000], [], [], [k260, k318 - 0x3cc1de58cfffffffe19ffff867f8680000b6400000000003c4e17ffe2197e91d6bfffc34540, k280 + 0x5b2000000000000000000000000000001e586801e41a00000000, k318 - 0x3cbffff0cfffffffe19ffff867f8680000b6400000000003c4e17ffe2197e91d6bfffc34540, 0x10230003cc1e6102307981e61e607987980f31e6003d39800f4e6003d398007b66001e7e6003d442604, k290 - 0x797ff10cbffffffffffff8772fffffffffffffffffffffffffffffffffffe292ffffc3400, 0x7a73001e60f307a7307981e61e607987980f31e6003d39800f4e6003d398007b66001e7e6003d433304, 0x1f530007983ea7f53000097e00025f800088b1e6003d39800f4e6003d398007b66001e7e6003d433304, k181 - 0x30180c000000000000000000000000, k290 - 0x77980b0d3961a01e5868000e3cffffffffffffffffffffffffffffffffffe292ffffc3400, 0x7a73001e60f4eda730003ea6000fa98003db31e6003d39800f4e6003d398007b66001e7e6003d433304, k181, 0x7a73001e60f4eda73000f4e6003d398007a731e6003d39800f4e6003d398007b66001e7e6003d433304, k182 - 0x80000000000400010000000, k181 - 0x402010000000000000000000000000, k181 + 0x1c0e070000010000400000000402000, k181, 0x798f301e60f30798f3000097e00025f800088b1e6003d39800f4e6003d398007b66001e7e6003d433304, k189 - 0x30180c000000000000000000000000, k189, k189 + 0x402010000000000000000000000000, k189 - 0x402010000000000000000000000000, k189 + 0x1c0e070000010000400000000402000, k250, k189 - 0x402000000000000000000000000000], [], [k323 + 0x5b20f2f8687980001e60000797fffff49bfffffffffffffffffffffffff868797ffff940, k338 + 0x1e5e162c6786807961a001de6800000000000000000000779a001de68000000000000000, k259 - 0x5b1ffffffffffffffffffffffffffffffffffffe1a7980000000, k152 - 0x3bfc8eff2000100001f8fffe4020000, k281, 0x2010080404040101100004000008800200001a3, 0x10230003cc1e6102307981e61e607981e60f31e6003d39800f4e6003d398007b66001e7e6003d442604, k290 - 0x797ff10cbffffffffffffe292fffffffffffffffffffffffffffffffffffe292ffffc3400, 0x10000404000101100004000008800200001a3, k181 + 0x80000000000400010000000, k189 + 0x80000000000400010000000, k331, k338 + 0x1e5e1624ede6800779a001de6800000000000000000000779a001de68000000000000000, k259 - 0x7978681e5e1a07978680000000000000000000000000000000000000000000000, 0x10000420000801100004000008800200001a3, k181 + 0x1c0e070080010000400400010402000, 0x1e6f3007980000f3f300001e600007980798f31e6003d39800f4e6003d398007b66001e679803d433304, k189 + 0x1c0e070080010000400400010402000, k259 - 0x6a50001a940006a4fffffffffffffffffffffffffffffffffffff0d7980000000, k340 - 0x3cb2b5fffcad7fff2b6000000000000000000000000000000000006a50000000000, k278 + 0x797ffff95afffe56c0000f3000000000000000000000000000001e600000f11a000408c0, 0x10230003cc1e6102300f31e603cc7980f30f31e6003d39800f4e6003d398007b66001e6f3003d442604, k342 + 0x7961a00f286803ca1a00f2868000000000000000000003cc0000f2fffff0d0000000000, k290 - 0xb63ff10d2a50001a93ffff1c2ffffffffffffffffffffffffffffffffffff1c3000000000, 0x7a73001e60f307a7300f31e603cc7980f30f31e6003d39800f4e6003d398007b66001e6f3003d433304, k354 + 0x1ffffffffffffffffe000000001c00000000fffe0001e001c0001dfffffffffffeffffffffd00000000bfffffffeffbfffffffd1fffffe07000001bfa0000000017ff4e00, k249, k312 + 0xb6395b16c656c5b20000797ffffffffffffffffffffffffffffffff95affffc34000, k259 - 0x3cc0000f300005b1ffffffffffffffffffffffffffffffffffffe1a7980000000, k152 - 0x37fc8dff2000100001f8fffe4020000, k280 - 0x3cc0000f2ffffffffffffffffffffffffffffffffffffe1a797fe1be600000000, 0x2010080408040201100004000008800200001a3, 0x10230003cc1e6102303cc1e60f307981e60f31e6003d39800f4e6003d398007b66001e7e6003d442604, k290 - 0x797ff10cfcc0000f2ffffe292fffffffffffffffffffffffffffffffffffe292ffffc3400, 0x10000400000201100004000008800200001a3, k182, k189 - 0x401feff7ffffffffffbffff0000000], [k227, 0x10048403208020241010008400201002040109922, 0x10001402040120009010008400201002040109f22, 0x10002402080420011010008400201002040109d22, k237 + 0xfe001f7fffff7fffdf8ffffbffff000, k229 + 0x1001e0017fffff7fffe007fe01fffef80, k225 + 0xffffffffffff7fffe0100003ffff000, k231, k224, k235 - 0x80001ff3fffcffff000, k151 + 0xeffffffffffffffe00f0003c000000, 0x8048243209020241010008400201002040109922, 0x10180a06102000d010008400201002040109f22, k133 + 0x1000040000000, 0x402012010040011010008400201004040109da2, 0x8040220100400210100084002010040401099a2, k185, k116 + 0x1000040000000, k195, 0x2000020001010008400201002040109922, k215 - 0x70001c0000000, k237 + 0x1003de01f7fffff7fffdf8ffdfbfffef80], [0x40e64a49ff602b3fb0159fd802b3fb0567f601037e20000000c2a55a49ff601037e203777cb1d8eac00002b405cfec2b4d349eceac0000ad0019fd8376a468173fb000360f9eb3fb2b3fb000015a084fec00015a0033fb000015a084fec0000568213fb000056800cfec00005682d77cb12bf6cff167f60000ad2a0d3493ff6cfec0002b3fc5a09a9e980002b4a834d24ffb2b4a8b7f8792fbf2a, 0x420000400410100084002080040001099a2, 0x3cc3cc1e6f3004bf001e6f307b6d9801e6f31e6003d39800f4e6003cc1e603d39801e620463d4328e4, k133 + 0x40000000000008000000000000, k183 + 0x8000000000000000001000000000000, k213, 0x205008200a04004101000840020a00428010b9a2, k183 + 0x8000000000000000001000000000000, 0x4001100040120004210008c002410800402211a3, k213, 0x8001200040140004210008c002410800402211a3, k354 + 0x1ffff000000000000000000000bc0000001f00040007e000c0003e000000000000000000003ffffffffffffffffeffbffffffff0000003ff000000bf80000000000002300, k317 - 0x797ffff2ae7364779cd91de7363ffff10cbffc432fff10e694ef39b23bcec7aef399b380, k151 - 0x1f0dffc40000000001f80fdfffffff80, 0x420010400410100084002080040001099a2, 0x24100a001040041010008400208004208109ba2, 0x4020010400410100084002080040001099a2, k183, k209, 0x20180820010400410100084002080040c010b9a2, k183, k209, k223, k151 - 0x1e0dff840000000001f80fdfffffff80, 0x420020400810100084002080040001099a2, 0x24100a002040081010008400208004208109ba2, 0x4020020400810100084002080040001099a2, 0x10180420020400810100084002080040c010b9a2, k211, k196 + 0x6000000000000, k196 + 0x6000000000000, k211, 0x420000400010100084002000040001099a2, k133, k183, k116, k195 + 0x7000040000000, k116, 0x80002020080402010100084002000040001099a2, k223 + 0x8000200000000000000000000000000], [k227 + 0x40000000, k237 + 0x7e00037fffff7fffdf9fffffffff000, k227 + 0x20000004000000000000000040000000, k223 - 0x1fbffffffffffffff001f80000080, 0x10002402080420011010008400201002080109d22, 0x10002402100420021010008400201002080109d22, k231 + 0x40000000, k223 + 0x2000080000000, k230 + 0x200f0007c000000000000000040000000, 0x11000600204000501000840020200408010b9a2, 0x80400420080402010100084002020040801099a2, 0x21000a00204000901000840020200408010b9a2, k133 + 0x2000080000000, k185 + 0x40000000, k116 + 0x2000080000000, 0x20000820000400810100084002020040801099a2, 0x2000020001010008400201002080109922, k215 - 0x6000180000000, 0x104007300820661010008400201002080109922, 0x4040243008020601010008400201002080109922, 0x10200b380420671010008400201002080109d22, 0x408013201020641010008400201002080109922, k323 + 0x798f300000000000000797ffffffff49bffffffffffff8e17ffe385fff8a4bffffff940, 0x408023201020641010008400201002080109922, k188 + 0x2007e1f5f8e000080001c0f8207810977f, 0x20400820080406010100084002020040801099a2, 0x4000202000020401010008400201002080109922, k237 + 0x7e001f7fffff7fffdf9fffffffff000, 0x11000600204048101000840020200408010b9a2, k153 - 0x800000000000000000004000000, 0x10800a6010204c1010008400201002080109922, k178, k213 + 0x5bffffffffffff9fffe80000000], [k259, 0x420001400050100084002000040001099a2, k219, 0x420002400090100084002000040001099a2, k152 - 0x3bf08efc1fff0fffc1e0fff83f9dc00, k152 - 0x37f08dfc20000fffc1e0fff83f1f800, k219 - 0x1008000200000000000008000000000000, 0x420000400010100084002000040001099a2, 0xa05004200204008101000840020200428010b9a2, k219, 0x7981e6000000007a7300f31e603cc7980f30f31e6003d39800f4e6003cc1e607987981e7e6003d433304, 0x8040243004020201010008400208002240109922, 0x10180a06012000501000840020030200c109f22, 0x10180a00012000901000840020000200c109f22, 0x10980a20102004101000840020100204c109f22, 0x20000a0000400010100084002000040081099a2, 0x21000a00204008101000840020200400810b9a2, 0x10180a06032000d01000840020030200c109f22, 0x10180a04402010101000840020020200c109f22, 0x10180a06402020101000840020010200c109f22, k133 + 0x100004000000000000000000000000, 0x10084020080400410100084002010040401099a2, k133 + 0x200008000000000000000000000000, 0x2010080404100104100104004020800800825a3, 0x2010080408100204100004004020800801009a3, 0x10084020010400410100084002010040401099a2, k133, 0x201040200204008101000840020200408010b9a2, k133, 0x4020080402010100084002000040001099a2, k180 + 0x20200000008000000000007fe040003f80, 0x1048043208020241010008400209002040109922, k181 + 0x1fbfd1dff8f800080001ffb82030109d7f, 0x7a73001e601e67a730003ea6000fa98003db31e6003d39800f4e6003d398007b66001e61e603d442604, 0x10000404000104100004000020800800001a3, 0x7a73001e603cc7a73000f4e6003d398007a731e6003d39800f4e6003d398007b66001e61e603d433304, 0x10000408000204100004000020800800001a3, k185, 0x10000420000400010100084002000040401099a2, 0x101004200204008101000840020200404010b9a2, k185, k188 + 0x2003e1f1f8e000080001c0f8203810977f, k219 - 0x11fffe01ffffffffffffffffdfffffff80, 0x7a73001e6020470230003ea6000fa98003db31e6003d39800f4e6003d398007b66001e61e603d442604, 0x7a73001e603ea7f53000f4e6003d398007a731e6003d39800f4e6003d398007b66001e61e603d433304, 0x80482420010400410100084002010042001099a2, k116, 0x805028200204008101000840020200420010b9a2, k116, 0x20080402010100084002000040001099a2, 0x10008820201200050100084002030020c0109922, 0x20480820080400410100084002030040801099a2, 0x10018820001200090100084002000020c0109f22, 0x1e6f30079801e6f3f30003ea6000fa98003db31e6003d39800f4e6003d398007b66001e679803d442604, 0x1e6f3007980798f3f3000f4e6003d398007a731e6003d39800f4e6003d398007b66001e679803d46ff04, 0x10080822010200410100084002010020c0109922, 0x20000820000400010100084002000040801099a2, k196, 0x20000820000400810100084002000040801099a2, 0x222c00088b0001f5301e6f300000f301e7e6000079800097e000003cc1e60f3f3003cc000002a85, 0x20400820080402010100084002020040801099a2, 0x12000480002004100014000020800804021a3, 0x2000120005010008400200002000109922, k219, 0x2000120009010008400200002000109922, k185, k116, k196, 0x2000020001010008400200002000109922, 0x2004020101010008400200002000109922, 0x2004020201010008400200002000109922, k209 - 0xf0003c000000000000000000000000, 0x80482020090400410100084002090042001099a2, k209 - 0xe00038000000000008000000000000, 0x80482020010400410100084002010042001099a2, k215, 0x805020200204008101000840020200420010b9a2, k215, k209 + 0x30000c0000000000000000000000000, k215, 0x408c000f4e600222c0000f307981e603cde600044580011160003d39bcc01e6f3003cc3cc1e9505], [k151 + 0xff003fbfffffffffe03f000fc000000, 0x100080420100404010100084002040041001099a2, 0x10100a050020401010008400204002100109f22, 0x402012090020401010008400204002100109d22, 0x100402020100404010100084002040041001099a2, 0x404022110020401010008400204002100109922, 0x100008060001400050100084002040041001099a2, 0x100080420100400410100084002040041001099a2, 0x1000100a000240009010008400204004100109ba2, 0x10002012000440011010008400204004100109da2, 0x100402020100402010100084002040041001099a2, 0x100040220008400210100084002040041001099a2, k220 + 0x20100200007ffffffffff3fffd00004000, 0x100080420010400410100084002040041001099a2, k220 + 0x20000200007ffffffffff3fffd00004000, k233 + 0x1c000200007ffff7fffe03c000f0005000, 0x100402020080402010100084002040041001099a2, k185 + 0xf0003c00000000000030000c0000000, k220 + 0x20100204007ffffffffff3fffd00004000, k196 + 0xe000380000000000002000080000000, k189 - 0x30180c0600000000002ffc10000000, k189 + 0x3f0000000, k189 + 0x4020100800000000004003f0000000, k185 + 0x30000c0000000, k116 + 0x4000100000000, k196 + 0x2000080000000, 0x2000020001010008400204002100109922, 0x2004020101010008400204002100109922, 0x2004020201010008400204002100109922, 0x4040203010020401010008400204002100109922], [], [k151 + 0xff003fbfffffffffe03f001fc000000, 0x442210020401010008400204002200109922, 0x10080a050020401010008400204002200109922, 0x402010020401010008400204002200109922, 0x402012090020401010008400204002200109d22, 0x402022110020401010008400204002200109d22, k185 + 0xf0003c00000000000030001c0000000, 0x804422100120005010008400204002200109922, k213, 0x402432180120009010008400204002200109d22, 0x1008442200420011010008400204002200109922, k181, 0x1008442200420021010008400204002200109922, k182, k218 - 0x30001bffffffffffffcfffe40000000, k117, k211, k117, k135, 0x1008082410020401010008400204002200109922, k209 + 0xfff0dffc3fffffffffffbffdfffffff80, k183 + 0x1c0000000, k209 - 0xe00038000000000000000000000000, k189, k189 + 0x402010080000000000400010000000, k185 + 0x30001c0000000, k117, 0x10080c2601020081010008400204002200109922, 0x2000020001010008400204002200109922, 0x2004020101010008400204002200109922, 0x2004020201010008400204002200109922, k209 + 0xf0003c0000000000000000000000000], []]⟩
private def g0111 : PLift (Goal 0 1 1 1) := ⟨solve0 []⟩
private def g0112 : PLift (Goal 0 1 1 2) := ⟨solve1 [[k227 - 0xf0003c000000, k230 + 0x7000000000000, 0x10001402040120005010008400200102008109f22, 0x10002402080120005010008400200402010109d22, k237 - 0x1000040000080001f7fffe80001000, k229 + 0xffedfffbfffff7fffdffbfdfffffef80, k227 - 0x1ffdfffffffffffffff0ffe03bffff80, k230, k223 + 0x100004000000000000800000000000, k234 - 0x80001fffffffffff000, k13, k99, k13, k121 + 0x100004000000000000000000000000, k34, k34, 0x840a204209e0, k34, 0x840a204209e0, k1, k79, k1, k79, k1, k25, k98 + 0x20000, k25, k36, k36, k61, 0x14a0a204409e0, k61, k79, k79, k79, k79, k7, k33, k99, k33, k40, k40, k62, k114, k62, k1, k79, k1, k79, k1, k237 + 0xfffedfffbfffff7fffdfbffe17fffef80, k12, k12, k55, k55, k1, k79, k1, k79, k1], [k338 + 0x1e5e162c678681e5e1a001de6800000000000000000000779a001de6800779a000000000], [k227 + 0x3ffffffffffff0fffc4000000, k237 + 0x11ffedfffffffff7fffdffffe1bfffef80, k227 + 0x20000003ffffffffffff0fffc8000000, 0x10002402080120009010008400200402010109d22, 0x10002402100120009010008400200402020109d22, k230 + 0x4000000000000000000000000, 0x10002402180120009010008400200402430109d22, k230 + 0x200000004000000000000000040000000, k223 + 0xe0007ffffffffffffffe3ffffff80, k25, k98 + 0x20000, k25, k36, k36, k61, 0x14a0a204409e0, k61, k79, k79, k79, k79, k7, k33, k99, k33, k40, k323 + 0x798f2f869e600007980000f2ffffff49bffffffffffffffffffe19ffffffffffffff940, k40, k337, k62, k114, k62, k1, k79, k1, k79, k1, k237 - 0x80001fffffe80001000, k12, 0x1e9db307a730079fa74e60204600081180010231e6003d39800f4e6003d3980079803cded98f33d473bc4, k12, k329, k55, k55, k1, k79, k1, k79, k1], [], [], [k259 - 0xf2f0d000000000005b1ffffffffffffffffffffffffffffffffffff8687980000000, 0x1f530007983cc7980fa981e61e607981e60f31e6003d39800f4e6003cc0079f9801e7e60079bd433304, k160 + 0x800000000000000100004000000, k290 - 0x797a4e1e5ffffffffffffe29300000000000000000000007961a01e5868000e3cfffc3400, k161, k162, k161, k160 + 0x4000000000000000800020000000, k160, k162 + 0xe000000010000401c00070082400, k160, k160 + 0x20000000010000404000100086400, k162, k160 + 0x4000000001000040800020008a400, k280 - 0xf2c33fffffffffffffffffffffffffffffffffffffffffffe1a797f869e600000000, k259 + 0x1e5d270f2fffffffffffa4dfffffffffffffffffffffff868797e1a1e600000000000000, k167 + 0x800000000000000100004000000, k280 + 0x1e5b413cbfffffffffffffffffffffffffffffffffffff869e5fffffffffff0d00000000, k167 + 0x2000000000000000400010000000, k167 + 0x4000000000000000800020000000, k167, k167 + 0x10000000010000402000080082400, k167 + 0x20000000010000404000100086400, k167 + 0x10000000, k167 + 0x4000000001000040800020008a400, 0x10230003cc1e60f3081181e61e607981e60f31e6003d39800f4e6003d398007b66001ed98003d442604, k290 - 0x7980001e5ffffffffffffe292fffffffffffffffffffffffffffffffffff8772ffffc3400, k137 + 0x200008040000000010000400000000, 0x10100404004020100900004000100804000001a3, k192 - 0x1c1e3f07800080001f3f83d001077ff, k137 + 0x200008040000000010000400000000, k203 + 0x20000803ffeffffc0c0003f7880400, k206 + 0x230007c7ffff0003cdfef3bfc883c0], [], [k332], [k231 + 0xf0003c0000000], [k224 + 0xf0003c0000000], [k230 + 0x200f0007c00000000000f0003c0000000], [k13, k154 - 0x1df1e080303fff87ffe1817dfc3f16881, k13, k259 + 0x1a93f0d0f2ffffe1af2ff868797ffffffffffffffffffff86bcbfe1af300003528000f300, 0x1408040281400050100084002100042001099a2, k259 + 0x38f3f0d0f2ffffe1be5ff868797ffffffffffffffffffff8772ffe1dcc000071e80000000, k149, k24, k143 + 0x200200047ffffffffff0800000004000, k24, k13, k27, 0x1e63cc1e600001e63cc1f5300003cc001f531e6003d39803cde6003cc00003cc1e60f307983d59f084, k27, k12, k108, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, k13, 0x14800806902000d010008400209002240109922, k13, k280 + 0xf2ff0d3cbffffe1af2ffe1be5fffffffffffffffffffff86bcc00007980001e5fffcad80, k282, k24, k265 - 0xb640002d900003cc0000000000000000000904800, k24, k13, k27, k283, k27, k12, 0x100c000201400050100084002001040041099a2, k123, 0x201400040240009010008400200204008109ba2, k122, k121, k121 + 0x2000080000000, k121, k124, k51, k0, k51, k0, k81, k0, k81, k0], [k16, 0x100080420040401010100084002100044001099a2, k16, k35, 0x100402020040401010100084002100044001099a2, k35, k54, k2, k54, k2, k81, k2, k81, k2], [0x100008002000020001000000080000200200080000000200012002000008002000800000402000001008000010020000010000008008000020020000200200000200201210a2726, k108, 0x2b3fb30b275ec02b426978962e7f60000567f6acfecc2c9d7b00acfed59fd98593b21410a134b18067f6030a7a60159fd8adabbf167f600567f6159fd80adabbec567f6000acfeeb3fb2b3fb0000acff6cfec000acfeeb3fb000015a084fec0002b3fdb3fb000056800cfec0000567f60002b3fb567f60000acfed59fd802b3fb567f6000acfed59fd80002b3fb567f600159fdab4be78e22a40aaaa, k52, k159 + 0x3e018f87c000f8003e030000c7e6400, k52, k159 + 0x3e038f87c000f8003e070001c7e6800, k106, k108, k106, k108, k53, k53, k53, k53, 0x3d39800f4e6003d399e61e60f3079bdb31e61e60811f9801e7e600798011160009049e6097e102d765, k168 - 0x1dffffffff0fffc43c000effffc00, k168 - 0x1bffffffff0fffc438000dffff800, k168 - 0xfffffffff0fffc42000080000000, k172 + 0xf0003c0030000c00000, k168 - 0xfffffffff0fffc42000080000000, k169, k168 - 0x1fffffffff0fffc44000000000000, k168 + 0x2000000000f0003c4000100008000, 0xf31e60f30f300f3261660798079bcc01e6f31e6003d39803cde6003d398002046000fa98003da2fd64, 0x1e60f307980001e60f3000f301e63cc0798f31e6003d39803cde6003d398003ea6000fa98003d59f084, k54, k0, k54, k0, k81, k0, k81, k0], [k16, 0xc642204089e0, k105, 0xc642204089e0, k52, k162, k52, k159 + 0x6038180bffff7fffe070001bfe0000, k103, k105, k103, k105, k53, k53, k53, k53, k16, 0x100c06024020201010008400200102004109922, k218 + 0x7000200000000, 0x100c0a064020201010008400200102008109922, k167 + 0x2000000000000000400010000000, k167 + 0x404010080000000000800020000000, k218, k129, 0x80404010080402010100084002020040801099a2, k129, k169, k135, k171, k35, k35, k54, k2, k54, k2, k81, k2, k81, k2], [k13, k154 + 0x20e1f838fc00078001e7e8203c0e977f, k13, k147 + 0x7f201fc8000000000000001fc004000, k143 + 0x20020000800000000000000000004000, k22, k143 + 0x200200007ffffffffff0000000004000, k22, k13, k15, k353, k15, 0x2102204009e0, k108, k46 + 0x10000, k159 + 0x7e019f8fc000f8003e030000cfea400, k46 + 0x10000, k159 + 0x7e039f8fc000f8003e070001cfea800, k106, k108, k106, k108, k47, k47, k47, k46, k13, 0x7983cc1e600003cc3cc01e607987980000f31e6003d39800f4e6003cc000079f9801e61e603d433304, k13, k22, k164 + 0x3ffffffffffff7fffdfffffff7fff000, k22, k13, k15, k15, 0x2102204009e0, k273 + 0x5c8c800000000000000cd080001de68007800b4c58c8000003ccf3088b000, 0x3d39800f4e6003d399e60f307983cfea60f31e60445f9801e7e600798010230008c7de6088b0895765, k273 + 0x16c800000000000000cd080001de6800779a306a6c80000001023088b000, k170 - 0x3dffffffff0fffc47c001effffc00, k170 - 0x3bffffffff0fffc478001dffff800, k170 - 0x2fffffffff0fffc46000180000000, k173 + 0xf0003c0030000c00000, k170 - 0x2fffffffff0fffc46000180000000, k170 - 0x1fffffffff0fffc440000ffffc000, k170 - 0x3fffffffff0fffc48000000000000, k171, k46 + 0x80000, k0, k46 + 0x80000, k0, k81, k0, k81, k0]]⟩
private def g0113 : PLift (Goal 0 1 1 3) := ⟨solve1 [[k17, k158 + 0x7000000000000, k17, 0x102006090020401010008400200402010109d22, 0x1400050300404010100084002100042001099a2, 0x104006110020401010008400200402020109922, k149, k154 + 0x17e3f838fc00078001efe8403c0e97ff, 0x101006000240009010008400210004008109ba2, 0x102006000440011010008400210004010109da2, 0x1400050300402010100084002100042001099a2, 0x1040060008400210100084002100040201099a2, k146 + 0xffffffffffff7fffdfffffffffff000, k155 + 0x2000080000000000c002000004080, k145, k159 + 0x1e3f878fc00078001efe8407c0eb7ff, k149, 0x12000482404010101000840021000410010d9a2, k143 + 0x820000800000000000000000004000, 0x1400050280402010100084002100042001099a2, k145, k158, k143 + 0x10020400800000000000000000004000, 0x11000601004040101000840020200408010b9a2, k147 + 0xff203fc800000000000000000004000, k28, k143 + 0x100204007ffffffffff0800000004000, k28, k11], [k333 + 0x7799f0d00000000000000000000000000000000000007978681e5e1a07978680000000, k341, k323 + 0x79fa72f869e600007980000f2ffffff49c00000000000000000000000000000000040200, k323 + 0x1e67a72f86bcc0000f300003cbffffff49c0000000000000000000000000000000000ec40, k342 + 0x779a07978681e5e1a01e5868000000000000000000003cc0000f300005b20000000000, k323 + 0x3cc7a72f877300003cc0000797ffffff49bfffffffffffffffffffffffffffffffffff940, k323 + 0x7a7300000001e5fffffffffffffff49bfffffffffffffffffffffffffffffffffff940, k340, k108, k42, k42, k106, k41, k106, k108, k43, k43, k43, k41, k102, k49, k49, k101, k102, k101, k102, k50, k50, k50, k102, 0x1f530007983cc7a7307981e61e60798007a731e6003d39800f4e6003cc0079f9801e7e60079bd433304, k108, k290 - 0x797a3f0cc000000000000000000000000000000000000007961a01e5868000e3cfffc3400, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, k105, k65, k360, k65, 0x3bb89765000f047fe50003bb897650003d77a0500003d77a08b9aca00098bcb8405f97712eca0007aef53405f97712eca000218711c5415431643150550c590a7735a2e6b29dcd68b9aca0001dcd68c1201e80c1fb897650003b9aca7735cfb897650003b9acbddc4ca619bc89, k103, k105, k103, k105, k104, k105, k104, k105, k108, k68, 0x222c001f53000222c0f30010230007a7300111600044580f31e60003cc3cc0f33db30003cc1e619705, k68, 0x222c001f53000222c0f3001023000f3f300111603cc7980f31e60003cc7980f31f530007984c6c0a05, k106, k108, k106, k108, k107, k108, k107, k108, k342 + 0x779a03cb8680f2e1a01e5868000000000000000000003cc0000f300005b20000000000, k108, k42, 0x222c001f53000222c1e6000fa98007b6600111600044580f31e60003cc3cc0f33db30003cc1e619705, k42, 0x222c001f53000222c1e6000fa9800f4e600111603cc7980f31e60003cc7980f31f530007984c6c0a05, k106, k41, k106, k108, k43, k43, k43, k41], [k17, 0x14000b230020401010008400208002240109922, k17, 0x10200a090020401010008400200402010109d22, 0x10200a110020401010008400200402020109d22, 0x10800a210020401010008400201002040109922, 0x10400a100120005010008400200802420109922, 0x140009228820241010008400208002244109922, 0x10200a180120009010008400200402430109d22, 0x10800a280420011010008400201002450109922, k278 + 0x1e60000000000000000000000000000000000007961a00000000, 0x10800a300420021010008400201002460109922, k279, k26, k9, k26, k267 + 0xf119fffffffffffffffffffffff49bfffd26ffffc33fffffffffffffffffff738400, k10, 0x915d2c1e600003cc0beeb46003d3980000f31e600f379800f4e6003d7ee967980001f1ee963d4339c4, k10, k9, 0x10800a410020401010008400201002080109922, k13, 0x88b3cc1e6f3004c3124d4e6003d39801e6f31e6003d39800f4e6003d399e67987981e601e63d433304, k13, k280, k278, k23, k164 - 0x8000200000000001000, k23, k13, k14, 0x88b3cc1e600003cc07a74e6003d3980000f31e600f379800f4e6003d399e67980001e601e63d4339c4, k14, k13, k28, 0x10200b3b0020401010008400200402670109d22, k28, k11], [], [], [], [], [k333, k339, k323 + 0x7982d935287980001e60000797fffff49bffffffffffff869e5fe1a797f868f300040200, k323 + 0x1e602d8f8687980001e60000797fffff49bffffffffffff86bcbfe1af2ff86bcc0000ec40, k343, k323 + 0x3cc02d8f8687980001e60000797fffff49bffffffffffff8772ffe1dcbff86f97fffff940, k334, k338, 0x8000000800005000080024028200030000000084000000480000002040000002200080000040200000200800001002000001000008000420000008000100004201400020421086926, k346 + 0x5b20000798000000000000000000000000000000000000000798000, 0x1e6915da580000001e6000204600025f800088b1e600f379800f4e6003d7ee967981e61e600003d4339c4, k342, k344 - 0x3cc00003cc0000f2ffffffffa4dffff867fffffffffffffffffff869e600001e60000797fc34000, k341, k333 + 0x1e600016c80005b200007980000000000000000000000000000000000000000000000, k342 + 0x1e600016c80005b20000797ffffffffffffffffffffe19ffff867fffe386000000000, k323 + 0xf304bf3529e600007980000f2ffffff49bffffffffffff869e5fe1a797f868f300043ec0, k323 + 0x1e604bef869e600007980000f2ffffff49bffffffffffff86bcbfe1af2ff86bcc0000ec40, k335, k338 + 0x1e60f316c80005b200007980000000000000000000000000000000000000000000000, k336, k328, 0x3d398007a73001e9cc7af057641f530000003ea60f307980001e60000d4a3cc0000f301e60000003b65, k337, k329, k327, k340, 0x2d916c879807983cc1e63cc1e603cc7980f30f31e600f379800f4e6003d398007b66001ed98003d7ff9c4, k323, k323], [k180 + 0x202000000080000000000f7fe400003f80, k183 - 0x1df0fffffffffffffffff7fffc40000000, k181 + 0x1fffd1dff8f8000800020fb823f0109d7f, 0x1002042080420011010008400210002400109d22, k188 + 0x20fe3f1f8e000080001cff843f81097ff, 0x1004042100420021010008400210002400109922, 0x10000400100400010100084002100044001099a2, k51, k44, k51, k51, k67, k71, k67, k44], [k219 - 0x20087e0200000000000008efe23bffff80, k82 + 0x20000, k219 - 0x20087e0200000000000008dfe237ffff80, k80 - 0x70000, k80 - 0x70000, k82 - 0x20000, k82, k82 - 0x20000, k82 + 0x20000, k82, k82, k82, k82, k188 + 0x2010080000080001d00003f8081400, k188 + 0x6030180000000001d00003f8100800, k80, k0, k80, k0, k2, k0, k2, k0], [0x1000882020120005010008400210002400109922, 0x1004082300820061010008400200102004109922, k70, 0x1002082300420061010008400200102008109d22, k49, 0x1e6f3007980000f3f307981e6000079801e6f31e6003d39800f4e6003d398007b66001e7e6003d433304, k49, 0x1e6f300798f300f40237981e6079879801e6f31e6003d39800f4e6003d398007b66001e61e603d433304, k69, k70, k69, k70, k50, k50, k50, k70, 0x1000882040120009010008400210002400109922, 0x1000882020120405010008400200102004109922, 0x1000882060120409010008400200102008109922, k178, k194 - 0x80001fffffffffff000, k194 - 0x80001fbfffefffff000, 0x1008082601020481010008400204002200109922, 0x20000800000404010100084002000040001099a2, 0x1002082080420011010008400210002400109d22, 0x1002082100420021010008400210002400109d22, k51, k44, k51, k51, k67, k71, k67, k44], [k13, 0x1108844220120005010008400208802044109922, k13, k209 - 0x1000f0003bfffffffffff8000000000000, k149, k56, 0x1400050100084002008040001099a2, k56, k1, k79, k1, k79, k1, k108, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, k13, k209 - 0x1000e000380000000000000001c0000000, k13, k56, k56, k1, k79, k1, k79, k1, k304, k303, k308 + 0xf11a003c467fffffff0cffffcad619fa4d867c3400, k295, k296, k51, k0, k51, k0, k2, k0, k2, k0], [k83], [k3], [k83], [k3]]⟩

/-
FAR nonhalting certificates for holeA 1 (write-1 transition at state 1 blank, hole at (1, 1)).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/
private def g1000 : PLift (Goal 1 0 0 0) := ⟨solve0 [k242 + 0xe00038000000000000fc003f0000000]⟩
private def g1001 : PLift (Goal 1 0 0 1) := ⟨solve0 [k243 + 0xc00038000000000000f0003c0000000]⟩
private def g1002 : PLift (Goal 1 0 0 2) := ⟨solve0 [k242 - 0x3f1fffc7ffffffffffff03ffc10000000]⟩
private def g1003 : PLift (Goal 1 0 0 3) := ⟨solve0 [k32, 0xcc82204089e0, k97 + 0x20000, 0xcc82204089e0, k60 - 0x70000, 0x2400048100c64008100814000208840100805e3, k60 - 0x70000, k277 + 0x7a860397fc35e5ff0d0000001e5ffffc3400000007983cc000000000000000a20, k277 + 0xf300003cbffff8680000000000000000000000000000000000000000000000, k277, k277 + 0xb7c71f67c835e6f20d0000002d8ffffc70c000000798798000000000000000a20, k277 + 0x788d001e246fc1d6d0000012fc00048240000000004bf000000000000155b800, k277 + 0x7a86039819a0ffff868000001e6000000000000007983cc1e6000000000000b40, 0x210000000420000002100000002100001004088010002000010010a8004001000800000802000102028000008120000000100104000001000280001040880004000203152b6b27, k277 + 0xb7a1276419a100f20cfffffffffffffc70c0000007987981e6000000000000b40, k277 + 0x3cb4a7732b4100f20cfffffffffffffc70c0000007987981e6000000000000b40, k277 + 0x106039819a0ffff868000001e6000000000000007983cc1e6000000000000b40, k263 + 0xf2ffffe1a00000000003cbffff867fffffe19ffffffffffd27000000000000000000000000, k97 - 0x20000, 0x2400048100d84008100814000220900402051e3, k97 - 0x20000, k262 - 0x2045868c1a21a0aea068fa98000001e5fc33868000164f72ffe19f0cfc43119774880, k97, k97, k97, 0x2400048100c04008100814000280c02010081e3, k32, 0x1e626fa300b6604693aa2981e61e601e67980799e6003d39803cde60079801e61e601e7e60079bdd36d84, 0x420000001020000001100000004100080046002200102000000250020000810008000400220001000880000000a0000000200044002000040004000240020000200040002feb27, 0x420000001020000001100000004100000046002800042000000250020000210008000400320001000880000000e0000000200044002800040005000240020000200040002feb27, 0x4200000010800000011000000041000c0046002200008000080040000200010008000400220001000080000000a0000000200044002000100004000240000000200040002ffb27, k320, 0x2d90f300f33cc1e600003cc1e60f307980f30799e600f379800f4e6007a41a4079bcc00799e603d067844, k322, k322, 0x1e6455a302233b66118ff981e61e601e67980799e60079f9803cde60079800f33cc0799e600f33dd377a4, k276 + 0xf2ffffe1a00e2e32b7ffffffff86800001c79fffffffffff8745762b9e600006a53cc1e600, k263 + 0x1c79e1b208f86bcbfe1a71e7fff0ea9403d763ffffe1a03c8341e600000003cc16d40, 0x7d4c001f530003ea600222c0008c9a600fa99e6001ed983d4a960001e6f6cc003db4e60798798404c5, 0x44580011160003ea60799e601e6f3001e6799e60f325f804c0e60001e67d9bbc1f530007983e17cf45, 0x1e626fa300b6604693a9b0204600020460008119e6003d39803cde60079879801e67981e61e603dd36d84, k277 + 0x1e600012fd6c83cb0cff8680000799e60075b400001a8f5f3a061a000eb67c33e2540, k277 + 0x1e60b652fcf2ffff0cff0d00000797fffffc3400001a8e6c326e1a000eb67c33e2540, 0x1e7ee8b007d6a7e70ca1003ea6003cde60079f99e6003d39803cde60079879801e67981e61e603dd36d84, 0x20476c801ebb220461e60799e601e679801e6799e600f379800f4e6007987980799e600799e603d067844, k319, 0x2d90f300f33cc2d900003cc1e60f307980f30799e600f379800f4e6007987980799e600799e603d067844, k321, k321, k262 + 0xf2ffffe1a7970d01e6088b79705680000000003cc797ffff8a3d0cc1e60f301d70cd8adca0, 0x1e6821a300b67ea6389148204600020460008119e6003d39803cde6007981e601e7e601e63cc03dd36d84, 0x1e6455a302233b66118f8011160007b66000fa99e60079f9803cde6007983cc03cde601e63cc03dd377a4, k313, k277 + 0x1e607992fd115c330cff0cfffffffffffffc34000016c24dd26e19ffff95ac33e2540, k318, 0x1ed9f98079c459f5411601e7e601e61e603cc799e6003d39803cde6007981e601e7e601e63cc03dd36d84, 0x222c0003cc3cc25f8f300f31e60f301e61e60799e6003d39803cde6007981e601e7e601e63cc03dd36d84, k175 - 0x7f1f4fc7f83ff8f0003b9fbff7f3f9fc0, k314, k175 - 0x7f1f4fc7f83ff8f0003b9fbfe7f3f9fc0, k39, k39, k60, k112, 0x2040040800260004810098400210081c000201e3, k112, k92, 0x20400408008600108100984002100864000855e3, k92, k75, k0, k75, k0, k2, k0, k2, k0, k60, k31, k91, k31, k37, k202, k37, 0x104000c001200048100104004100040041069a2, k57, k111, k57, k1, k74, k1, k74, k1, 0x4000800004001000040010000040010000001000000002100000021000000021000800040002000002008000000020000020080004000200000000800040000000000040002ea727, k96, k58, k58, k94, k95, k94, k96, k95, k95, k95, k96, k31, k91, k31, k37, k37, k57, k111, k57, k1, k74, k1, k74, k1, 0xf31e603cde600f31e6003d39803cc00003d399e600007983cc1e60079f983cc1e60f30798007983f685, k59, k0, k59, k0, k2, k0, k2, k0, k77, k3, k77, k3]⟩
private def g1010 : PLift (Goal 1 0 1 0) := ⟨solve0 []⟩
private def g1011 : PLift (Goal 1 0 1 1) := ⟨solve1 [[k242 - 0x3e1f0007bfffffffffff03ffc10000000], [k242 - 0x30180000000000000000030000c000000, k243 + 0x3000040000000, k242 - 0x301800000000000000000200008000000, k242, k242 + 0x400010000000, k243, k242 - 0x401fffffffffffffffffc400010000000, k243 + 0x1000040000000, 0x40800808040200808100104004060040801069a2, 0x480010c060200808100104004064040101069a2, k238 + 0xffffffffc7ffffffffffffc000080000000, 0x880020c060200808100104004068040201069a2, k238 - 0x380000000000004000080000000, 0x10800408040200808100104004050040401069a2, 0x40800000000200808100104004000040001069a2, k200 - 0x47ffffffffffffa3fff90000000, k141 + 0x800000080001effffc00001000, 0x40801000000200808100104004000041001069a2, k310 - 0x2b9acfce26b40a51ad00ae6b402b9ad00ae6ce96b9b3a5ae6ce96b9c2cd680, k309 - 0xd3acfc2c2b4086bad0034eb400d3ad0034f29b89fb3a4f8329b4d3b39d9e0, k242 - 0x401fffffffffffffffffc3fff10000000, 0x2dccc1e607987980000f30249318079800008119e616e6d980799e600003cc5b9a730f300f30000003c85, 0x1040041001208048100204008240801008249a3, 0x1e6001e600007980000f30241200079800008119e616c87980799e600003cc3cc0f30f300f30000003c85, k261 + 0x109c8003cbffff9d4800000000016c80000001e60f30797ffff0d0f30b64000, 0x31b721ed98007980000f302496e4079800008119e618dc0980799e600003cc636f330f300f30000003c85, 0x1e6001ed98007980000f30241200079800008119e616c87980799e600003cc3cc0f30f300f30000003c85, 0x10040401001200048100204002040801002259a3, 0x2d9001e6f3007980000f30241d64079800008119e616c87980799e600003cc5b20f30f300f30000003c85, k191 - 0x1f0074001c7fffeffffffc383f0fce87ff, 0x12fc00f7c6983defc00f3020bf800830d3009f79e618ae79825f9e6097e3cc62b8f30f300f325f931d745, k310 + 0x798003ea5fff8e180001e600007980001e600007987981e5f0d07983cc000, k309 + 0x25f8004a09fffac7800000000025f7ffffffa4dc3407983cb95b00012fbca0, 0x1040041001408050100404010280802010289a3, k313 + 0xf2ffc37ad9f0deb68e3d0008a958688118000ef34000b63ffff869c79fe1fb2f11ba93fc22cc061, k261 + 0xf300003cbffff8680000000000000000000000000000000000000000000000, 0x40201001400050100404000080802000001a3, 0x10040401001400050100404002080802002299a3, k349 - 0x1e50d007906801e5867ffffffffffffffffffffe56bfff95afffe56c000000000, k191 - 0x1f0074001bffffcffffff8383e0fce87ff, k310 + 0x3cbffff8680000000000000000000000000000000000000000000000, k309 + 0x408bfff867ffffffffffffffffffffa4dc3400003cba4dfffffffca0], [k242 - 0x3c1e00077fffffffffff03ffc0ffffe00], [k242 - 0x3e1effc8000000000000030000c000000, 0x8000000820000002080000008200000020000100010000400040001400000004000480000002200010000800000012000000080000c000000100008000240000000200010000a3b27, k242 - 0x3c1dffc80000000000000200007fffe00, k313 + 0xfa97c37cbff0deb68d86c004a09868ef34000ef525fffffffff886bb6075380f119e1a38e4b23c1, k242 - 0x401fffc7ffffffffffffe3fff90000000, 0x214465e600003cc0000f3022888c83cc0000f4e7e610a2ab801e7e60001ed9c288d73f3003cc1e60f6b65, 0x59683206dc50e6b2f735941dcd82cd65ee6b2f73594773594ee6cab6e24b9acdb9aca0ee6c166b2bb9aca1dcd68b9ad8e6b283b9b059aca07736826b2803b9e83aca07736826b280ee6ee1aca00ee81f941540ee729b59400773d075940eea6c2ca001dcf41d65001dcfba01a57e88, 0x1e60f307983cc1e60f300f4e6003d39800f4e7e600025f801e7e60001e9cc007a73f3003cc1e60f5a85, k292 - 0x1a9400f20d3bd2b201b05e83bd2b20000779a00000000077963b9b5193a5f2c3b7d7b4e5ff, 0xf3f30079bcc00f300079807980007987980799e60079f9803cde6007983cc03ea6001e63cc03d1d31a4, 0xf300f33cc03ccf300f300f4e6003cc0000f4e7e6000079801e7e60001e9cc007a73f3003cc1e60f5a85, 0xf300f300003ccf300f300f4e6003cc0000f4e7e6000079801e7e60001e9cc007a73f3003cc1e60f5a85, 0xf3000f6cc003cfcc00f300f4e6003ccf300f4e7e60f325f801e7e60001e9cfeada73f3003cc1e6114745, k309 - 0xd4a0000000000d4a0003ca1a00d4a0003ca8fb4d42d2500075b4d4a6a5000, 0x1800040201204008100104004040041001069a2, k199, 0x280008040220400810010400404004100106ba2, 0x480010080420400810010400404004100106da2, 0x100801008040204008100104004040041001069a2, 0x8800201008204008100104004040041001069a2, k239, 0x10800402010204008100104004040041001079a2, k239, k199, k239, 0x40801008040204008100104004040041001069a2, 0x1040041002208088100204008240801008249a3, k261 + 0xf300000000000f300000000000f300000001e60f30797ffff0d0f30798000, 0xfa98003cc0000f30111600053880011161e60f307981e61e600001e60000f30f300f30000002de5, 0x1004000010000800010040000040008008000100020000800004001000200001000800000802000008008000008020000020020000008200000080200000080800000202510b7b26, 0xf3000f6d3983db3000f30111600044673011161e616c87981e61e607981e61e60f316c80f31e60f513e5, k311, k309 + 0x1e60000b640001e600000000001e5fffffffa4dc3407983cb95b0000f2fca0, 0x1800040201204008100104004080042001069a2, 0x280008040220400810010400408004200106ba2, 0x804000000204008100104004080042001069a2, 0x480010080420400810010400408004200106da2, 0x8800201008204008100104004080042001069a2, 0x10800402010204008100104004080042001079a2, k199 + 0x4000100000000, 0x40801008040204008100104004080042001069a2, 0xf3000f6cc003cfcc00f30118f8003ccf30118f9e618ae79825f9e6097e79862b92fcf3079825f931d745, k309, 0x1040041002408090100404010280802010289a3, k313 + 0xf2ffc37ad9f0deb68e3d0004dd5868fa98000ef34000b63ffff869c79fe1fb2f11ba93fc22cc061, k261, k349 - 0x1e50d007943401e50cfffffffffffffffffffffe56bfff95afffe56c000000000, 0x50000008140000020005000201000000200001280000004a000000400280000480008000080020001a0a08000200020000a0001000400004001a0a04000400004000a0a05050b3727, k310, k309 + 0x3cbffffffffffffffffffffffffffa4dc3400003cba4dfffffffca0], [k242 - 0x381c0006ffffffffffff03ffc0ffffc00], [], [k242 - 0x30180005ffffffffffff03ffc10000000], [], [k242 - 0x20100003ffffffffffff03ffc0ffff000], [k242 - 0x40200007ffffffffffff03ffc10000000], [k242 + 0xfc003f0000000], [0x1800040201200048100104004001040041069a2, 0x1800044020200048100104004060040801069a2, 0x180004040220004810010400400204008106ba2, 0x1800048241200048100104004100041001069a2, 0x1800040000200048100104004100040001069a2, 0x1800042211200048100104004010040401079a2, 0x1800040000200048100104004008040001069a2, 0x1800044020200048100104004020040801069a2, 0x1800040201200048100104004001040041069a2, 0x1800048241200048100104004040041001069a2, k251, k252, k238 + 0x7fffffffc8000000000000c000380000000, 0x2800080201200088100104004001040041069a2, k278 + 0x3cbffff2b77bbdc3656ba4e000eb680000b640002d900003c5e4a3003cc00007799ffde10c0, 0x280008040220008810010400400204008106ba2, 0x280008241220008810010400401004040107ba2, 0x2800084020200088100104004020040801069a2, 0x2800080000200088100104004000040081069a2, 0x280008844220008810010400404004100106ba2, 0x2800080000200088100104004000044001069a2, 0x100801008040201008100104004100044001069a2, k238 - 0x3fffffffffffff3fffc80000000, 0x10800402010200408100104004100044001079a2, k142, k198 - 0x37ffffffffffff03ffc10000000, k142, 0x40801008040201008100104004100044001069a2, k310 + 0x3ba1560ee85583ba155fff5157ffd455fff515db1d4576c7515db1d454a2b000, k309 + 0x3bbfb60ef3b983bbfb5fffcad7fff2b5fffcad7ffb5f76c80797fff2b595aca0], [k243 + 0x8000000000000f0003c0000000], [0x1800041008204808100104004100044001069a2, 0x880080c060205808100104004001040041069a2, 0x40800808040205008100104004040040801069a2, 0x880080c060205808100104004002040081069a2, k200, k200 + 0x400010000000, 0x40800808040205008100104004010040401069a2, 0x104004104028900030000c00a21080040a259a3, 0x40800808040205008100104004020040801069a2, 0x104004104030900030000c00c22080080c269a3, 0x40800808040205008100104004040041001069a2, 0x104004104020900030000c008240801008249a3, 0x104004104040900030000c010280802010289a3, 0x2800081008204808100104004100044001069a2, k270, k270, k261 + 0x3cafdd88ac3400f1fdd797fffe19ff0d797fffe751f0c7ee80005b1f0cf849a00, 0x4800104020205008100104004100044001069a2, 0x8800204020205008100104004100044001069a2, 0x10800408040205008100104004100044001069a2, 0x1004040104008100210008400810080400a059a3, k200 + 0xfc003f0000000, k191 - 0x1efc83ff20bffffffffbf0383c0f503fff, 0x40801000000204008100104004100044001069a2, k310 + 0x1e51498f2c5260f214980001e600007980001e65b207996c81e65b207983cc000, k309 + 0x1e50d00f2c70c0f20cffffffffffffffffffffffffc3416c83cbffffffffffca0], [], [0x1800040201204048100104004001040041069a2, 0x1800044020204808100104004060040801069a2, 0x180004040220408810010400400204008106ba2, 0x180004080420400810010400400404010106da2, 0x1800048040204048100104004100041001069a2, 0x1800041008204008100104004008040201069a2, 0x1800040000204008100104004100040001069a2, 0x1800042010204008100104004010040401079a2, 0x1800040000204008100104004100040001069a2, 0x1800044020204808100104004020040801069a2, 0x1800040201204048100104004101040041069a2, 0x1800048040204048100104004040041001069a2, 0x60800804020204808100104004060040801069a2, k198, k198 + 0x400010000000, 0x40800804020204808100104004010040401069a2, 0x104004108048a00030000c012210800412299a3, 0x40800804020204808100104004020040801069a2, 0x104004108050a00030000c0142208008142a9a3, 0x800800000204008100104004040041001069a2, 0x104004108020a00030000c008240801008249a3, 0x104004108040a00030000c010280802010289a3, 0x2800080201204048100104004001040041069a2, 0x2800088040204088100104004040040801069a2, 0x280008040220408810010400400204008106ba2, 0x280008080420400810010400400404010106da2, 0x2800081008204008100104004008040201069a2, 0x2800082010204008100104004010040401079a2, k350, 0x2800084020204808100104004020040801069a2, k349, 0x2800088040204088100104004040041001069a2, 0x2800081008204008100104004008044801069a2, 0x2800080000204008100104004000044001069a2, k269, k269, k261 + 0x1e4fdd81143401e4fdd797fffe19ff0d797fffe751f0c7ee80005b1f0cf849a00, 0x10040401080082002100084010100804012099a3, k198 + 0xfc003f0000000, k191 - 0x1ef883fe20bffffffff3f0383c0ecfffff, 0x40801008040205008100104004100044001069a2, k310 + 0x1e50d007943401e50d0000000000000000000005b200016c80005b20000000000, k309 + 0x1e50d0079470c1e50cffffffffffffffffffffffffc3416c83cbffffffffffca0]]⟩
private def g1012 : PLift (Goal 1 0 1 2) := ⟨solve1 [[0x1800040300204008100104004100044001069a2], [k238 + 0x8041000000000000000000c000380000000], [0x280008050020400810010400410004400106ba2], [], [0x480010090020400810010400410004400106da2], [0x100801008100204008100104004100044001069a2], [0x8800201100204008100104004100044001069a2], [k238 + 0x40200ffc0400000000000c000380000000, 0x100840201008200808100104004001040041069a2, k236 + 0x3000040000000, 0x100840201008200808100104004002040081069a2, k233, k233 + 0x400010000000, k236, k222, k236 + 0x1000040000000, k222 - 0x4000000000000, k222 + 0x100000000, k222 + 0x4000200000000, k238 + 0x80401ffc0800000000000c000380000200, 0x100808040201204008100104004001040041069a2, k238, 0x10081008040220400810010400400204008106ba2, 0x1e67980799e601e679800f6cc003db3000f6cde600025f803cde60001e7e6007b66f3001e63cc1e8a85, k238 - 0x2000000000000, 0x1e67980799e601e679800f4e6003d39800f4e7e600025f801e7e60001e9cc007a73f3003cc1e60f5a85, k239, k238 + 0x100803ffc1000000000000c000380000400, k238 + 0x201007ffc2000000000000c000380000000, 0x100080402010200408100104004100044001079a2, k221, k233 + 0xfc003f0000000, k221, k236 + 0x8000000000000f0003c0000000], [0x10800402100204008100104004100044001079a2], [k241], [k199 + 0xe00000000000000000c000300000000], [k241], [0x40801008100204008100104004100044001069a2], [k115, k99, k115, k113, k140, k113, 0x68009a0d001200048100104004100040041069a2, k98, k114, k98, k1, k79, k1, k79, k1, k108, k100, k100, 0x7980799e603cc3cc079800f6cc003e2c8007f33e6001ed9800bfbe0001e67d4c003db4e607987983faa5, k106, k108, k106, k108, k107, k108, k107, k108, k115, k99, k115, k113, k113, k98, k114, k98, k1, k79, k1, k79, k1, 0x2fbbd5d3d9ae4f765e935ca04600025f8799ed99e600f379800f4e60079801e67980798798079bd067844, k203 - 0xffffc4001f8007c3f000047e6000, 0x10000832ee40001cbb9400132ee59772800004000000280000002040020004100080000040200000100800001002000002000000800400002001000020010000040020421081c26, 0x7980f31e603cc3cc079801e9cc007aec800f8b3e6001ed98008a960003ccf6cc003db4e60798798404c5, k205 - 0x40000000, k203 - 0xffffc400200007c4000000806000, k205, k205, k203 - 0xffffc400000007bfffff08000000, k203 - 0xffffc400000007c0000000000000, k203 - 0xffffc3ffe00007bbfffe06ff8000, k100 + 0x70000, k0, k100 + 0x70000, k0, k2, k0, k2, k0], [k84, k86 + 0x40000, k84, k85, 0x802020100012000481001040041000410010e9a2, k85, 0x8000a0100012000481001040041000400410e9a2, k86, k85 + 0x40000, k86, k79, k79, k79, k79, k79, k312 - 0xef34000007906801e41a000797fffffff49bfffd26ffffc3b978681e5e1a0797867fe93800, k90, k312 - 0xeb6800000788d001e234000797fffffff49bfffd26ffffc3b961a01e586807970cffe56c00, k87 - 0x50000, k87 - 0x50000, k89, k90, k89, k90, k89 + 0x20000, k90, k89 + 0x20000, k90, k84, k86 + 0x40000, k84, k85, k85, k86, k85 + 0x40000, k86, k79, k79, k79, k79, k79, k312 + 0xb640002d900003cc000000000000000000016c800, k87 + 0x20000, k81, k87 + 0x20000, k81, k81, k81, k81, k81], [k13, k201, k13, k140, k148, k73, 0x1200048100104004008040001069a2, k73, k1, k7, k1, k7, k1, k108, k49, k49, 0x798079bcc03cc798079800f4e6003e2c8007f33e6001ed9800bfbe0001e67d4c003db4e607987983faa5, k106, k108, k106, k108, k50, k50, k50, k108, k13, k139 + 0x1000040000080001f3ffff80001000, k13, k73, k73, k1, k7, k1, k7, k1, k344 - 0x79749b49bffff867fffffffa4d866937ffffffffffffffffffc33ffffffffa4f6c800000000180, k206 - 0x10800001f1103c3e2040, 0xf300f31e601e6798079801ebb2003d39800f4e7e60f362b80001e600025f83cc0000f300000000003b65, 0xf300f33cc03cc798079801e9cc007a73000f6cde6001ed98008a960003ccf6cc003db4e60798798404c5, k206, k206 - 0x11000002011038402040, k207, k207, k206 + 0xf000001fef0c140bfc0, k206 + 0x2f000005feefc8c07fc0, k206 + 0x2f000005fef1c0c07fc0, k51, k0, k51, k0, k2, k0, k2, k0]]⟩
private def g1013 : PLift (Goal 1 0 1 3) := ⟨solve1 [[k17, k163 - 0x30000c0800000000008000000008000, 0x1f530007d4c001e6000007983cc1e60798799e600f379803cde600798000079bcc01e679803d1d3b04, 0x417f0007d5efc32814f1f530007b66000fa99e600f379803cde60079a78a7fa17e01e679803d5e43e4, 0xad098fec0000b4350758ba5602b6aefb00000acfec00567f60ad098fec00000acfec00000000159fd8e6c8eb2cea980000002b962f6acfec0159fd80000002c99ad8acfec00159fdab3fb0000acff6cfec000567f8b3fb0002b3fbacfec000567f8b3fb0000acff6cfec0000acfec000000002b4e1c8eb174c19fd80000000acfed59fd800159fe2cfec0002b3fb567f60002b4072b47c1522b2a, 0x417f0007d8c8c2e92307a73000f4e6003d399e600f379803cde60079a6791fa17e01e679803d59fe64, 0x417f0007dc94c2ea160f3f3003cde60079f99e600f379803cde60079a76c1fa17e01e679803d5dca64, 0x1180046010200408100084004040020c0107922, k159 - 0x4001e080783fff07ffc1c17bf83f19801, 0x1180046010200808100084004040020c0107922, k163 - 0x800000000008000000008000, k159 + 0x823e1f8f87c000f8003e678407c0e67ff, 0x417f0007e060c2eb0916d7309db2469ff1f99e600f379803cde60079a76c1fa17e01e679803d5dca64, 0x11000542802020081001040040e90408010e9a2, 0x1180046030200c08100084004040020c0107922, k17, 0x1200048300204008100104004100041001069a2, k148, k155 + 0x800020c002000002080, k144, k159 + 0x1e1f8787c000f8003efe8407c0e67ff, k143 + 0x4000008000200000000001000, 0x1200048240201008100104004100041001069a2, 0x14000502802020081001040041000420010e9a2, k144, k21, k30, k21, 0x1e67981e6f3002dd4583d39803d398003d399e6003d39801e7e6007981e601e7e600f31e603dc52964, k154 + 0x82fe1f8f87c000f8003e0e8403c0e77ff, k253 + 0x130b300003cc033bb801c79f86f9067ffff49bfffe1a00000001de624fe4190d1de67ff0bb60, k20, k156 + 0x200000000000000, k20, k24, k29, k251 - 0x3bccfffffff0d797ffe1a00000798000000000000000000007799fffe385fffe1a000000000, k29, k20, k145 + 0xffe03ff8000080001ffffffffffd000, k21, k30, k21, k159 - 0x1e040783fff87ffc1f17df83f18881, 0x1e7e601e7e6002d90003d39803d398003d399e60079f9801e7e6007983cc03ccf300f33cc03dc80c84, k253 + 0x132990000798033bb801c79f86f9067ffff49bfffe1a00000001de624ef1190d3c467ff0bb60, k20, k159 - 0x4001e080783fff07ffc1e17bf83f19801, k20, k24, k29, k253 + 0x131a5fffff10cb6fb801c7a003cb867ffff867fffe1a00000003c46434f1190d3c467ff0c580, k29, k20, k147 + 0xff003fc000008000200000000001000, k28, k145 + 0xffe03ff8000080001f07fffffffd000, k28, k11], [0x3b9aca0209b72b6e034e7b905500d757e43d4007eb41a6406ecd93b5f224d4a003c8935280000f224d4a000f224d4a0000f224d859aca00ee7a0eb28077394daca01dce536b280ee6ee1aca00ee6b36e6b281e09b2d9b2859db0c0db6b63a743b501dcd91b41781debaac9285e88, k108, 0x1c339a8a18d310c3ad2f927b7f8a4ab0244f40004563b4340db5227a00000000000000000004563918267a5c8c1227a000001158e4834305c34d968c1227a00001158e5761f830913d00000008ac7252fa674578b318244f4000000045639297d33a0913d00000000000022b61efa3a9e4f40000008ad87be8ea793d00000022b2de4f688313d00000022c321a5830b3d000000045a8f513c738f400000008bdcb14a92fbd0000000119e47f21381f40000000233c8fe42703e8000000049b9ca9a69434000000008acfcf76ba41f76460913d01158e460d6a0918244f40456391835a82460913d01158e460d6a0918244f401158e461a6cb460913d0022b1c8c578b318244f400456391939dd860913d0008ac72349ed798244f4001158e471ea2160913d00022b1c906860b8244f4000456393457e9ca18c4f6f6ad86c182494a3918244f5158e460b3eec8c1227a04563918244f4000000000456393ad61801227a00008ac72306b5048c1227a01158e460914e58e460913f2b1c8c1227a08ac72304cf4bd6e5d67644f4000008ac723059f76460913d011594c7ede7488ce01f5906cb067672, 0x60100804020204008100104004060040801069a2, 0xcf9521ec347625f339a7d34f18a0220651200000000000000ecff3bd3a8c4026206513d9fe77a75188087809917103297cff3bcc40d18bf9de624190eef4ea31009fe98e266206513d9fe779fe98e266206512000003b3fd65b0a10eb06512ecff4a9c3486e80ca25d9feee181f7a6865123b3fec92f7ac111944876801465be4b326512ecff596c2843ac194483b3fd2a70d21ba032893b41a8f187cb0a94480767fa54e1a43ea85ef062065feff3be9e0b19d88197fbfcefa782c6762065887f9e03c04c8b8819534ff3c42c0680a20652f9fe7972800be08197fbfcefa782c676206520cff3da63f41bc819456cff43343aa88606513d9feab7dca0f537e5f5695f57b6217bc18819baff9de620651200000ecff596c2843ac19449d9fe77d3c1633b1032c43fcef6c42f7831039f0f9de62152113bcc42a4229538690dd019449d9fe77b6217bc188197fc1c7861394f7b51afc8939690, k102, k108, k102, k108, k105, k108, k105, k108, 0xf30079db20130b3f3b64081180081180008119e6003d39801e7e60079803cc1e63cc0f303cc3dc52964, k49, 0x2d9003d76404c0e6f3f301f530007b66000fa99e600f379803cde60079807987980f31e603cc3d5e43e4, k49, k42, k49, k49, k65, k68, k65, k42, 0x4200000004800000020800000022000c0566020100082000100020080400020008000402a2000100088000000120000000400404020000400020002040200002000200012feb27, k351 + 0x100013fff40000000100013fffe00000000000080000000500000000400000000000000000000000050000000140000000000028000000, k351, 0x880000010200000020800000022000080008001000020002000402402000200080000001200010000800000026000000040008400000100001000204000000200080004aa3b27, k264, 0x1e6001ed98081366f4e60102300020460008119e600f379803cde6007980f307983cc1e607983d5e0724, k49, k300 + 0xf300000000000000000000000000000000000000000000000000000000000000000000, k49, k42, k49, k49, k65, k68, k65, k42, k262 + 0xf2fffe1a00002e098048425ff95affff0ec7a03d7dd7ffff86ea50003cc1e606a57983c960, 0x4458001116000222c00223398081366011161e6001ed983d42fe0001e6f6cc003db4e60798798404c5, 0x3c893528000f224d4a0003c11ff940003c11ff940003d77a1c4b557cbdd80bc01dd2fb82f000773597b9aca01dce536b2f735cf9acbdd321b2196800003b9acbdcd65ee6b28000218711a00007737714d9bee0c37536165000ee6b2f73594f047fe50003b9ad173597c11fa009, 0x4458001116000222c03d00128f37b661e7e61e60079f983fa27e0001e6f6cc003dc04a07987a8634c5, k351 + 0x1800000000000000017ffffffffffffffffffffffffffffffffffffffffffffff00000000c0005ffff00018000200060002e00000, 0xc400620021000000000000000008000000c4002000000004000200010000000010008000020020000080080000100200000200c4000020310000080800000100800000202210ff526, 0x10800000048000000208000000220000010402000008200000534820000082000800000202000100048000402920000000400104000001010080001040200004000800040aeb27, k263, k109, k106, k109, 0x2000010020000400080000100080100000010040000080800000200400000401000800000802000004008000010020000020000800008010000040008000100020000204230a5c26, k101, k106, k101, k106, k103, k106, k103, k106, 0x4458001116000222c7983ea7e60811f981e61e60f307983cc97e0001e9cfcc00f3fa981e61e70268c5, k109, k106, k109, 0x40100800000204008100104004020040801069a2, 0x2000010100000400080000100080100000010040000080800000200400000401000800000802000004008000010020000020001000008008000040020000100040000204230a5c26, k101, k106, k101, k106, k103, k106, k103, k106, 0x40108804201200048100104004020040801069a2, k108, 0x40018c06601200088100084004000020c0107f22, k102, k108, k102, k108, k105, k108, k105, k108, 0x4458001116000222c7985b21e607987981e61e60f307983cc97e00029c43cc0f316c83cc1e60f338c5, 0x2400050100c04010100814000480c01010081e3, k110, k50, k110, 0x800000204008100104004080042001069a2, k50, k43, k50, k50, k104, k107, k104, k43, 0x2400050100c04010100814000480c02010081e3], [k17, 0x10000000080000000220000000480028000040020000800080000400200001000800000802000004008000010020000020002000008000000040400000100080000204210a5c26, k17, k21, k30, k21, 0x1e67980f6cc004c34583d39803d398003d399e6003d39801e7e6007981e601e7e600f31e603dc52964, 0x208008a50020100810010400401004040107ba2, 0x1e67980f6cc004c3bf03d39801ed980079f99e6003d39801e7e6007981e601e7e600f31e603dc52964, k20, 0x108008204020040810008400401002040105922, k20, k24, k29, 0x3ea6000f6cc003f9af53079801ed981751299e60079f9801e7e6007981e603cde600f31e603e1f9d44, k29, k20, 0x93c62a08118003cc0d23336000079801e6799e600f379800f4e6007a5231579bcc007980003d067844, k278 - 0x12fc0000f300000001e5ffff8680797ffff49bffffffffffc33fffffe1a0016c81e6003cbac0, 0x3cde600f4e6004bf0003d39803d398003d399e60079f9801e7e6007980f303ccf300fa98003dc80c84, k258, k26, k9, k26, k10, 0x8010000080400000261100000500414000040000080800000200400308c01000800000402000004008000010020000020000200004008000040c2200010200820020423085c26, k10, k9, k21, k30, k21, k166 - 0x20802fe00800030fffc4008cfc0303841, k273 + 0xf522c00ec573b3cdf8774e5e1dc467fff1bd4e003c468007728143b99e50ee63cc03d59c2ff, k257, k20, k166 - 0x208030200800030fffc4008cfc0303841, k20, k24, k29, k273 + 0xf55f800ed4a42d4e003cde68117867fff1bd4e003c468007728143b99e50ee63cc03d5d8eff, k29, k20, k13, k13, k23, k164 - 0x20000800000000000000000004000, k23, k13, k14, k14, k13, k28, k28, k11], [0x1e61e60f30b6511688b53881e61e601e67980799e6003d39803cde60079801e61e601e7e60079bdd36d84, 0x30aedd6adf1641e6003db3204600081180008119e600f379800f4e6007a42b5679bea60799ed9bd067844, 0x34b025741e9cc1e6003d92bbe603cc79801e6799e600f379800f4e6007a52ba079bcc00799e603d067844, 0x1dcd65ee6b2800004699a975deba089b5de817b9aca0000000007823ff28003ba9b0b28003c893528001e08ffca0001e0900059aca03b9bb86b281dcda09aca01dce536b280ee6ee1aca00ee6b280000077359400003bac7069d04819ca6d6501dcd82cd6501dcfba00b09f08, 0x204702301e9cc1e6003cc799e601e679801e6799e600f379800f4e6007a41a4079bcc00799e603d067844, k320, k322, 0x1dcd65ee6b28000051f4d84fa6b57359b73597b9aca000003b9acaee6b45cd650ee6b45cd65ee6b36e6b2bb9acaee6b2bb9b059aca03b9bb86b281dcda09aca01dce536b280ee6ee1aca00ee6b280000077359400003baf91b6ec83b9ca6d6501dcd82cd6501dcfba00b09f08, k322, k276 - 0x2d914e1ffff867fffffffffffffc340000000002d916c80000000f300000000, k276 + 0x16c89f780000000000000002d8ffffffffffff874579f79e600006a53cc1e600, k263 + 0xf30001e5fe1b208f86c47641a88affff0ea9403d7dd7fffe1a03c8341e61e600003cc16d40, k277 + 0x2046001116000446730016c7fff0ea9403d0bf00002d9797c341e61e600003cc1ed80, k262 + 0x788d001e600001d6d0000000000004beffffff86ea9fbc1e600006a53d615e00, 0x1e689a6cc0ba0de679bdb3204600081180008119e600f379800f4e6007987980799e600799e603d067844, 0x8000000080006010000014040200050102000084000000880000002040000004100080000040200000400800001002000002000080000401000004000800010002000020423185c26, 0x204702301ea08e04603cc799e601e679801e6799e600f379800f4e6007987980799e600799e603d067844, k319, 0x8000010000600060001004100204010400008004000080080000200040000400100080000040200000400800001002000002000080000401000004000800010002000020421085c26, k277 + 0x20461e52b60794e94df223c7fff0d00003c9a08000315467c690a5643c48624312180, k277 + 0x20463cb2b60f2cac8ee523c7fff0d00003c9270000315467c61721983c48624312180, k262 + 0x7970d01e604bf7970d000000000003cc797ffff8a3d0cc1e60f301d70cc97dca0, 0x800000004001002000000c080200030301000084000001080000000840000002100080000040200000100800001002000002000080000400200001002000010004000020421081c26, k276, k313, k318, k276 + 0xf300000000000000000000000000000000000000000000000, k262, k175 + 0xe0b0380fc0070fffc46040080c06040, k314, k175 + 0xe0b0380fc0070fffc46040180c06040], [], [], [], [], [k45, k180 + 0x620000000000000000203ffe0c4001f80, k45, 0x798079f98003d3a7388b081180081180008119e6003d39801e7e60079803cc1e63cc0f303cc3dc52964, k180 + 0xa2000000000000800020f800100002000, 0xf3000f4e604093a74023102300020460008119e6003d39803cde60079803cc1e63cc1e607983d59ea24, k180 + 0x2000000000000800020f800004001000, k56, k180 + 0x8000200000000001000, k56, k56, k72, 0x798000798003d3980000081180081180008119e60079f9801e7e60079807983cfcc00f300003dc44084, k72, k45, k292, k70, k293, k49, k49, k69, k70, k69, k70, k50, k50, k50, k70, k45, k291 + 0xb640002d900003cc79800000000005b20001e6000, k45, 0x7981e67980079fa730000fa98004458000fa99e60079f9801e7e60079803cc3cc3cc0f303cc3dc80c84, 0xf3005b3e60811fa74e601f530007b66000fa99e600f379803cde6007980f307983cc1e607983d5e0724, k56, 0xf3005b3e60811fa750461f530007b66000fa99e600f379803cde6007980f30798408deda8233d5e0724, k56, k56, k72, k181 + 0x9ffd1dff8780008000403b82148107d7f, k72, k45, k187 + 0x20fe1f0f86000100003cff843f81077ff, k51, k44, k51, k51, k67, k71, k67, k44], [0x79bcc0798f30079bcc00088b0007d4c00088b1e600f37983cc1e600f37983cc1e60f307980003cc2a85, 0x79bcc0798f30079bcc003db3003cfcc003db31e600f37983cc1e600f37983cc1e60f30798001ef8fd85, k80, k0, k80, k0, k2, k0, k2, k0], [k45, 0x10008806201200048100084004048020c4107922, k45, 0x798079bcc00f3f3f388b081180081180008119e6003d39801e7e60079803cc1e63cc0f303cc3dc52964, 0x2000880c201200048100104004100041001069a2, 0x1e6001ed9807d5b3f3f30102300020460008119e600f379803cde6007980f307983cc1e607983d5dca64, 0x20008800201200048100104004100040041069a2, k56, 0x20008800001200048100104004008040001069a2, k56, k56, k72, 0x798079bcc00f3f497fc7081180081180008119e6003d39801e7e60079803cc1f53000ffbfe3bdc52964, k72, k45, k70, k49, k49, k69, k70, k69, k70, k50, k50, k50, k70, k45, k299 + 0xb640002d900003cc00000000000005b200016c800, k45, k299 + 0x3cc00f3f300079800000000000000000b640002d900003cc0797ffc432fffe56c0057d0e0, k300, k56, k301, k56, k56, k72, k189 + 0xbffe1dff8780010000403b841981069ff, k72, k45, 0x20008800201204008100104004001040041069a2, k193 + 0x1ffff80000000, k189 - 0x1e1c0f87ffeffffc0027c007ef9601, 0x20000800000204008100104004020040801069a2, k193, k193, k193 + 0x4000100000000, 0x20000800000204008100104004000040001069a2, k51, k44, k51, k51, k67, k71, k67, k44], [k13, k201, k13, k202, 0x1008000201200048100104004100040041069a2, k56, 0x1200048100104004008040001069a2, k56, k1, k79, k1, k79, k1, k108, k49, k49, k106, k108, k106, k108, k50, k50, k50, k108, k13, k202 + 0x100003fffffffffff3ffff80000000, k13, k56, k56, k1, k79, k1, k79, k1, k294 + 0x799e6001f520d352049a2e73cffffe1a003c37500078128d001e233e219067fffff1c0, k51, k0, k51, k0, k2, k0, k2, k0], [k83], [k3], [k83], [k3]]⟩
private def g1100 : PLift (Goal 1 1 0 0) := ⟨solve1 [[0x20682204089e0], [0x20c82204609e0], [0x20682204089e0], [], [0x20482204109e0], [], [0x20482204109e0], [], [0x20c82204209e0], [0x20c0a204709e0, 0x20c62204609e0, 0x20c0a204709e0, 0x1e61e23b980001e60f6d3981e600001e67980f31e600f379800f4e6007a711a07b660007980003d433844, 0x20c12204609e0, 0x20c12204609e0, 0x20c22204609e0, 0x20c62204609e0, 0x20c22204609e0, 0x15000440a14000501001040040a80428010a9a2, k108, k273 + 0x11346000079433b40f868797e1be5fffff1bd4e003c4680077207c3b983bceea45803dd33f9f, k132, k64, k108, k64, k8, k88, k108, k88, k8, 0x20c42204609e0, 0x2c72204609e0, k108, 0x2c72204609e0, k38 - 0x10000, 0x8010100280901002100c64008020840400845e3, k38 - 0x10000, 0x1e603cc7980f31e6012fc03ccf30f300f300f4e616c8798003ea601e6079bcfcde6f3001e603cc21745, k70, k108, k70, k108, k90, k108, k90, k108, 0x20c42204609e0, 0x2c7a204709e0, k108, 0x2c7a204709e0, 0x3cc01e6f300799e6012fc3cc0f30fa99e600f4e6001ed985b9b6603cc03cfcc00f3f4e61e60798404c5, k64, k108, k64, k8, k88, k108, k88, k8], [0x20c82204209e0], [0x260a204089e0, k99, 0x260a204089e0, k132 + 0x100004000000000000000000000000, 0x440a204109e0, 0x440a204109e0, k61 - 0x20000, k111, k61 - 0x20000, 0x40a204009e0, 0x1040a204409e0, k99, 0x1040a204409e0, 0x440014000501001040040000400010a9a2, k108, k132 + 0x80000000000000000000000000, k38, k38, k70, k108, k70, k108, k90, k108, k90, k108, k316 - 0xe3cffe19ffff86807970d00000000000000000000007980001e5fff8a4c000000000, 0x104006600120401010008400410002004109922, 0x2010040202100084100114000420910804021e3, 0x8a4278079bcc04c2d39af7600020467980f31e600f379800f4e60079f9ad97b66000798079bd433844, 0x2010080202100084100114000420910804021e3, 0x20000100020010800200042000200004000800100020000800008001000200002000800001002000008008000010020000020080000010020000080800000100800000204210d6526, 0x3cc0012fc000f6cc000f30f4e6003ea6000f4e7e601e679801e7e60001e9cc007a73f3003cc97e4c1a85, 0x2e22204289e0, k102, 0x2e22204289e0, 0x104040040104004101001040040100404010a9a2, 0x4c22204309e0, 0x4c22204309e0, k63, k102, k63, k63, k87, k102, k87, k63, k108, 0x1dcd6500000f5df6fab28127236811187736826b28077712eca0001dcd66dcd65ee6b445c201772b2877360b359401dcddc35cf9aca03b9bb86b281dcda09aca01dce536b280ee6ee1aca00ee6b28077360b536165003bb7263a1c481d664ca001dcd6507735b1ebaa8f609f08, k132, k38, k38, k70, k108, k70, k108, k90, k108, k90, k108, 0x1e607987983cc1e600f30799e601e679803ccf31e600f379803cde6007987980799e601ed98003dd37b04, 0x260a204089e0, k108, 0x260a204089e0, k132, k63, k108, k63, k4, k78, k108, k78, k4, 0x2642204089e0, k105, 0x2642204089e0, 0x4442204109e0, k315 + 0xf2f1c30f300003cbfff95b000000000000000000000002d90000b640006a50000000000, 0x4442204109e0, 0x1e600f37983cc03cc0f30f31e603cc7980f30f31e600f379803cde600798f30079bcc01ed98003dd37b04, k66, k105, k66, k5, k78, k105, k78, k78, k108, k38, k38, 0x1e601e6f300799e6011163cc07990230f301e7e6001ed984ca82603cc03cfcc01e6f4e63cc07983faa5, k70, k108, k70, k5, k90, k108, k90, k108, 0x2642204089e0, k105, 0x2642204089e0, 0x40040804020101001040040000400010a9a2, 0x4442204109e0, 0x4442204109e0, k66, k105, k66, k5, k78, k105, k78, k78, 0x104006700120405010008400410102004109922, k108, k349 - 0xd4a0002d90000e3d00d49ffff95b000d4a000000000000000000000000000000000000000016c80, 0x3cc01e6f300799e6012fc3cc0f310231e601e7e6001ed985b9b660798079bcc01e6f4e63cc0798404c5, k63, k108, k63, k4, k78, k108, k78, k4], [0x20482204409e0], [0x2482204509e0, 0x8482204409e0, 0x2482204509e0, 0x3cc0f30f30f303cc16c80799e607987980799e600025f83cc1e60001f533cc0f30f300f31e60f32a85, k39 - 0x20000, k39 - 0x20000, 0x8482204409e0, k111 - 0x10000, k108, k111 - 0x10000, k48 + 0x30000, 0x20010400208460108100904002080841000855e3, k48 + 0x30000, k102, k108, k102, k108, k53, k53, k53, k47, 0x8482204409e0, k99, k50, k99, k50, k108, k50, k4 + 0x40000, k6, k6, k6, k4 + 0x40000, 0x10c82204609e0, 0x18c82204609e0, 0x10c82204609e0, 0xa15028440014000501001040040a80428010a9a2, k50, 0xf300003cc007a7300204600081180010231e600f379803cde60079800007983cc1e9cc003dd37b04, 0x40004040101001040040000420010a9a2, k50, k108, k50, k4 + 0x40000, k88, k108, k88, k4 + 0x40000], [0x20482204409e0], [k143 + 0x4000200808000080001f0000000005000, k143 + 0x4000204008000080001f0000000005000, k19, k19, k143 + 0x4000200008000080001f0000000005000, k143 + 0x4000200048000080001f0000000005000, 0x2442204409e0, 0x2452204509e0, 0x2442204409e0, 0x2402204009e0, k108, 0x8040004040101001040040000400010a9a2, k48, k48, k102, k108, k102, k108, k53, k53, k53, k46, k265 + 0x3cc00000efad80001e6000079619fffffffffffffffffffffffffffffc34007980000000000, k165 - 0x70001bffffff8ffffffffffffdff000, k165 - 0x600017ffffff0ffffffffffffbfe000, k165 - 0x4000100000000000000000000000000, k165, k165, k292 - 0x5ae4e9400e3d03c2fb801c7a003c3ee7ffff867fffe19fffffffffffc3405b10567fffff0c580, k70, 0x7981e61e9d398798f300204600081180010231e600f379803cde60079800f379803cded99e63dd74704, k48, 0x7980001e9cc00798f37981e61e607983cc0f31e600f379803cde60079bcc007a73001ed98003dd37b04, k48, k63, k70, k63, k63, k53, k53, k53, k46, k108, k48, k48, k102, k108, k102, k108, k53, k53, k53, k46, 0x1e600f379bcfccf30f300097e00025f800088b1e600f379803cde6007980079f9801e7ed9879bdd37b04, k70, 0x1e601e679bd398f30f300204600081180010231e600f379803cde60079801e67980799ed99e63dd74704, 0x200008040004040101001040040000400010a9a2, k48, k48, k63, k70, k63, k63, k53, k53, k53, k46, 0x10000004040000010400000100400000100008000600002000000200012100a2000800008002000020008000480060000280010004000040012800400040000400008010400a2727, k108, 0x3d398000f300204600081180010231e600f379803cde60079800007980001ed99e63dd37b04, k63, k108, k63, k4, k6, k6, k6, k4, 0x3cc0f30f33cc03cc0f37981e61e607987980f31e600f379803cde600798f30079bcc01ed98003dd37b04, 0x3cc0012fc000f6cc0016c80f31e601e67980f31e601e67983cc1e607981e63cc0798f301e607983cea85, 0xf300003cc3cc07980f37981e61e607987980f31e600f379803cde60079bcc007a73001ed98003dd37b04, 0x10000000500000002200000008400000010000880000004800080019000200022000800010002000160008000680020000400010004000100010000200078000400080004000a6ca7, k108, 0x1e6e571a80001e603cfcc0204600020460010231e600f379800f4e60079f9b52f9800007980f33d901b44, 0x40004040101001040040000400010a9a2, k63, k108, k63, k4, k78, k108, k78, k4]]⟩
private def g1101 : PLift (Goal 1 1 0 1) := ⟨solve0 []⟩
private def g1102 : PLift (Goal 1 1 0 2) := ⟨solve1 [[0x2020a204809e0], [0x20c32204089e0, 0x20862204609e0, 0x20c32204089e0, 0x20822204109e0, 0x20822204109e0, 0x20862204209e0, 0x20862204409e0, 0x20862204209e0, 0x1e60079f9803cde6003cc00f3079888b3cc07985b20fa9f9801e7e6007983cc00f3f3f33cfcc00f30a765, 0x20862204409e0, 0x2862204509e0, k95, 0x2862204509e0, 0x4862204609e0, 0x8100102002810040300e04008080861000855e3, 0x4862204609e0, k288 - 0x38f4000fe640d2b90d34ae879795ac33ea2affffc33fffe937ffc3033ff0ee6f30000cd007f, 0x8862204409e0, k82, 0x8862204409e0, k95, k82, k82, k82, 0x862204409e0, 0x20862204409e0, 0x2c72204789e0, k96, 0x2c72204789e0, 0x8862204609e0, k82, 0x8862204609e0, k96, k82, k82, k82, 0x822204009e0], [0x2020a204809e0], [k313 + 0xfa98000000000eb68798000241200007980000b63fffffffffffffe219db01be5ffc3b980000d80, 0x3b9b236fa259400001dcda09aca03b9bb86c8da82f594000007735940f5de88b3594773597b9ad8e6b2f73597b9aca000001dcd662a05f3dcd8b2f29680007aef40a00000ee6b28000218711a00007735a35de8c6d061b9aca00000773597b9acb0c388d00000ee6b639acc529c989, k154, 0xb5e13d461066729347847c73800005ba515dc1aff8e7b4784d6afa3e39d68f0a61d78f8e732c1d43007c000070cb2cdd37784cb953d791a4e0002d4b3003bfce0000168f08fbb8e11f1fb1e11f1ce000b4d283eb1b9c002d29597655bb047c74e8f09260511f1cf68f09ad5f47c73968f0bcac81f1ceb478530ebc7c73968f0bcac81f1ce2d1e1d39527c7385a3c5101adf1ce0b4799b7d97c119cd8b847c73800000b47b19a8571ce05a3c24981447c74347847d27f847c8a0f3616f8f1ce02d1e12a64647c73da4a4b9292be8285038c, 0x208008200200808050000c000201800040201a3, k285, k289, k183 - 0x1e00e3f038fc00078001e7e8403c0e97ff, k154, 0x2008080200201008050000c000201800040201a3, 0x1e67a7379800f3003cfcc0222cf307980f30f3097e0f344580005b20000f3222cf302d900007983cc3bc5, 0x108008200200808050000c000201800040201a3, 0x1e6001ed983cc1e60f4e60204600081187980f31e600f379803cde60079801e67980799e600f33dd74704, k316, k253 + 0xf286803ca1a00f28680000000, k154 + 0x7ffffffff7fffdff00003fe0000, k271 - 0xf300003cbffffffffffffffffffffffffffff0ee5ffc3b97ff0df300000000, k284 - 0x2d90000b640000f30000000000, k315 + 0xf300003cc0000f300000000000000000000000000000000000000000000000000000000, k288 - 0x7980001e600000000000000000000000000002d90000b640000f30000000000, k315, 0x80002002000080500004000000800080001a3, 0x1e600f379800f300003cc0222cf307980000f3097e16c87980799e601e63cc3cc03ccf300f30000003bc5, 0x3cfcc03ccf3003cc00f307983cc0000f3097e00007981e61e607980f30000f30f300f30000002a85, k253 + 0x3cb8680f2e1a01e58680000000, k272, 0x2080082002000080500004000000800080001a3, k284, k288, 0x80002002000080500004000000800080001a3, 0x1e67a7379800f3003cfcc0222cf307980000f3097e0f344580001e6000079a22cf300f30000f300003bc5, 0x80082002000080500004000000800080001a3, 0x3d39801e9cc001e9cc00f30798408de60f3097e03d04580f31e603cc1e6000fa992ffea6000f30a765, 0x79f9801e600003cc012fc0007983cc0f3097e03cc7986a51e607981e63cc0f30f301e60000002ea5, 0x3cfcc00f3003cfcc01e600008118000f3097e07987981e61e607983cc3cc0f30f301e60000003505], [0x20412204809e0], [], [0x20412204809e0], [], [0x20822204809e0], [0x20002204809e0], [0x20822204809e0], [k18, 0x14400510204000501001040040a80408010a9a2, k18, 0x10400410814000501001040041000420010a9a2, 0x10400410004000501001040041000400010a9a2, 0x2a2a204209e0, 0x20000800080002008700008001000010002000200010010c0002000100004000200800001002000008008000430020000040001004000004010000010043000020008000400ceca7, 0x2a2a204209e0, k18, 0x224a204409e0, 0x8000000028000000080080000280200000080000000800002001000000022000800000802000008008000010020000020000100008000400080001000100080000204210a6426, 0x224a204409e0, k96, k58, 0x2010000004020000020100000020100010000100100008000100008c004000200800000802000102008000008020000020000204000000400200002040800002002000118b6b27, k58, 0x3d39800f4e6001e9cc7980799e610233cc1e7e600f3798408de600f300f6cc003dc230079bcc2264c5, k94, k95, k94, k96, k95, k95, k95, k96, k18, k268, k18, 0x2a2a204209e0, k267, 0x2a2a204209e0, k18, 0x224a204409e0, 0x224a204409e0, 0x20400810004000901001040040000440010a9a2, 0x10440010014000501001040040010400410a9a2, k127, 0x20440010024000901001040040020400810a9a2, 0x79f9801e7e6003cfcc7980799e611163cc1e7e600f3798408de600f300f6cc003dc230079bcc2264c5, k126, k125, k125 + 0x2000080000000, k125, 0x208008202020080410010400444080100c071a3, k128, 0x20800820204008041001040044808020140b1a3, k59, k0, k59, k0, k76, k0, k76, k0], [0x20042204809e0], [0x2452204809e0, 0xc862204089e0, 0x18042204609e0, 0xc862204089e0, 0x8042204109e0, 0x210004208046100810081c000208860100805e3, 0x8042204109e0, k273 + 0xf4e5ffe1633ffb489f9800f20cf867fffffe19ffffc33fffe94730b643cc00007983cc1e720, 0x18042204209e0, 0x8042204009e0, 0x18042204209e0, 0x18042204609e0, 0x8042204409e0, 0x8042204409e0, 0x8042204409e0, 0x8042204409e0, 0x2452204809e0, k275, 0x2080082040009008100014000601800040201a3, k275, k166 + 0x27eff80002000000d068001a05000, k166 - 0x100800000000000000000000000, k166 - 0x1007fffffffffffffffc0000000, 0x2080082040201008100014000440801008051a3, 0x2080082040001008100014000400801000001a3, 0x20800820404010081000140004808020100d1a3, 0x4862204809e0, 0x4862204809e0, 0x8042204809e0, k0, 0x8042204809e0, k0, 0x10002204809e0, k0, 0x10002204809e0, k0], [0x20042204809e0], [k253, 0x25f8000b67cc035373799e601e679879888b1e600f379803cde60079bcc007a73001e679803dd37b04, 0x1e7e600b640002dae60111600044587980f31e600f379803cde60079801e67980799e600f33dd74704, k19, k143 + 0x8020000800008000200000200005000, k19, k146, 0x360fa6cfec0010632463fb00568a2fec00000ad29ffb000000c34ba18fec0013171f63fb2b4a8553f6000002df3ab0002b3fbacfec0acfec2b6aefb0002b3fdb3fb0ad09934fadbb2b3fb000015a084fec000acfeeb3fb0002b3fbacfec0000ad0173fb0000acff6cfec0000acfec02b3fb000567f6acfec02b3fb567f6000acfecacfec0002b3fbacfec002b3fb0acfec002b55658da4205a12a, k9, 0x25f8000b67cc0353733cde600f379879888b1e600f379803cde6007987980799e601e63cc03dd37b04, k254, k10 + 0x40000, 0x2452204509e0, k10 + 0x40000, k9, k96, k42, 0x3d39801e9cc001e9cde60f307984014660f31e60f344580011160003cc7983cc3db3f303cc3cc28d65, k42, 0x3d39801e9cc001e9cde60f307983db4e60f31e60f344580011160003cc7983cc1f53f307983cc28d65, k94, k41, k94, k96, k43, k43, k43, k41, 0x798f30222c0004bff30097e00025f87980f31e600f379803cde6007980079f9801e7e60079bdd37b04, k164 + 0x8000000000000000008000078000000, k271, k19, k19, 0xfd55942ca0f225c30b283bb89765000430f11ab280a5ca3b7cdb9bb86b28000fd51da81dcda09aca00ee6ee1ad8e6b6411ffcf9aca01dce536b281dcda09aca07736826b28077394daca00ee6b2bb9aca3b9ad8e6b2bb9ae7cd650ee6b36e6b28ee6b639aca1deb7666e57f28, k9, k277 + 0x1ed98033606788d001e1b99498fa97fff1bf340038f400078941ab7cdc6aee63528011163bf, k164, k10 + 0x40000, 0x2452204509e0, k10 + 0x40000, k9, k274, 0x208008208000a010100014000601800040201a3, k274, k166 + 0x8040041000000, k166, k166 + 0x40000000, 0x20800820802020101000140004408010080d1a3, 0x2080082080002010100014000400802000001a3, 0x2080082080402010100014000480802010091a3, k44, k0, k44, k0, k76, k0, k76, k0]]⟩
private def g1103 : PLift (Goal 1 1 0 3) := ⟨solve1 [[k32], [0xcc82204089e0, k97 + 0x20000, 0xcc82204089e0, k60 - 0x70000, k60 - 0x70000, k97 - 0x20000, k91 - 0x10000, k95, k91 - 0x10000, k92 - 0x20000, 0x2400048008190100300964002020840400815e3, k92 - 0x20000, 0x18822204409e0, k93 - 0x20000, 0x18822204409e0, k95, k93 - 0x20000, k93 - 0x20000, k93 - 0x20000, k95, k97 - 0x20000, k91, k96, k91, k277 + 0xe1eaf33807a502d16bcbf1641403c83400078905283ccd4a00035283cd11600, 0x18822204609e0, k93, 0x18822204609e0, k96, k93, k93, k93, k96, k97, k97, k97, 0x4200000002100000021000000021000c0042802200000001200028001c00000018000600320000000c800000036000020004000600210000a000100040000400080047802fe327, k96, 0x4200000010800000021000000021000c004200220000000800020800100000001800060022000000048000000220000200040006002100008000400040000400000044002fff27, 0x4008100004040101001040040000400010a9a2, k92 - 0x10000, k92 - 0x10000, 0x18822204609e0, k93, 0x18822204609e0, k96, k93, k93, k93, k96], [k32], [k255 + 0x7978681e5e1a0797867fffffffffffffffffffffe2197ff8865ffe21980000000, 0x3ea60011160003ea679800097e000445800097e00016c83cc1e60003cc0b6400088b00007983cc2a85, k271 + 0x1e5cbcb7961a01e586800000000000000000000000000000000000000000000000000000, k255, k308 + 0x1e61d6e2fc1e43851490d213b898640000d4a000343500075b4ef3b983bcd0016c7c44f763f, 0x3cde6012fc1e617d960204600081180010231e600f379803cde6007981e607987981e61e603dd74704, k286, 0xf300003cc3cc1e60f307981e61e607983cc0f31e600f379803cde6007981e607987981e61e603dd37b04, 0x1e6f3007d4c1e617bb00f4e6003d398007a731e600f379803cde6007981e607987981e61e603dd37b04, k174 - 0x2010080000010000401fffc80402000, k174 - 0x10000000000000401fffc80000000, k276 + 0xeb67fffe19ffcc0764df10cbfff0d79800ed4e0000000003a67ea6e93f980001d6d00000060, 0x3ea60011160003ea600000079800f307980097e00007980001e600f301e60001e6f3001e6000002a85, k262 + 0xf2ffffe1a1e4fddaeaae84f51fdd797f58d1a040939800f0a43dffc1e63cde7d7c316c7ca0, k175 - 0x7f9ffef7fffffbefffffffaf03f3f9fc0, k175 - 0x7f9ffee7fffffbefffffffaf03f3f9fc0, k256, k174 - 0x1f1007c000010000402000080402000, k271 + 0x1e5cbcafffffffffffff868f30000000000000000000000779a001de68003bcd00000000, k174 - 0x1e10078000010000402000080402000, k287, k288 + 0x1e42197fffffffffffff86f97fffffffffffffffffffffcad7fff2b5fffe56c000000000, k174 - 0x2010080000010000402000080402000, k174, k174 - 0x2010078000010000402000080402000, k246, k174 - 0x1f0007bffffffffffdffffffffe0000, k247, 0x44580011160003ea600f30079bcc79803cc097e00985983cc1e6007983cfd398f3f3003cc079932d45, k174 - 0x2000000000010000000000000402000, k174, k175 - 0x7f9ffef7fffffbefffffffaefff3f9fc0, k174 - 0x78000000000000000000000000, k175 - 0x7f9ffee7fffffbefffffffaefff3f9fc0, k248], [k39], [], [k39], [], [k60], [k112, 0x18832204089e0, 0x10062204609e0, 0x18832204089e0, k75 - 0x70000, 0x20400408002118042100074000208840100805e3, k75 - 0x70000, k308 - 0x799e5ffffc433000f20d07c5900000b640004bf00002d9797c341e61e600003cc1ed80, 0x10062204209e0, k75 - 0x40000, 0x10062204209e0, 0x10062204609e0, k75 - 0x40000, k75 - 0x80000, k75 - 0x40000, k75 - 0x40000, k112, 0x37c5fc43a740238319c439a0460002046799f531e600f379800f4e60079801e67980798798079bd433844, k187 + 0x8000200ffffc020000, 0x3c85223b9bdc23830f8ff9a04600020467990231e600f379800f4e60079801e679801e67980f33d433844, 0x80040001000800002001000002001000000100400000408000001000080004010080000000a000000408000001020000000200084000001010000002040000002000400020a3b27, k294, k326, k187, k294 + 0x5d060119718000002e83007d5069a0b77a9fd4c00, k187 + 0x200008040000f8a05000, k187 + 0x400010080001f920d000, k92, k92, k75, k0, k75, k0, k2, k0, k2, k0], [k60], [k31, k91, k31, k37, 0x800020000014000501001040041000420010a9a2, k37, 0x10400550014000501001040041000400410a9a2, k57, k111, k57, k1, k74, k1, k74, k1, k96, k58, k58, k295 - 0xf300001e60000000003d3b6607b66000f11a0050faf000001de680075b8a660b76b7e8b400, k94, k95, k94, k96, k95, k95, k95, k96, k31, k91, k31, k37, k37, k57, k111, k57, k1, k74, k1, k74, k1, k305, 0x2020080800201008410000c000601800040201a3, k305, 0x1000800008008000020008000040010000001008000008000400020101000040200800000202000000808000002920000000400104000001010000001040200002000800040adca7, 0x1e63cc0798f300f31e6001e60f307a76cc0f4e7e6001ed98008a960003ccf6cc003db4e60798798404c5, 0x20200808002010084100004000400800080001a3, 0x20400808002110084100414000480d01010081e3, 0x20400808002110084100414000480d02010081e3, k59, k0, k59, k0, k2, k0, k2, k0], [k77], [k3], [k77], [k3]]⟩
private def g1110 : PLift (Goal 1 1 1 0) := ⟨solve1 [[k227 + 0xff003fc0000000001ff0fffc4000000], [0x80000000200010000800040002000100008000200020000800080001000200002000800002002000008008000010020000020000000020000000080400000100180000204210e6426], [k227 + 0x2ff003fc0000000001ff0fffc8000000], [], [], [], [], [], [k228, k234 + 0x7f0007bfffffffffffeffffc0000000, 0x1000140200024000901001040040100404010aba2, 0x1000240200044001101001040040100404010ada2, k237 + 0xfe001f7fffffffffff8ffffc0000000, k229 + 0x1001e0017fffff80000007fe01fffef80, k232, k226, k235 + 0xc00030000000, k151 + 0xf00000000000000000f0003c000000, 0x804008200804020101001040040100404010a9a2, 0x20100a00124000901001040040100404010aba2, k134 + 0x1000040000000, 0x40201201004001101001040040100404010ada2, 0x80402201004002101001040040100404010a9a2, k186, k118 + 0x1000040000000, k195 + 0x80001fffffffffff000, 0x2000020001010008400401002040109922, k216, k237 + 0x1003de01f7fffff7fffff8ffdfbfffef80], [k331 + 0xb63ffe19fa4e01e60000000b6400000000003d0befffe937fe93800000000540, k331 - 0x1e605b1867ffffffff49bffffffffffc34000000000016c7ffffffffac0, k313 + 0x8117ffffffffff86bcc0000f8b186bd3980000b6400000000000001e605b10d00075f0c00103080, 0x1e6001ed983cc1e60f3000f4e6003d398007a731e600f379803cde6007987980799e601eda7303dd74704, k151 - 0x1f0dffc3fffff7fffff80fdfffffef80, 0x8200104004101001040040800400010a9a2, 0x24100a00104004101001040040800420810aba2, 0x40200104004101001040040800400010a9a2, 0xf30798408c001023001e7e60079f9801e6f31e600f379803cde600799e60079f9801ed9bcc3de39e04, 0x3cc1e60f6cc001f53001e7e60079f9801e6f31e600f379803cde600799e60079f9801eda7303dd74704, k184, k210, 0x20180820010400410100104004080040c010b9a2, k184, k354, k210, k354, k225, k151 - 0x1e0dff83fffff7fffff80fdfffffef80, 0x8200204008101001040040800400010a9a2, 0x24100a00204008101001040040800420810aba2, 0x40200204008101001040040800400010a9a2, 0xf30798408c00102300799e601e679803ccf31e600f379803cde60079bcc007a73001ed9bcc3de39e04, 0x3cc1e60f6cc001f5300799e601e679803ccf31e600f379803cde60079bcc007a73001eda7303dd74704, 0x10180420020400810100104004080040c010b9a2, k212, k197, k197, k212, k120, 0x1e60026ae400f4e6001e9d02721e607983cc1e7e60079f984273e600f303cfcc00f409c81e61e60f5ea5, k134, k184, k118, k195 + 0x800020700003ffff000, k118, 0x800020200804020101001040040000400010a9a2, 0x80080000300210000c1084000300200010040000040800000101000308402000800000402000008008000010020000020002000004008000080c2100010208420020421086426, k152 + 0x78001dffff8007e0f0003c201000, 0x1000800011eeee00027bbb80005000000100800001008000002010003dddc2000800000802000008008000010020000020001000008010000080f77700103dddc00204210a6426, 0x1000080010100e000204010000410000010008000100080000200100021c002000800000802000008008000010020000020010000008100000080f0000010201c000204210a6426, 0x1e601e6f300f31e6020463cc0798fa98f301e7e6001ed984ca82603cc03cfcc00f3f4e61e607983faa5, 0x1e6f30079800007a730b641e607981e6b640f31e600f379800f4e60079f98007b660007980003d433844, k326, k312 - 0x2d90f2ffff49bfffe939e5ffff95af867ffff49bffffffffffc3400000000001741800003cbac0, k223 + 0x8000200000008000200000000001000, k278 - 0x1e600000001e605b1867ffffffff49bffffffffffc33fffffe1a0016c81e5fffffac0, k153 + 0x78001dffff800fe0f0003c201000, 0x3cc03ccf300f31e60222c3cc0f30fa99e601e7e6001ed985b9b66079803cfcc00f3f4e61e60798404c5, k326, 0x12000480002002100004010010800400001a3], [k228 + 0x40000000, k237 + 0x7e00077fffffffffffa000000000000, k227 + 0x20000004000000000200000040000000, k223 - 0x1fbfffffffffffdff001f80000080, 0x1000240200044001101001040040200408010ada2, k229 + 0x600018000000000001800060000000, k232 + 0x40000000, k225 + 0x2000080000000, k230 + 0x200f0007c000000000200000040000000, 0x11000600204000501001040040200408010a9a2, 0x804008200804020101001040040200408010a9a2, 0x21000a00204000901001040040200408010a9a2, k134 + 0x2000080000000, k186 + 0x40000000, k118 + 0x2000080000000, 0x200008200004008101001040040200408010a9a2, 0x2000020001010008400401002080109922, k216 + 0x1000040000000, 0x104007300820661010008400401002080109922, 0x804008200804060101001040040200408010a9a2, 0x20400a00084048101001040040200408010a9a2, 0x41001200204060101001040040200408010a9a2, 0x408023e010207c1010008400401002080109922, k188 + 0x2007e1f5f8e000080003c0f8207810977f, k324, 0x204008200804060101001040040200408010a9a2, 0x4000202000020401010008400401002080109922, k237 + 0x7e001f7fffffffffffa000000000000, 0x11000600204048101001040040200408010a9a2, 0x804008200804060101001040040200408010a9a2, 0x10800a6010204c1010008400401002080109922, k324, k179, k213 + 0x5c00000080001f9fffe80001000], [k151, 0x8200014000501001040040000400010a9a2, 0x20100a00014000501001040040020400810aba2, k133 + 0x100004000008000200000000001000, k180 + 0x20200000008000000002007fe040003f80, 0x10008820201200050100084004030020c0109922, 0x2000120005010008400400002000109922, k209 - 0xf0003bfffff7fffdfffffffffff000, k120 + 0x80000000000000000000000000, k133 + 0x80000008000200000000001000, 0x32294e124f145f6a9d4230118c548fe9c32116fad81915d3e973fa70c845beb60644ac64d064913148853419ecafb95833151880ae6b60644ac64d0648fa01d6c0000647cef9b1897aa167b103b845def49fdb9ed074795d81912b1940a27cb1a8241f403bad1ee563ad5b1343e85801912b193419270a5d8d68324af264e8686473785efb6e53037fea077ce1602ae57584109f67a0208e5632683247d00eb60000c8958e2b37ab281cd16807614af1113534f42fbd896c0c8958ca0513e58d4120fa01f037029e3b166a909a686fada2cbe2683279f571dc8356a264762deaca07345a01d6cc89592deb8f6c4683d201d78895f0e4d2e21ca2d9ea0920e5204e9a3ccef864dce69b12bf58464d386e5d2859e47d19fe11934e1b974a1679838b0125064c1c5809283247d011d8563330c7d46a1b4e39145d1842f327aead7dcc8462300c64dcede869be351f467f8464d386e5d2859e47d00eb60032edf8b31d310ef4ef3fa56358a887a3840fdd00eb600c8959923655b9b11f68284ba8bf075fe6be10b08c142cf23e8cff08c9a70dcba50b3c8fa1ae9719341923e8075c912be1c9a5be58e41550b3c8fa0e6018c9a0c91f40411cac650289f2cce53ce1d2e11abc73db5651cacde942cf23e808ec2b19341923e8077412b4b597c4bfc56f1350483e807bf4ac64d096b50343ef26d6c191346a623e2702e353005d5, 0x3cc0000f6cc001f5300001e601e67980798f31e600f379803cde60079800007980001e60f303dd37b04, 0x105804200b04008101001040040b00404010b9a2, k214, 0x205008200a04008101001040040a00408010a9a2, k116 + 0x80000008000200000000001000, k214, k316 + 0x1e60000797f868f2ffffffffffffffffffffff867fffe1a00075b4000000000, k151 - 0x1ffffc03fffffffffff0100000000000, 0x2010040402100084100114000420910804021e3, 0x88b5b207983cc4bf079af7600020467980f31e600f379800f4e60079f9ad97b66000798079bd433844, 0x2010080402100084100114000420910804021e3, 0xf318ae0f30f30798f30c571e607981e67980f31e600f379800f4e6007a54a007b660007a73003d433844, 0x108806201020041010008400401002044109922, 0x904808200104004101001040040100424010b9a2, 0x20800a00104004101001040040100400810b9a2, 0x100840200104004101001040040100404010b9a2, k186, 0x804824200104004101001040040100420010b9a2, 0x10080822010200410100084004010020c0109922, k186, 0x804820200104004101001040040100420010b9a2, k120, 0x20000a00004000101001040040000400810a9a2, k134, 0x100004200004000101001040040000404010a9a2, k118, 0x200008200004000101001040040000408010a9a2, k118, k217, 0x1e600f37983cc1e60f300799e601e679803ccf31e600f379803cde6007987980799e601ed98003dd37b04, k151, k120, 0x20000a00004000901001040040000400810a9a2, k134, k186, k118, 0x200008200004008101001040040000408010a9a2, 0x2000020001010008400400002000109922, k217, k151 + 0x3f000fc000000000000000000000000, 0x20100a00404010101001040040020400810aba2, 0x2004020101010008400400002000109922, k209 + 0x30000c0000008000200000000001000, k152 + 0xf8003dffff8007e1f0007c402000, 0x200100001010800002040000004100000200100001000800002001000380002000800001002000008008000010020000020002000010010000080806000100018000204210c6426, 0x1e601e6f300f31e6020463cc079909c8f303cde6001ed984ca82603cc03cfcc01e6f4e63cc07983faa5, 0x400640001001000002000000002019000c800200000000100010000400320002000800002002000001008000004020000020084800020002000010848000040080000201090f9926, 0x222c00088b0001f5301e6f300000f301e7e600007981e61e6079803cc0000f3f3003cc000002a85, 0xf31c7a0f30f30798f30e3d1e607981e67980f31e600f379800f4e6007a63d007b660007a73003d433844, k151 + 0x3f001fc000000000000000000000000, 0x8200804020101001040040000400010a9a2, 0x20100a00804020101001040040020400810aba2, 0x40200804020101001040040000400010a9a2, k188 + 0x2003e1f1f8e000080003c0f8203810977f, 0x200804020101001040040000400010a9a2, 0x204008200804020101001040040200408010a9a2, 0x2004020201010008400400002000109922, k217, k151 + 0x400000000000010000000000000, k153 + 0xf8003dffff800fe1f0007c402000, 0x3cc03ccf300f31e60222c3cc0f310231e603cde6001ed985b9b660798079bcc01e6f4e63cc0798404c5, 0x12000480002004100004010020800800001a3, 0x408c000f4e600222c0000f307981e603cde600007981e61e60798079bcc01e6f3003cc000003505], [k151 + 0xff003fc000000000003f000fc000000, k233 + 0x1c0e020380800000000003c000f0004000, 0x20100a01004040101001040040400410010aba2, 0x40201201004040101001040040400410010ada2, 0x1004020201004040101001040040400410010a9a2, 0x404022110020401010008400404002100109922, 0x1000080600014000501001040040400410010a9a2, 0x1000100a00024000901001040040400410010aba2, k220 + 0x20000204008000080001f3fffd00005000, 0x1000201200044001101001040040400410010ada2, 0x1000402200084002101001040040400410010a9a2, 0x1000804200104004101001040040400410010b9a2, k220 + 0x20000200008000080001f3fffd00005000, k233 + 0x1c00020000800000000003c000f0004000, 0x1004020200804020101001040040400410010a9a2, k185 + 0xf0003c00000000002030000c0000000, k220 + 0x20100204008000080001f3fffd00005000, k196 + 0xe00038000000800020200007ffff000, k186 + 0x30000c0000000, k118 + 0x4000100000000, k197 - 0x3ffff80000000, 0x2000020001010008400404002100109922, 0x2004020101010008400404002100109922, 0x2004020201010008400404002100109922, 0x4040203010020401010008400404002100109922], [0xf300f3408c001023000097e00025f800088b1e600f379803cde6007983cc0798f301ed9f983dd37b04, 0xf303cc408c001023000204600081180010231e600f379803cde6007983cc0798f301eda7303dd7c084, 0xf30798408de610230003ea6000fa98003db31e600f379803cde6007983cc0798f301edd4c03de39e04, 0xf31e604093981023000f4e6003d398007a731e600f379803cde6007983cc0798f301ee11803dd74704, 0xf3f30040caa6102300799e601e679803ccf31e600f379803cde6007983cc0798f301f1a0c03dd37b04, k284 + 0x2045fff86838f4000e3d00408bffffffffffffffffffffffc70bfff1c30009bac000000000, 0xfa98004273e6102303cc1e60f307981e60f31e600f379803cde6007983cc0798f301f1a0c03dd37b04, 0x3cc00f3f6cc001f53000097e00025f800088b1e600f379803cde6007987980799e601ed9f983dd37b04, 0x3d39800f8b9981f5303cc1e62d907980798f31e600f379803cde6007987980799e601f1dd803dd37b04, 0x3cc03ccf6cc001f53000204600081180010231e600f379803cde6007987980799e601eda7303dd7c084, 0x3cc0000f6cc001f5300001e61e607987980f31e600f379803cde6007987980799e601ed98003dd37b04, 0x3cc0798f6cde61f530003ea6000fa98003db31e600f379803cde6007987980799e601edd4c03de39e04, 0x3cc1e60f6d3981f53000f4e6003d398007a731e600f379803cde6007987980799e601ee11803dd74704, 0x3cc97e0f6cc001f53003cde60079f9801e6f31e600f379803cde60079879807a91601ed98003de67a64, k288 + 0x4457fff0d06a50001a93ff8a4bffffffffffffffffffffffcad7fff2b60009f78000000000, k288 + 0x4457fff0d06a50001a94004457ffffffffffffffffffffffcad7fff2b60009f78000000000, 0x3d39800f8b9981f5303cc1e60f307981e60f31e600f379803cde6007987980799e601f1dd803dd37b04, 0x10000040041000100104000600430001000084000000280000000900000002200080000040200000800800001002000002000200000400800008082100010208400020421086426, 0x800000810000002020000008020000020000900000010400000020002400024000800002002000010008000240020000080008000040100000100200040000200000010000a3b27, 0x80000401010008002040012005f0002000084000001080000002100000004200080000040200000800800001002000002000080000401000008082780010205e00020421086426, 0x2000100010010c00020043002180100000020100000100800000201000000402000800001002000008008000010020000020020000010100000080e00000103800000204210c6426, k181 + 0x1c0e070780010000603c000f0402000, 0x1e60f3079c08c0f3f307981e61e607987980f31e600f379803cde60079bcc007a73001f164003dd37b04, k189 - 0x30180b87ffdffff3fc3fff0fbde000, k244, k189 - 0x401f8f87fffffffbfc3fff10000000, k189 + 0x1c0e070780010000403c000f0402000, k245, k189 - 0x401f0f87ffeffffbfc3fff10000000], [k151 + 0xff003fc000000000003f001fc000000, 0x4c2610020401010008400404002200109922, 0x10080a050020401010008400404002200109922, 0x402010020401010008400404002200109922, 0x40201201004040101001040040800420010ada2, 0x80402201004040101001040040800420010a9a2, k185 + 0xf0003c00000000002030001c0000000, 0x804422100120005010008400404002200109922, k214, 0x80402200024000901001040040800420010a9a2, k195 + 0x3fff900000080002070001bffff000, 0x10084c2600420021010008400404002200109922, k218 - 0x30001bffffffffffdfcfffe40000000, k119, k212, k119, k136, 0x1008082410020401010008400404002200109922, k209 + 0xfff0dffc40000000001fbffdfffffff80, k116 + 0x80000008000208000200001000, k209 - 0xe00037fffff7fffdfffffffffff000, k186 + 0x30001c0000000, k119, 0x10080c2601020081010008400404002200109922, 0x2000020001010008400404002200109922, 0x2004020101010008400404002200109922, 0x2004020201010008400404002200109922, k209 + 0xf0003c0000008000200000000001000], [k265 + 0x3cc0000f2cad80001e6000079619fffffffffffffffffffffffffffffc34007980000000000, 0x10080401400050100404000080802000001a3, k291 + 0x3cc0000d0b5a016c80005b200007980000b640002d900003cadf6fffc37cc077a9300cd0800, 0x3cc1e600007983cc1e63db3003cfcc003db31e600007983cc1e600001e63cc0798f301e60000002a85, 0x10080400400010100004000080802000001a3, 0x408c000f307981ed980001e679803cde61e600f379803cde600003cc3cc0f30f301e603cc1e9505, 0xf3003cde600f379801e6001e600081183cde61e600007980001e60079bcc3cc0f30f301e60000003865, k181 + 0x1c0e070f80010000607c001f0402000, k299 + 0x3cc0000f3000016c80005b200007980000b640002d900003cc01e5ffc3b98077b8600d14d80, 0x10000400000010100004000080802000001a3, k189 + 0x1c0e070f80010000407c001f0402000, 0x1e6079879bea60f3f300f31e603cc7980f30f31e600f379803cde600798f30079bcc01ee8b003de2ab04, 0x10000440001010100004000080802000001a3, 0x10000400002010100004000080802000001a3, 0x10000480002010100004000080802000001a3, k189 - 0x30180b07ffbfffebf83ffe0fbde000, k244, k189 - 0x401f8f07fffffffbf83ffe10000000, k189 + 0x1c0e070f80010000407c001f0402000, k245, k189 - 0x401e0f07ffeffffbf83ffe10000000, 0xf307983cc5b20798f307981e61e607987980f31e600f379803cde60079bcc007a73001f164003dd37b04]]⟩
private def g1111 : PLift (Goal 1 1 1 1) := ⟨solve0 []⟩
private def g1112 : PLift (Goal 1 1 1 2) := ⟨solve1 [[k228 - 0xf0003c000000, k234 + 0x8000000000000, 0x1000140200014000501001040040020400810aba2, 0x1000240200014000501001040040040401010ada2, k237 - 0x100003fffffffffff7fffe80000000, k229 + 0xffedfffbfffff7ffffffbfdfffffef80, k227 - 0x1ffdfffffffff7fffdf0ffe03bffef80, k230 + 0x200000000000000, k223 + 0x100004000008000200800000001000, k234, k13, k99, k13, k121 + 0x100004000008000200000000001000, k34, k34, 0x840a204209e0, k34, 0x840a204209e0, k1, k79, k1, k79, k1, k25, k98 + 0x20000, k25, k36, k36, k61, 0x14a0a204409e0, k61, k79, k79, k79, k79, k7, k33, k99, k33, 0x3d39800f4e6003d39f9801e60f3798ba0c1e7e600025f83eaf7e00798f35d06f30f300f32047025a85, k40, k40, k62, k114, k62, k1, k79, k1, k79, k1, k237 + 0xfffedfffbfffff7fffffbffe17fffef80, k12, 0x1ed9801e7e6001ed9f9801e60f33cc9bac1e7e600044583eb71600799e64dd6798f301e6111688da85, k12, 0x3d39800f4e6003d39f9801e60f33cc9bac1e7e600025f83eaf7e00799e64dd6798f301e6111688da85, k55, k55, k1, k79, k1, k79, k1], [0x1e61e23b9800f4e60f30f11be607981e601e6f31e600f379800f4e6007a711a079f9800799e603d433844, k235, k235 + 0x400010000000, k30, k106, k30, 0x205040040804008101001040040100404010a9a2, 0x4e62204209e0, 0x4e62204209e0, k69, k106, k69, k106, k89, k106, k89, k106, k223 + 0x80000008000208000000001000, k30, k106, k30, 0x804040100804008101001040040200408010a9a2, 0x4e62204209e0, 0x4e62204209e0, k69, k106, k69, k106, k89, k106, k89, k106, 0x1e60079f9801e7e60079800f30f3088b3cc07991160fa9f9801e7e6007983cc00f3f3f33cfcc00f30a765, 0x2d6a204409e0, k50, 0x2d6a204409e0, k50, k107, k50, k50, k89 + 0x20000, k107, k89 + 0x20000, k50, k159 - 0x3de1c078703fff07ffc1f97bde3f15801, k50, k166 - 0x1c6010180000030fffc4188ce202ff841, 0x8ac730710992f048cfbd9d99cc1c4264bc1233ef6766723048a3ebc75e2d639ac7230489ea2b1c8c124a51c8c1228be3ab8395c72d6391835a82460913d8ac730710992f048cfbd9d99c8c1228faf1d78b58c5158ed0d036d489e800001158e460915fb3765117d8095f5b40df44f740aad21b3c858e460913d22b1c8c1452bc8c1227e5639182450558e46091cc1d5c1cae7ca391824516b1c8c1228b58e460913d0008ac72306b5048c1227a93739534d6dcb91824539639182457ec7230489e81158e46092528e460a295e460913d01158e460d6a0918244f400456391939dd860913d008ac72308e02118244f400456391939dd860913d01158e460d6a0918244f40456391835a82460913d0008ac72349ed798244f4001158e471ea2160913d0022b1c8c578b318244f40004563932fd4e95e0919f7b3b339182cfbb230489e801158e461af77b8395c6ea2b1c8c124a51c8c1227a1158e463d1e7d21b3b7045639182cfbb230489e81158e460b3eec8c1227a0022b1c9d6b0c45f4ce82453963918267a5c8c1227a8ac72304ac99c8c1227a01158f17978af2cb478c06f4a418ecb2, 0x3ea58683dc4161e617bac5260b641e62046f31e600f379800f4e6007a72c34798798079db203d901b44, k50, k108, k50, k50, k90, k108, k90, k50, k223 + 0x80000008000208000200001000, k143 + 0x200200808000080001f0000000005000, k108, k164 + 0x4000007ffffffffffffffffff8000000, k70, k108, k70, k108, k90, k108, k90, k108], [k227 + 0x40000000001ff0fffc4000000, k237, k227 + 0x200000040000000001ff0fffc8000000, 0x1000240200024000901001040040040401010ada2, k229, k230 + 0x4000000000200000000000000, k229, k230 + 0x200000004000000000200000040000000, k223 + 0xe00080000000001ffffe3ffffff80, k25, k98 + 0x20000, k25, k36, k36, k61, 0x14a0a204409e0, k61, k79, k79, k79, k79, k7, k33, k99, k33, k40, k40, k62, k114, k62, k1, k79, k1, k79, k1, k237 + 0x180000000, k12, k12, k55, k55, k1, k79, k1, k79, k1], [k315 + 0xf300001e600000007980001e5ffffffffffffffffffffffffffff0d797fc35e5ff0d7980000000, 0x1f53000b640001e60f3097e00025f87980f31e600f379803cde60079c45807a73001e679803dd37b04, k159, k265 + 0x3cc0000000001e6000079807961a0000000000000000000000000000ef34000798000000000, k167 - 0x1ff80803ffff7fffdfeffffbfe0000, 0x1010040400201008050000c000201800040201a3, k159, k192 - 0x1e1f3f87c00078001e3e840fc0e77ff, k137 + 0x800020100004020000, k203 - 0x1f7fffe3f00003fe0000, 0x110008400200808050000c000201800040201a3, k208 - 0x3f7fffe7f001fbfe0000, k313 + 0x4457ffffffffff869e600007f3200007980000b63fffffffffffffe3865b02197ffc43300045300, k316, 0x2046000bdd8002046f3081180025f879888b1e6003d39803cde600798f3001e9cc01e6f3003d1d26c4, k159 - 0x800000000800020100004020000, 0x7b6600222c0003cc3cc111600044587980f31e600f379803cde600798f30079bcc01e6f3003e148084, k315, k137, k137, 0xf307983cc3cc07987981e61e607987987980f31e600f379803cde600798f30079bcc01e6f3003dd37b04, k159 + 0x1f80000001f800803f000fc806000, 0x79f9801e6000079800f307984bf1e60f3097e16c87981e61e607981e60000f30f300f30000002de5, k204, k137 + 0x20000804000100000000, k204, k208 - 0x1ffff804000100000000, k277 + 0x1e60001c7dcc0f3000035194971497fff1bf340038f400078c942b7db10aee7de68011163bf, k167 - 0x20000803fffffffffffffff8000000, k138, k138, k203, 0x100084002000080500004000000800080001a3, k208 - 0x1f8000000, k159 + 0x3f80000003f801007f001fd00a000, 0xf379803cc00007980222c0007983cc0f3111607987985b21e607983cc3cc0f30f301e600000038c5, k208, k137 + 0x40001008000200000000, k203 + 0x200010040001f8000000, 0x801000840024000805004040100808020100a1a3, k208], [], [], [], [], [k232 + 0xf0003c0000000], [k226 + 0xf0003c0000000], [k230 + 0x200f0007c00000000020f0003c0000000], [k13, k163, k13, 0x14080402814000501001040041000420010a9a2, k143 + 0x20020004800008000200000000005000, k24, k143 + 0x200200048000080001f0800000005000, k24, k13, k27, 0x1e63cc1e600001e63cc1f5300003cc001f531e60079f9801e7e60079800003cc1e60f307983d4ac084, k27, k12, k108, k49, 0x2008000004080000020080000020200010000100100002000100008c004000200800000802000102008000008020000020000204000000400200002040800002002000118b6b27, k49, 0x3db3000f6cc001ed987980799e610233cc3cde600f3798408de600f300f6cc003dc230079bcc2264c5, k106, k108, k106, k108, k50, k50, k50, k108, k13, k266, k13, k24, k265, k24, k13, k27, k27, k12, 0x100c0002014000501001040040010400410a9a2, k127, 0x20140004024000901001040040020400810aba2, k273 + 0xf4e5ffffffcad162924e111456b49bfff1bd4e040846800f0a17300003ccf30079bcc222960, k126, k125, k125 + 0x2000080000000, k125, k167 + 0x1c20070380010000444000100c06000, k128, k167 + 0x1c4007038001000044800020140a000, k51, k0, k51, k0, k81, k0, k81, k0], [k16, k233 + 0x1c0202008080000000000fc003f0004000, k16, k35, 0x1004020200404010101001040041000440010a9a2, k35, k54, k2, k54, k2, k81, k2, k81, k2], [0x1e7b87079ee1f70fb87798799c7a79871e8f31e6003d39803cde60079800799e601e7e60079bea06ec4, k108, 0x3cd1160f34459e601e6799e60f307984458f31e600f379803cde60079801e67980799e600f33dd74704, k52, k52, 0x3ba9b0b2803ba9b0b2803b9bb86b2803ba9b0b28003ba9b0b9f35a2e6b2f735940077acc994ee6b2f7359400773d075a2e6b639aca0001ebbd0280007aef40bdcd65ee6b280000b2d05e0001dcd68c11ff94003bb897650003b9acbdcd68bb897650003b9acbdcd65f2fe18c9, k106, k108, k106, k108, k53, k53, k53, k53, k168 - 0x1f7ffffffffffffe3f000fc7e6000, k172 + 0x8040041000000, k172, k172 + 0x40000000, k168, k168 - 0x20000000000000004000000806000, k168 + 0x20000000000000004000100804000, 0x41201048202018101000840041000240010fd22, 0x81402010204028101001040041000440010a9a2, k54, k0, k54, k0, k81, k0, k81, k0], [k16, 0xc642204089e0, k105, 0xc642204089e0, k52, k52, k103, k105, k103, k105, k53, k53, k53, k53, k16, 0x100c06024020201010008400400102004109922, 0x804040100804020101001040040800408010a9a2, 0x100c0a064020201010008400400102008109922, k218 + 0x200000000000000, k130, 0x804040100804020101001040040200408010a9a2, k130, k168, k136, k170, k35, k35, k54, k2, k54, k2, k81, k2, k81, k2], [k13, k163, k13, k147 + 0x7f201fc8000080002000001fc005000, k143 + 0x20020000800008000200000000005000, k22, k143 + 0x200200008000080001f0000000005000, k22, k13, k15, k352, k15, 0x2102204009e0, k108, k46 + 0x10000, 0x3d39801e7e6001ed99e60f307984014660f31e60f344580011160003cc7983cc3db3f303cc3cc28d65, k46 + 0x10000, 0x3d39801e7e6001ed99e60f307983db4e60f31e60f344580011160003cc7983cc1f53f307983cc28d65, k106, k108, k106, k108, k47, k47, k47, k46, k13, 0x97df0d07a73003cc1e5fa4e07981e601e6f31e600f379800f4e6007a72f86f9f9800799e603d433844, k13, k22, k164 + 0x3ffffffffffffffffffffffff8000000, k22, k13, k15, k15, 0x2102204009e0, k273, k170 - 0x3f7ffffffffffffe7f001fcfea000, k273, k173 + 0x8040041000000, k173, k173 + 0x40000000, k170 - 0x20000000000000004000100804000, k170 - 0x4000000000000000800000100a000, k170, k46 + 0x80000, k0, k46 + 0x80000, k0, k81, k0, k81, k0]]⟩
private def g1113 : PLift (Goal 1 1 1 3) := ⟨solve1 [[k17, 0x11000601004040101001040040a00408010a9a2, k17, 0x10200601004040101001040040040401010ada2, 0x14000503004040101001040041000420010a9a2, 0x104006110020401010008400400402020109922, k150, 0x10100600024000901001040041000400810aba2, 0x10200600044001101001040041000401010ada2, 0x10400600084002101001040041000402010a9a2, k155 + 0x2000080000800020c002000006080, k146, k159 + 0x1e3f878fc000f8003efe8407c0ea7ff, k145 + 0x4000008000200000000001000, 0x12000482404010101001040041000410010e9a2, 0x10400600084048101001040041000402010a9a2, 0x14000502804020101001040041000420010a9a2, k146, k158 + 0x200000000000000, k143 + 0x10020400800008000200000000005000, 0x11000601004040101001040040200408010a9a2, k147 + 0xff203fc800008000200000000005000, k28, k143 + 0x100204008000080001f0800000005000, k28, k11], [0x3cc3cc01e6f307981e61e607987980f31e600f379803cde60079800007a73001e679803dd37b04, 0x20008c20a0120005010008400400402010109922, k49, k189 + 0x203fe3dff8f800100003fff8400010a9ff, k190, k191, k49, k42, k49, k49, k65, k68, k65, k42, 0x10008c2120120005010008400400402020109922, k49, k189 + 0x20bfe3dff8f8001000040038401010a9ff, k190 + 0x400010000000, k191 + 0x400010000000, k49, k42, k49, k49, k65, k68, k65, k42, k109, k106, k109, 0x804208300044001101001040040100404010ada2, 0x804408300084002101001040040100404010a9a2, k101, k106, k101, k106, k103, k106, k103, k106, 0x118008c2120120005010008400400802424109922, k108, 0x80000041001000f87f80003c1e0100ff000084000001080000002100000004200080000040200000800800001002000002000008000400100008000200010201fe0020421086426, 0x445800097e000222c79800f4e6003ea60000d4a0f307980001e6003cc3cfcc007a73001e6000003865, k102, k41, k102, k108, k105, k108, k105, k41, 0xf307983cc3cc01e76c87981e61e607987980f31e600f379803cde6007987980799e601e63cc03dd37b04, 0x88000014000501001040040000400010a9a2, k108, 0x108000024000901001040040000400010aba2, 0x7d4c001f53000222c00f300f33cc79803cc111600985983cc1e6007983cfd398f3f3003cc079932d45, k102, k108, k102, k108, k105, k108, k105, k108, k110, k50, k110, k194, k50, k43, k50, k50, k104, k107, k104, k43, 0x222c001f53000222c79800111601e679800111600016c83cc1e601e60f33cc0f30f300f3079c826a85, k110, k50, k110, 0x8000004040101001040040800420010a9a2, k50, k43, k50, k50, k104, k107, k104, k43, k108, 0x8000004040101001040040000400010a9a2, 0x2139f55f80003cc7980000f4e6000f4e6007a731e600f379800f4e60079faafc7981e607980003d433844, k102, k41, k102, k108, k105, k108, k105, k41], [k17, k175 + 0x4e030380fc0000000005f83fffd087ff, k17, 0x20200a01004040101001040040040401010ada2, 0x20400a01004040101001040040080402010a9a2, 0x10800a210020401010008400401002040109922, 0x10400a100120005010008400400802420109922, k175 + 0x46030000fc0000000005f8417fd087ff, 0x20400a00024000901001040040080402010a9a2, 0x21000a08044001101001040040200408010a9a2, 0x10800a7804200210100084004010024f0109922, k26, k9, k26, k267 + 0xf11a0000000000000000000000000000000000000000000000000000000000000000, k10, k273 + 0x15006000fcb702e40f8a5398a06affffff1bd4e003c468007728143bc7750ef1dd803dd33f9f, k10, k9, 0x10800a410020401010008400401002080109922, k13, 0x1000800200002000000208002040820000000800100010000400024081000020004800000802000102048000008020000020001004081004000004010040000040000040002a3b27, k13, k23, k164, k23, k13, k14, k14, k13, k28, 0x20400a01004040101001040040080448010a9a2, k28, k11], [0x1e60f30b641e60f316c81e61e607987980f31e600f379803cde6007980079f9801e7e60079bdd37b04, k262 + 0x796fdd97df0d4456fdd797f0cf0d03cc00000016c7868000797ffff8683cbf940, 0x7983cc222c1e60f344581e61e607987980f31e600f379803cde60079801e67980799e600f33dd7c084, 0xf307983cc3cc1e616c87981e61e607983cc0f31e600f379803cde6007981e607987981e61e603dd37b04, k175 - 0x2010080000010000401fffc80402000, k175 - 0x10000000000000401fffc80000000, k277 + 0x2045ffef085ffb4415fbc5772ff0cc33fffc340007890527c345b200016c7c33e2120, k262 + 0x1e4fdd9f7ae85044fdd797f58d1a040939800f0a43dffc1e63cde7d7c30797ca0, k175 + 0x6001080000041000000050fc0c06040, k175 + 0x6001180000041000000050fc0c06040, 0x1ed9800b641e60faa73097e00025f800088b1e600f379803cde6007987980799e601e63cc03de2ab04, k175 - 0x1f1007c000010000402000080402000, k273 + 0x12ddbe5d2ed0f59a0f870117e1af2fffff1bd4e003c468007728143b99e50ee63cc03dd33f9f, k175 - 0x1e10078000010000402000080402000, k175 - 0x2010080000010000402000080402000, k175, k175 - 0x2010078000010000402000080402000, k246, k175 - 0x1f0007bffffffffffdffffffffe0000, k247, k262 + 0xe2dd79bbd49802c9d797f165fa03cc0000077243cd798f300003bcd7992fc00, k175 - 0x2000000000010000000000000402000, k175, k175 + 0x6001080000041000000051000c06040, k175 - 0x78000000000000000000000000, k175 + 0x6001180000041000000051000c06040, k248], [], [], [], [], [k180 + 0x202000000080000000020f7fe400003f80, 0x101004201004008101001040041000440010a9a2, k181 + 0x1fbfe3dff8f8001000040fb843f010a9ff, 0x100204200044001101001040041000440010ada2, k188 + 0x20fe3f1f8e000100003cff843f810a7ff, 0x1004042100420021010008400410002400109922, k51, k44, k51, k51, k67, k71, k67, k44], [0x1e61026cc3cfec6553f307b66001ed980798f31e600f379803cde6007980079f9801e7e60079bdd37b04, k82 + 0x20000, 0x1e61119cc3d3b883b4e60f4e6003d3980798f31e600f379803cde60079801e67980799e600f33dd74704, k80 - 0x70000, k80 - 0x70000, k294 + 0xf300001e5fff0cf867c340f2f8773000000000003527ffffff867ffffffffffffffffff5e0, k82 - 0x20000, k82, k82 - 0x20000, k82 + 0x20000, k82, k82, k82, k82, k188 + 0x8000200ffffc020000, 0x10008000100020000100100000200200000010080000040004000202818000402008000002020000008080000029a0000000400104000001010000001040280002000800040abca7, k297 - 0x79619fff0ed6cfc2c68000000000f138603c374ffffe191c2fffc33e19f95a867c2c80, k326, k188, k325, k188 + 0x200008040000f8a0d000, k188 + 0x400010080001f9209000, 0xf30079bcfcc1e70230003ea6000fa98003db31e600f379803cde60079f98007b66001ed98003de39e04, 0x1e601e679bcc1e9db3000f4e6003d398007a731e600f379803cde60079f98007b66001ed98003dd74704, k80, k0, k80, k0, k2, k0, k2, k0], [0x1000882020120005010008400410002400109922, 0x10040827008200e1010008400400102004109922, k70, k191 + 0x5fffffffffffffdffff8000000, k49, k49, k69, k70, k69, k70, k50, k50, k50, k70, 0x1000882040120009010008400410002400109922, 0x1000882020120405010008400400102004109922, k194 + 0x5ffff80000000, 0x1000882060120409010008400400102008109922, 0x1e6f3001e60000f3f307981e600001e67980f31e600f379800f4e60079f98007b660007980003d433844, k179, k194, k194 + 0x4000100000000, 0x1008082601020481010008400404002200109922, 0x200008000004040101001040040000400010a9a2, k190 + 0xfc003f0000000, k191 + 0xfc003f0000000, k51, k44, k51, k51, k67, k71, k67, k44], [k13, k201 + 0x800000000008000000008000, k13, k209 - 0x1000f0003bfffff7fffdf7fffffffff000, k150, k56, 0x14000501001040040080400010a9a2, k56, k1, k79, k1, k79, k1, k108, k49, k49, k295 - 0x3cc1e607980000f11a0050faf000001de680075b8a660b76b7e8b400, k106, k108, k106, k108, k50, k50, k50, k108, k13, k209 - 0x1000e00037fffff7fffe0000017ffff000, k13, k56, k56, k1, k79, k1, k79, k1, k302, 0x2040081000201008410000c000601800040201a3, k302, 0x1000800008004000020010000040020000001010000008000400020101000040400800000202000000808000002920000000400104000001010000001040200002000800040adca7, k308, 0x20400810002010084100004000400800080001a3, 0x20400810002110084100414000480d01010081e3, 0x20400810002110084100414000480d02010081e3, k51, k0, k51, k0, k2, k0, k2, k0], [k83], [k3], [k83], [k3]]⟩

end OMA.BB4HoleA

open Turing Turing.BusyBeaver in
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro a b c q u v N h107
  have h11 : N 1 1 = none := rfl
  have hAlive : ∀ r s, ¬ (r = 1 ∧ s = 1) →
      ∃ r' w d, N r s = some (some r', Stmt.write w d) := by
    intro r s hne
    fin_cases s
    · cases hs : (v r).2 with
      | write w d => exact ⟨(v r).1, w, d, by simp [N, hs]⟩
    · have hr : r ≠ 1 := fun h => hne ⟨h, rfl⟩
      cases hs : (u r).2 with
      | write w d => exact ⟨(u r).1, w, d, by simp [N, hr, hs]⟩
  have hm : OMA.BB4HoleA.Matches N (OMA.BB4HoleA.baseTable a b c q) := by
    intro r s m hget
    fin_cases a <;> fin_cases r <;> fin_cases s <;>
      simp [OMA.BB4HoleA.baseTable, OMA.BB4HoleA.Table.get] at hget <;> subst hget <;> rfl
  suffices OMA.BB4HoleA.Goal a b c q from this N h11 hAlive h107 hm
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases q
  exacts [OMA.BB4HoleA.g0000.1, OMA.BB4HoleA.g0001.1, OMA.BB4HoleA.g0002.1, OMA.BB4HoleA.g0003.1, OMA.BB4HoleA.g0010.1, OMA.BB4HoleA.g0011.1, OMA.BB4HoleA.g0012.1, OMA.BB4HoleA.g0013.1, OMA.BB4HoleA.g0100.1, OMA.BB4HoleA.g0101.1, OMA.BB4HoleA.g0102.1, OMA.BB4HoleA.g0103.1, OMA.BB4HoleA.g0110.1, OMA.BB4HoleA.g0111.1, OMA.BB4HoleA.g0112.1, OMA.BB4HoleA.g0113.1, OMA.BB4HoleA.g1000.1, OMA.BB4HoleA.g1001.1, OMA.BB4HoleA.g1002.1, OMA.BB4HoleA.g1003.1, OMA.BB4HoleA.g1010.1, OMA.BB4HoleA.g1011.1, OMA.BB4HoleA.g1012.1, OMA.BB4HoleA.g1013.1, OMA.BB4HoleA.g1100.1, OMA.BB4HoleA.g1101.1, OMA.BB4HoleA.g1102.1, OMA.BB4HoleA.g1103.1, OMA.BB4HoleA.g1110.1, OMA.BB4HoleA.g1111.1, OMA.BB4HoleA.g1112.1, OMA.BB4HoleA.g1113.1]
