import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Busy Beaver BB(4) reduction step H4

Proof of `OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4` combining
holeA 0 and holeA 1 branches.
-/

/- Split hole-3 single-hole FAR search by the free blank write bit `a`. -/
-- Credit: @pageman

namespace OMA.BB4HoleS3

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
      if Nat.beq cur.state.val 3 && Nat.beq cur.head.val 1 then .halted11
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
    (h11 : N 3 1 = none)
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    {rem : ℕ} {cur : Position} {step : ℕ}
    (hsum : step + rem = 107)
    (hrun : N.multiStep (Machine.init []) step = some cur.view) :
    match stepLoop tb rem cur step with
    | .halted11 => False
    | .done => True
    | .missing q a rem' cur' step' =>
      tb.get q a = none ∧ cur'.state = q ∧ cur'.head = a ∧ ¬ (q = 3 ∧ a = 1) ∧
      step' + rem' = 107 ∧ N.multiStep (Machine.init []) step' = some cur'.view := by
  induction rem generalizing cur step with
  | zero => simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.state cur.head with
    | none =>
      simp only []
      by_cases h0 : (Nat.beq cur.state.val 3 && Nat.beq cur.head.val 1) = true
      · rw [if_pos h0]
        simp only [Bool.and_eq_true] at h0
        have hs : cur.state = 3 := Fin.ext (Nat.beq_eq.mp h0.1)
        have ha : cur.head = 1 := Fin.ext (Nat.beq_eq.mp h0.2)
        have hnone : N.multiStep (Machine.init []) (step + 1) = none := by
          rw [Machine.multiStep_succ, hrun]
          simp [Machine.step, Position.view, hs, ha, h11]
        have hnone107 := Machine.multiStep_eq_none_mono hnone (by omega : step + 1 ≤ 107)
        obtain ⟨r0, T0, hr0⟩ := h107
        rw [hnone107] at hr0
        contradiction
      · rw [if_neg h0]
        have hne : ¬ (cur.state = 3 ∧ cur.head = 1) := by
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
    (h11 : N 3 1 = none)
    (hAlive : ∀ q a, ¬ (q = 3 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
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
  ∀ (N : Machine4), N 3 1 = none →
    (∀ r s, ¬ (r = 3 ∧ s = 1) → ∃ r' w d, N r s = some (some r', Stmt.write w d)) →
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
        (checkTree 3 ((baseTable a b c q).set q1 a1 (moves16[i.1]'i.2)) rem1 cur1 step1 (cs.getD i.1 []) == some [])
      | _ => false) = true := by intro i; fin_cases i <;> decide +kernel) :
    Goal a b c q := by
  intro N h11 hAlive h107 hm
  have hstep := stepLoop_sound hm h11 h107 (rem := 107) (cur := startPos) (step := 0) (Nat.zero_add 107) rfl
  cases hsl : stepLoop (baseTable a b c q) 107 startPos 0 with
  | halted11 => rw [hsl] at hstep; exact hstep.elim
  | done => have := h 0; rw [hsl] at this; exact (Bool.false_ne_true this).elim
  | missing q1 a1 rem1 cur1 step1 =>
    rw [hsl] at hstep
    obtain ⟨_, _, _, hne, hsum1, hrun1⟩ := hstep
    obtain ⟨q', w, d, hNqa⟩ := hAlive q1 a1 hne
    let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
    have hm_cmd : N q1 a1 = m.command := by cases d <;> simpa [m, Move.command] using hNqa
    obtain ⟨i, hi⟩ : ∃ i : Fin 16, moves16[i.1]'i.2 = m := by
      have hm16 := mem_moves16 m
      rcases List.getElem_of_mem hm16 with ⟨i, hi, him⟩
      exact ⟨⟨i, hi⟩, him⟩
    have hci := h i
    rw [hsl, hi] at hci
    exact checkTree_sound (beq_iff_eq.mp hci) N h11 hAlive h107 (matches_set hm hm_cmd) hsum1 hrun1

private def k0 : ℕ := 0x20002004009e0
private def k1 : ℕ := k0 + 0x10000
private def k2 : ℕ := k0 + 0x20000
private def k3 : ℕ := k0 + 0x80000
private def k4 : ℕ := k0 + 0x2000000
private def k5 : ℕ := k0 + 0x8000000
private def k6 : ℕ := k5 + 0x10000
private def k7 : ℕ := k5 + 0x40000
private def k8 : ℕ := k5 + 0x80000
private def k9 : ℕ := k0 + 0x800010000
private def k10 : ℕ := k2 + 0xfffff0000
private def k11 : ℕ := 0x20042004009e0
private def k12 : ℕ := k11 + 0x10000
private def k13 : ℕ := k12 + 0xfff0000
private def k14 : ℕ := k13 + 0x10000
private def k15 : ℕ := k13 + 0x20000
private def k16 : ℕ := 0x20082004109e0
private def k17 : ℕ := 0x2010a024089e0
private def k18 : ℕ := k17 + 0x18000
private def k19 : ℕ := k17 + 0x6078000
private def k20 : ℕ := 0x20112024109e0
private def k21 : ℕ := 0x20142024089e0
private def k22 : ℕ := 0x20182024089e0
private def k23 : ℕ := k22 + 0x8000
private def k24 : ℕ := 0x2020a024089e0
private def k25 : ℕ := k24 + 0x8000
private def k26 : ℕ := k24 + 0x2008000
private def k27 : ℕ := 0x20212024109e0
private def k28 : ℕ := k27 + 0x2000000
private def k29 : ℕ := k28 + 0x10000
private def k30 : ℕ := k28 + 0x20000
private def k31 : ℕ := k28 + 0x70000
private def k32 : ℕ := k27 + 0x6000000
private def k33 : ℕ := k32 + 0x70000
private def k34 : ℕ := 0x20282044109e0
private def k35 : ℕ := 0x2030a024189e0
private def k36 : ℕ := k35 + 0x3ff8000
private def k37 : ℕ := k36 + 0x8000
private def k38 : ℕ := 0x20402004009e0
private def k39 : ℕ := k38 + 0x8000000
private def k40 : ℕ := k39 + 0x20000
private def k41 : ℕ := 0x20412024109e0
private def k42 : ℕ := k41 + 0x2000000
private def k43 : ℕ := k41 + 0x6000000
private def k44 : ℕ := 0x20422024209e0
private def k45 : ℕ := k44 + 0x5ff0000
private def k46 : ℕ := k45 + 0x10000
private def k47 : ℕ := k45 + 0x30000
private def k48 : ℕ := k45 + 0x70000
private def k49 : ℕ := 0x20442084409e0
private def k50 : ℕ := 0x20482084109e0
private def k51 : ℕ := 0x2050a024209e0
private def k52 : ℕ := k51 + 0x5fe8000
private def k53 : ℕ := k52 + 0x20000
private def k54 : ℕ := k51 + 0x8000000
private def k55 : ℕ := 0x20522024209e0
private def k56 : ℕ := 0x2060a024089e0
private def k57 : ℕ := 0x20612084309e0
private def k58 : ℕ := k57 + 0x4000000
private def k59 : ℕ := 0x2070a084389e0
private def k60 : ℕ := 0x20802004009e0
private def k61 : ℕ := k60 + 0x20000
private def k62 : ℕ := 0x20822084109e0
private def k63 : ℕ := k62 + 0x10000
private def k64 : ℕ := k62 + 0x8000000
private def k65 : ℕ := 0x20842004109e0
private def k66 : ℕ := k65 + 0x2030000
private def k67 : ℕ := k65 + 0x8000000
private def k68 : ℕ := k67 + 0x70000
private def k69 : ℕ := k66 + 0xdfe0000
private def k70 : ℕ := k69 + 0x60000
private def k71 : ℕ := 0x20862104409e0
private def k72 : ℕ := k71 + 0x7fe0000
private def k73 : ℕ := 0x20882104109e0
private def k74 : ℕ := k73 + 0x70000
private def k75 : ℕ := 0x2090a024409e0
private def k76 : ℕ := k75 + 0xdfe0000
private def k77 : ℕ := 0x20942024089e0
private def k78 : ℕ := k77 + 0x18000
private def k79 : ℕ := 0x20a0a024089e0
private def k80 : ℕ := k79 + 0x18000
private def k81 : ℕ := 0x20a12024409e0
private def k82 : ℕ := k81 + 0xdfe0000
private def k83 : ℕ := 0x20a42024109e0
private def k84 : ℕ := k83 + 0x2010000
private def k85 : ℕ := 0x20c12044209e0
private def k86 : ℕ := k85 + 0x4010000
private def k87 : ℕ := 0x20c22024209e0
private def k88 : ℕ := k87 + 0x20000
private def k89 : ℕ := k87 + 0x6000000
private def k90 : ℕ := k87 + 0xe000000
private def k91 : ℕ := 0x20c42024209e0
private def k92 : ℕ := k91 + 0x6000000
private def k93 : ℕ := 0x20c62024409e0
private def k94 : ℕ := k93 + 0x20000
private def k95 : ℕ := k93 + 0x6020000
private def k96 : ℕ := k95 + 0xffc0000
private def k97 : ℕ := k96 + 0x40000
private def k98 : ℕ := 0x20e0a084289e0
private def k99 : ℕ := 0x100004000000200008000080402000040001059a2
private def k100 : ℕ := k99 + 0x3c0000000000000000
private def k101 : ℕ := k100 + 0x800020000000
private def k102 : ℕ := k99 + 0x8040200000000001000
private def k103 : ℕ := k99 + 0x83c0200000000001000
private def k104 : ℕ := k103 + 0x800020000000
private def k105 : ℕ := k99 + 0x80000007fc0200000000001000
private def k106 : ℕ := k105 + 0x80000000000000000
private def k107 : ℕ := k99 + 0x100000007fc0200000000001000
private def k108 : ℕ := k107 + 0x2000080000000
private def k109 : ℕ := k99 + 0x20000800000000000000000004000
private def k110 : ℕ := k109 + 0x3c0000000000000000
private def k111 : ℕ := k110 + 0x800020000000
private def k112 : ℕ := k109 + 0x8040200000000001000
private def k113 : ℕ := k112 + 0x380000000000000000
private def k114 : ℕ := k113 + 0x800020000000
private def k115 : ℕ := k109 + 0xfffc4010000000000000
private def k116 : ℕ := k115 + 0x8000200000000001000
private def k117 : ℕ := k116 + 0xf8003df00003fffff000
private def k118 : ℕ := k109 + 0x207fc8200000400001000
private def k119 : ℕ := k109 + 0x80000007fc0200000000001000
private def k120 : ℕ := k119 + 0x80000000000000000
private def k121 : ℕ := k109 + 0x200000007fc0200000000001000
private def k122 : ℕ := k121 + 0x400010000000
private def k123 : ℕ := k122 + 0xfc003f0000000
private def k124 : ℕ := k99 + 0x1200048000003c0000000000004000
private def k125 : ℕ := k124 + 0x8000200000000001000
private def k126 : ℕ := k99 + 0x4000100000000000000000000000000
private def k127 : ℕ := k126 + 0x8040200000000001000
private def k128 : ℕ := k99 + 0xffffffffffffffc0000000000000000
private def k129 : ℕ := k128 + 0x400010000000
private def k130 : ℕ := k128 + 0x800020000000
private def k131 : ℕ := k129 + 0xc00030000000
private def k132 : ℕ := k129 + 0xfc003f0000000
private def k133 : ℕ := k128 + 0x40000000000000000
private def k134 : ℕ := k133 + 0x4000100000000
private def k135 : ℕ := k128 + 0x8000201000040001000
private def k136 : ℕ := k133 + 0xfffc4000000000000000
private def k137 : ℕ := k136 + 0x10000000000000
private def k138 : ℕ := k128 + 0x200008000000000000000
private def k139 : ℕ := k138 + 0x8000000
private def k140 : ℕ := k128 + 0x20000800000000000000000004000
private def k141 : ℕ := k140 + 0x400010000000
private def k142 : ℕ := k141 + 0xc00030000000
private def k143 : ℕ := k141 + 0xfc003f0000000
private def k144 : ℕ := k140 + 0x40000000000000000
private def k145 : ℕ := k144 + 0x4000100000000
private def k146 : ℕ := k144 + 0x8000200000000
private def k147 : ℕ := k140 + 0x8000201000040001000
private def k148 : ℕ := k147 + 0x200000000000000000
private def k149 : ℕ := k144 + 0xfffc4000000000000000
private def k150 : ℕ := k144 + 0xfffc4010000000000000
private def k151 : ℕ := k147 + 0xff803fdff3fffcffff000
private def k152 : ℕ := k147 + 0xff803fdff7fffdffff000
private def k153 : ℕ := k103 + 0x200200008000ffc04000000000004000
private def k154 : ℕ := k104 + 0x2000200007ffff7bffdff7fffe0003000
private def k155 : ℕ := k154 + 0x40000000000000000
private def k156 : ℕ := k154 + 0x400000000000000000
private def k157 : ℕ := k154 + 0x10000000001000040000000000000000
private def k158 : ℕ := k108 + 0x40001ff007ffffffffffdffff80004000
private def k159 : ℕ := k158 + 0x80000000000000000
private def k160 : ℕ := k158 + 0x80000000000000000000000000
private def k161 : ℕ := k158 + 0x200000000000000000000000000
private def k162 : ℕ := k112 + 0xffffffffffffff7f7fdfffffffffff000
private def k163 : ℕ := k162 + 0x10000400000000
private def k164 : ℕ := k162 + 0x8000200000000001000
private def k165 : ℕ := k162 + 0x8000210000400001000
private def k166 : ℕ := k162 + 0x80000008000200000000001000
private def k167 : ℕ := k162 + 0x200000000000000000000000000
private def k168 : ℕ := k162 + 0x200000000000002000080000000
private def k169 : ℕ := k162 + 0x200000008000200000000001000
private def k170 : ℕ := k162 + 0x8000200000000000000000000000000
private def k171 : ℕ := k162 + 0x8000200000008000200000000001000
private def k172 : ℕ := k162 + 0xffdffff808000200001000040004000
private def k173 : ℕ := k162 + 0x10000000000000000000000000000000
private def k174 : ℕ := k162 + 0x10000000000000000001000040000000
private def k175 : ℕ := k162 + 0xffffdffffffffffffffffffdfffffff80
private def k176 : ℕ := k162 + 0xffffe00000000000000003fe00fffff80
private def k177 : ℕ := k162 + 0xffffe00000000000001ffffdfffffff80
private def k178 : ℕ := k162 + 0xffffe00000000000002003fe00fffff80
private def k179 : ℕ := k162 + 0xffffe00000000000002003fe01fffff80
private def k180 : ℕ := k162 + 0xffffe0000000000000200ffe03fffff80
private def k181 : ℕ := k131 + 0x1ff00200007ffffffffffeffffc0004000
private def k182 : ℕ := k132 + 0x1ff00200007ffffffffff03ffc10004000
private def k183 : ℕ := k133 + 0x1ff0020000800000000000000000004000
private def k184 : ℕ := k183 + 0x3c0000000000000000
private def k185 : ℕ := k183 + 0x3c0000800020000000
private def k186 : ℕ := k183 + 0x7fc0200000000001000
private def k187 : ℕ := k183 + 0x7fc0200400010001000
private def k188 : ℕ := k183 + 0x8040200000000001000
private def k189 : ℕ := k183 + 0x8040208000200001000
private def k190 : ℕ := k183 + 0x81c0200000000001000
private def k191 : ℕ := k183 + 0x81c0200800020001000
private def k192 : ℕ := k183 + 0x83c0200000000001000
private def k193 : ℕ := k183 + 0x83c0200800020001000
private def k194 : ℕ := k183 + 0x207fc8200000000001000
private def k195 : ℕ := k183 + 0x100003c0000000000000000
private def k196 : ℕ := k183 + 0x100003c0001000040000000
private def k197 : ℕ := k183 + 0x100083c0200000000001000
private def k198 : ℕ := k183 + 0x100083c0201000040001000
private def k199 : ℕ := k183 + 0x80000007fc0200000000001000
private def k200 : ℕ := k183 + 0x80000008040200000000001000
private def k201 : ℕ := k183 + 0x80002000040000000080000000
private def k202 : ℕ := k183 + 0x80002008040200000000001000
private def k203 : ℕ := k183 + 0x200008000000000000000000000000
private def k204 : ℕ := k183 + 0x200008000007fc8200000000001000
private def k205 : ℕ := k183 + 0x3e00200000003c000fffe01fffff80
private def k206 : ℕ := k183 + 0x800020000008040200000000001000
private def k207 : ℕ := k183 + 0xffe03fffffffffc00003fe00fffff80
private def k208 : ℕ := k183 + 0xffe03fffffffffc02003fe00fffff80
private def k209 : ℕ := k183 + 0x100004000000fffc4010000000000000
private def k210 : ℕ := k183 + 0x400e0007fffffffc7fffffe007ffff80
private def k211 : ℕ := 0x10000c000201200048001084002001040041059a2
private def k212 : ℕ := k211 + 0x8000200000000001000
private def k213 : ℕ := k211 + 0xfefffffffffffc04000000000000000
private def k214 : ℕ := k211 + 0xaeff0015bffffffc04000000000000000
private def k215 : ℕ := k211 + 0x20000000007fffffc03fffffe000003f80
private def k216 : ℕ := k215 + 0x200000000000000
private def k217 : ℕ := k215 + 0xff003fc000f0003c000000
private def k218 : ℕ := k217 + 0x200000000000000
private def k219 : ℕ := k215 + 0x30000c000000000200000000000000
private def k220 : ℕ := k215 + 0xff003fc000000000000000000000000
private def k221 : ℕ := k220 + 0x200000000000000
private def k222 : ℕ := 0x10001400040220008800208400200204008105ba2
private def k223 : ℕ := k222 + 0x8000200000000001000
private def k224 : ℕ := k222 + 0xfdfffffffffffc08000000000000000
private def k225 : ℕ := k222 + 0xacfe00157ffffffc07ffffffffffffe00
private def k226 : ℕ := k222 + 0x1fc0020000800007c08200000000005000
private def k227 : ℕ := k226 + 0x200008000000000000000000000000
private def k228 : ℕ := k226 + 0x3fedfffffffef7ffbdffffdffffff380
private def k229 : ℕ := 0x10001c0204012000d000108004200102008109f22
private def k230 : ℕ := 0x10002400090020010800408010210004400105da2
private def k231 : ℕ := k230 + 0x200007ffffffffff03ffc10004000
private def k232 : ℕ := k230 + 0x1f7021fff88000080001f03ffc08005000
private def k233 : ℕ := k232 + 0x200008000000000000000008000000
private def k234 : ℕ := k233 + 0x1c00000000000
private def k235 : ℕ := k233 + 0xfc003f0000000
private def k236 : ℕ := k232 + 0x801e0007fffff7fffe00bfe037ffef80
private def k237 : ℕ := 0x100044001002200088008084002008040201059a2
private def k238 : ℕ := k237 + 0x8000200000000001000
private def k239 : ℕ := k237 + 0x20000800008000200000000005000
private def k240 : ℕ := k237 + 0xfe200187fffffc20000000000004000
private def k241 : ℕ := k237 + 0x90fe00137fff9ffc08000000000000000
private def k242 : ℕ := k237 + 0x1efff1fffc800007c20200000000005000
private def k243 : ℕ := k242 + 0x100003fff9fffe8000000000000000
private def k244 : ℕ := k243 + 0x600017fffffffe8000000
private def k245 : ℕ := k244 + 0x18000000
private def k246 : ℕ := k242 + 0x70001bffffffffffffbffff0000000
private def k247 : ℕ := k246 + 0x400010000000
private def k248 : ℕ := k246 + 0x1c00010000000
private def k249 : ℕ := k242 + 0xff003fbfff9fffe8000000000000000
private def k250 : ℕ := 0x10004c0200084008100011000440010400410a9a2
private def k251 : ℕ := 0x1000540200084008100021000840000400810aba2
private def k252 : ℕ := 0x10008400208020041001008040201002040109922
private def k253 : ℕ := k252 + 0x20000000000000000002000000080
private def k254 : ℕ := k252 + 0x802000000000000000f0023c0000080
private def k255 : ℕ := k252 + 0x1ff80fffc400f0003c0000000000000000
private def k256 : ℕ := k255 + 0x30001bff0fffc3ffff3fffd0000000
private def k257 : ℕ := k255 + 0xf0003bff00ffc08200000000000000
private def k258 : ℕ := k257 + 0xf00037fff3fffd0000000
private def k259 : ℕ := k258 + 0xc00030000000
private def k260 : ℕ := k258 + 0x400000000010000000
private def k261 : ℕ := k257 + 0xff003f7e00000000000000
private def k262 : ℕ := k261 + 0x200000000000000
private def k263 : ℕ := k255 + 0xff003fbff00ffc04000000000000000
private def k264 : ℕ := k255 + 0x400f0007bff100007ffff3fffe0000000
private def k265 : ℕ := 0x1001040040204008100201040040080402010a9a2
private def k266 : ℕ := k265 + 0x1bfe0fff8400e000000001800060000000
private def k267 : ℕ := k266 + 0x1f0007bff00ffc03ffe800180000000
private def k268 : ℕ := k267 + 0x1ef807bdffbffe10001000
private def k269 : ℕ := k268 + 0x80001fffffffffff000
private def k270 : ℕ := k268 + 0x800020040000ffff000
private def k271 : ℕ := k267 + 0xff003fbfffbffe10000000
private def k272 : ℕ := k266 + 0xff003fbff00ffc04000000000000000
private def k273 : ℕ := 0x100404002010400410001080042100042001099a2
private def k274 : ℕ := k273 + 0xdff00003fffff07ffc1effffe00001000
private def k275 : ℕ := k274 + 0x80000000000000000
private def k276 : ℕ := k273 + 0x1dff1fffc800ff083fc1f7fffe80001000
private def k277 : ℕ := k276 + 0x600017ff7ff7c3fdf900017ffff000
private def k278 : ℕ := k277 + 0x8040200fffe80001000
private def k279 : ℕ := k276 + 0xfe003f7ff01ffc08000000000000000
private def k280 : ℕ := 0x100804000000200008000080002100044001059a2
private def k281 : ℕ := k280 + 0x3fffeffffc00000000
private def k282 : ℕ := k281 + 0x800020000000
private def k283 : ℕ := k280 + 0x8000200000000001000
private def k284 : ℕ := k283 + 0xfffeffffc00000000
private def k285 : ℕ := k284 + 0x800020000000
private def k286 : ℕ := k283 + 0x3ffff07ffc20000000
private def k287 : ℕ := k280 + 0x800000080001f3fffc00001000
private def k288 : ℕ := k287 + 0x400000000000000000
private def k289 : ℕ := k284 + 0xfffffffff00010000400000000
private def k290 : ℕ := k280 + 0x400010000000003fff3fffd00000000
private def k291 : ℕ := k290 + 0x8040200000000001000
private def k292 : ℕ := k290 + 0xc000300000000000000000000000000
private def k293 : ℕ := k292 + 0x8040200000000001000
private def k294 : ℕ := k280 + 0x4020000800020084001f03ffc10001000
private def k295 : ℕ := k294 + 0xe000000000000000000000
private def k296 : ℕ := k294 + 0xe00037ffffff7c7fe0fc003f0001000
private def k297 : ℕ := k280 + 0x8040000800040081001f3fffd00001000
private def k298 : ℕ := k297 + 0xc0002ffffcffff40000000
private def k299 : ℕ := k297 + 0x7ffffffffffffc3fff10000000
private def k300 : ℕ := k297 + 0xc00037ffffff7f3fdfcffff3ffff000
private def k301 : ℕ := k300 + 0x8040200000000001000
private def k302 : ℕ := 0x10080c000201200048001084002001040041059a2
private def k303 : ℕ := 0x100a04008040201008040100804010040401069a2
private def k304 : ℕ := k303 + 0x30000c0000000
private def k305 : ℕ := 0x1e600007980001e60003cc2046000811800102300000f300003cc0079f9800007983cc1e9cc003dd37b04
private def k306 : ℕ := k305 + 0xef33ffcad8000000000
private def k307 : ℕ := k305 + 0xef33e1a00f2868001d6d001e5f49c797d270eb6433fffffffc33ffcad7fff6fb800
private def k308 : ℕ := k305 + 0x79433e1a00f286803cb0d0000000000000001de67fffffffffc33ffc340000000000
private def k309 : ℕ := k308 + 0x3cc0000000000
private def k310 : ℕ := k305 + 0x7980079434000000000000000000000000000000000000000000000000000000000000000
private def k311 : ℕ := k310 + 0xef33ffcad8000000000
private def k312 : ℕ := k305 + 0x1e60000038f3e1a00f2868001d6d001e5f49c797d270eb6433fffffffc33ffcad800062b800
private def k313 : ℕ := k312 + 0x75b3ffffff0d000005b1fffe1a0b638682d8f0d03cc0000000000003527fff9d4800
private def k314 : ℕ := k313 + 0xf2fffffffffffffffffc340000000000
private def k315 : ℕ := k313 + 0xf3000000000001e600007980000f2ffffffffffffffffcad8000000000
private def k316 : ℕ := k313 + 0x3cbe938f2fa4e16c786800000000000001e60000000000f3000000000003cc000
private def k317 : ℕ := k316 + 0x16c80005b20000797fffffffffffffffffffffffffffffffffffffffc34000
private def k318 : ℕ := k305 + 0x3cbffffffc33e0337ff867ffff0cffffff49bffffffff867ffffffa4dc34002d8ffff49abc0
private def k319 : ℕ := k318 + 0xf30000000000
private def k320 : ℕ := k318 + 0x16c800000000000000000b64000001e60000000005b1fffff95b0000b65440
private def k321 : ℕ := k320 + 0xf300003cc000079800000000
private def k322 : ℕ := k320 + 0x798000000000000000000000000000000000000000000000000
private def k323 : ℕ := k322 + 0xf300003cc0000f30000000000
private def k324 : ℕ := k318 + 0xf46c803cc0000798000000b6400000003cc00000005b2000000f30000b65440
private def k325 : ℕ := k324 + 0xef340000000000000000000000000000
private def k326 : ℕ := k318 + 0x3cc1fcc8007980000f3000000b64000001e60000000005b1fffff95b0000b65440
private def k327 : ℕ := k326 + 0x7980000000000
private def k328 : ℕ := k318 + 0x1e60f46c803cc0000798000000b64000001e60000798005d0600000f30000b65440
private def k329 : ℕ := k318 + 0xf300016c800000000000000000b64000000000000000005b2000000f30000b65440
private def k330 : ℕ := k329 + 0x1e600007980000f300000000000000000000000000000
private def k331 : ℕ := k329 + 0xf300003cc000079800000000000000003cc0000000000000000000000000000
private def k332 : ℕ := k331 + 0xef340000000000000000000000000000
private def k333 : ℕ := k318 + 0x797ffffffffffa4e3cbf868f300003cbfd27797fc3400005b1fffffd270000dc4c40
private def k334 : ℕ := k333 + 0x16c80005b1c3407970d00b603402da6c803cbffffffffffffc33ffffda0800
private def k335 : ℕ := k334 + 0xf300003cc000079800000000
private def k336 : ℕ := k333 + 0x1fcc8007f31c34fa970d00b603402da6c803cbffffffffffffc33ffffda0800
private def k337 : ℕ := k336 + 0x7980000000000
private def k338 : ℕ := k318 + 0xf3000016c80000003cc00000000b64000000000000000005b1fffff95b0000b65440
private def k339 : ℕ := k338 + 0x3cc0000f300003cc00000000
private def k340 : ℕ := k338 + 0x3cc0001e600007980001e6000007980001e600003cc000000000
private def k341 : ℕ := k338 + 0x7980001e600003cc000000000000000001e600000000000000000000000000000
private def k342 : ℕ := k341 + 0xf300003cc0000000000
private def k343 : ℕ := k305 + 0xf303cbffffffd26e937fffa4dffff8680001e600007981e58680000797ffc525fc347980000000
private def k344 : ℕ := k343 + 0xf2f0d71e8001c7a03cb867fffffffffffffe1a1e6000000000000000000000000000
private def k345 : ℕ := k344 + 0x7978681e5e1a07978680000000
private def k346 : ℕ := k343 + 0x3cbfffffffe937fffffffffffffffff49c000000001e5ffffffa4dffffffffffff49abc0
private def k347 : ℕ := k346 + 0x1e600000000000000000
private def k348 : ℕ := k343 + 0xf2fc3479800000018ae00062c73006a6e7e40bc379437ae930000071e15b1d7a86c352515d3741
private def k349 : ℕ := k348 + 0xf2ed04797c330cffffe928df22b22ff3ed7ff886603ced8fefdb1a3cc2d91a1c0
private def k350 : ℕ := k349 + 0x1de76f3b79a001de76f3b79a00
private def k351 : ℕ := k349 + 0xf300003cbffff868001de76f3b79a001de76f3b79a00
private def k352 : ℕ := k349 + 0xf300003cbffff868003c48624311a000eb8624311a00
private def k353 : ℕ := k349 + 0x3528000000000351ab60d46ae7285ab60d67e6800779a0d67e6800798000
private def k354 : ℕ := k349 + 0x3528000000000351ab60d46af6585ab60d8646800f11a0d58b6800f30000
private def k355 : ℕ := k349 + 0xf335283cbffff86b51ab60d46ae7285ab60d67e6800779a0d67e6800798000
private def k356 : ℕ := k349 + 0xf335283cbffff86b51ab60d46afdf05ab60d8646800f11a0d58b68012fc000
private def k357 : ℕ := k349 + 0x789c2886234001d7c286800000000f286800001de76f3b79af137e76f3d5fa00
private def k358 : ℕ := k349 + 0x78ab5886234001d8b586800000001e586800003c48624311af128b86244f7a00
private def k359 : ℕ := k349 + 0x1e50d35a143401e50d351ab5fffcad7fff2b600071eb8f5c7a0d4b6cb8f5e6000
private def k360 : ℕ := k349 + 0x1e50d35a143401e50d351ab5fffcad7fff2b6001de76f3b79a0d67e76f3b98000
private def k361 : ℕ := k349 + 0x1e510c4e143401e510c4590db116432fff10db1211fabf5c7af11b6d6f3d5fa00
private def k362 : ℕ := k349 + 0x1e51c28e143401e51c2867fffffffffffffffffff95acad65a8a1995acb4f9a00
private def k363 : ℕ := k349 + 0x1e51c28e143401e51c28680000000000000000000000000003ca1a00000798000
private def k364 : ℕ := k349 + 0x1e51c28e143401e51c28680000000000000000097676f3b79dca37e76f3b79a00
private def k365 : ℕ := k349 + 0x1e51c28e143401e51c2877300003cbffff867ffff95acad65a8a1995acb4f9a00
private def k366 : ℕ := k349 + 0x1e51c28e143401e51c2877300003cbffff8680000000000003ca1a00000798000
private def k367 : ℕ := k349 + 0x1e51c28e143401e51c2877300003cbffff8680097676f3b79dca37e76f3b79a00
private def k368 : ℕ := k349 + 0x1e51c2a4dc3401e51c2877300003cfcbff868001de76f3b79dca37e76f3b79a00
private def k369 : ℕ := k349 + 0x3cb0d361ac3400f20d351ab5fffcad7fff2b600071eb8f5c7a0d4b6cb8f5e6000
private def k370 : ℕ := k349 + 0x3cb0d361ac3400f20d351ab5fffcad7fff2b6001de76f3b79a0d67e76f3b98000
private def k371 : ℕ := k349 + 0x3cb10c55ac3400f210c4590db116432fff10db121209ef5c7af11b6e6244f7a00
private def k372 : ℕ := k349 + 0x3cb2b595ac3400f22b5867fffffffffffffffffff95acad65e561995acbc91a00
private def k373 : ℕ := k349 + 0x3cb2b595ac3400f22b58680000000000000000000000000007961a00000f30000
private def k374 : ℕ := k349 + 0x3cb2b595ac3400f22b586800000000000000000b5c86243121965648624311a00
private def k375 : ℕ := k349 + 0x3cb2b5a4dc3403cb2b5877300003cfcbff868003c4862431219628b8624311a00
private def k376 : ℕ := k349 + 0x3cb32f15ac3400f232f077300003cbffff867ffff95acad6603c1995acc05da00
private def k377 : ℕ := k349 + 0x3cb32f15ac3400f232f077300003cbffff86800000000000097c1a000012fc000
private def k378 : ℕ := k349 + 0x3cb32f15ac3400f232f077300003cbffff86800c4f8dbc6de37c6578dbc6dda00
private def k379 : ℕ := k349 + 0x7971c2a4dc3407971c28590cbffc46fb8590cc01de76f3b79dca37e76f3b79a00
private def k380 : ℕ := k349 + 0x798000000000000000000000000003cc00000001de76f3b79a001de76f3b79a00
private def k381 : ℕ := k349 + 0x798000000000000000000000000003cc00000003c48624311a000eb8624311a00
private def k382 : ℕ := k348 + 0x79800001e3ec70790a3cee51c1367af250de3f4846cf8a69e7721479cd55224321497520
private def k383 : ℕ := k382 + 0xd4b208f86f5c311ae40ae920daee4fed1b1987596188deb862b313dbcdeb680c0
private def k384 : ℕ := k382 + 0xf302d8ffffc39a2cf0dd592ffbbe4fcc5b997fdfbaf2ff86fb6b93ae3df3000c0
private def k385 : ℕ := k382 + 0xf302d8ffffc39a2cf0dd592ffbc21bcc5c12ffdfbaf2ff86f98593ae3df3000c0
private def k386 : ℕ := k382 + 0xf302d8ffffc4320cf10ae92ffbbe4fe94f1987596197ff8867e5e1dcc000000c0
private def k387 : ℕ := k382 + 0xf302d8ffffc4320cf10ae92ffbc21c07af930ef16197ff8865ffe1dcc000000c0
private def k388 : ℕ := k382 + 0xf302d8ffffc6180cf147a92ffbbe4fe94f1987596197ff8a4de5e2198000000c0
private def k389 : ℕ := k382 + 0xf302d8ffffc6180cf147a92ffbc21c260f9307596197ff8a4bffe2198000000c0
private def k390 : ℕ := k382 + 0xf302d8ffffffff0cfffe2920cf8a4fcc5b9980000000000001e5f0d00000000c0
private def k391 : ℕ := k382 + 0xf302d8ffffffff0cfffe2920cf8e1bcc5c12fffffffffffffffff0d00000000c0
private def k392 : ℕ := k382 + 0xf302d90797c39b1ff0dd592ffbc21bcc5c12ffdfbaf2ff86fd5193ae3df3000c0
private def k393 : ℕ := k382 + 0x14e22d916c80005b1fffe1a3cbbba92fbe1a1e6000000000001e5f0d00000000c0
private def k394 : ℕ := k382 + 0x14e22d916c80005b1fffe1a3cbbbaa22be1a3cbfffffffffffffff0d00000000c0
private def k395 : ℕ := k345 + 0x2d8fc34797f0d2224b3f077a197e1a00001e4fe2b5c42bba711286605aa49a03ad267ffc22cc061
private def k396 : ℕ := k346 + 0x2d8fc343cc0001c79e9387969381e58681e6a6d8f2075b9b21de8a2bf0b219654dbe595735cd161
private def k397 : ℕ := k396 + 0x797fffe38688ec46bcbfe1ae40ae879bc37bcd000ef33fc3b6aac486235c81890c485be0
private def k398 : ℕ := k396 + 0x797fffe387bc3b86f97fe1ae4c31e24311a00000075b7aa4d564ad4dc35c9850d71e8120
private def k399 : ℕ := k396 + 0x797fffeb9752e9067fffe56b0ec97aaad51bccf876f3b75e3063b8a4833e1dbccf864340
private def k400 : ℕ := k396 + 0x797ffff2b7b86f86f98f11ae40af79a99858cdc136f430ddb2dbeb8725aaddbcdeb6ba20
private def k401 : ℕ := k396 + 0x797ffff2b7b86f86f99e41ae447b79a8e218ce0d26f341aa2c5beba58790e189490a8620
private def k402 : ℕ := k396 + 0x797ffff2c5026f8a5397e21a72e286a8a51c09c79f5b41e5f9629f9930b3000f307d8620
private def k403 : ℕ := k396 + 0x797ffff49bd27000001e50cf147a86a8e1dc09cf375b41aa2d4df8a59684218949840620
private def k404 : ℕ := k396 + 0x797ffff49bd270000797f0d0f2e286a8e1dc09cf375b41e5fa4e07994e20000f30f33a20
private def k405 : ℕ := k396 + 0x797ffff681d2707987980000f2e286a8e1dc09c79f5b41e5fb4107996c80000f3079ba20
private def k406 : ℕ := k396 + 0x797ffffa4dd2716c87985b20f2e19867a4e03cc797e1a1e5fb4107996c80000f3079ba20
private def k407 : ℕ := k396 + 0x3cb86800011179a0f86f1e7e1af2fe19b4fd4e0f6c64dc3b75d57c2906f5d241ae40d5dc85f
private def k408 : ℕ := k396 + 0x3cb8680f2d464e40f8a44681e5fffe19b4fd4e0f6c4680077d6b962aec7c52bb1f10d5dc85f
private def k409 : ℕ := k396 + 0x3cb8680f2d464e40f8a44681e5fffe19b4fd4e0f6c4683d375d57c2906f5d241ae40d5dc85f
private def k410 : ℕ := k382 + 0x5b203cb0d00796eedc4678761e9e1dc4670cf108b7400e2638038d7851490e05227e5f10d803e9f
private def k411 : ℕ := k382 + 0x5b203ccf30000686dc46787679be1dcbfe1ae4087abcfbaeaf37595dbcede76022bb5bd0da6225f
private def k412 : ℕ := k382 + 0x5b203ccf30000686dc46787679be1dcbfe1ae4087abcfbaeaf375996b0edf59d22afbb10da6225f
private def k413 : ℕ := k382 + 0xd4a0002d90000e1eae3d71eb8f3e1ae3d5c12ffda44bff6912ffdfc1c5cc485305c81890c482ca0
private def k414 : ℕ := k382 + 0xd4a0002d90000e1eae3d71eb8f3e1ae3d5c12ffda44bff6912ffe1a03cbfffed05e60000001aca0
private def k415 : ℕ := k382 + 0xd4a0002d90000e1eae3d71eb8f3e1ae3d5d05ffda817ff68997fe1a03cbfffed05e60000001aca0
private def k416 : ℕ := k382 + 0xd4a0002d90000e1eae3d71eb8f3e1ae3d5d05ffda817ff68997fe3864bf0796d05d6d0f307b2ca0
private def k417 : ℕ := k382 + 0xd4a0002d90000e1eae40c46b8f3e1ae40d39800aeafa71f63800b6402dccbffc432fff10cc16fe0
private def k418 : ℕ := k382 + 0xd4a0002d90000e1eae44906b8f3e1ae447a930753e4c0687930759695f7d223905c7dbcd71e46a0
private def k419 : ℕ := k382 + 0xd4a0002d90000e1ebda9b86f5b3e1a6e1a385fff8e17feef197ffe1a2d916c6d08a09f0cf8609e0
private def k420 : ℕ := k382 + 0xd4a0002d90000e1ebda9b86f5b3e1a6e1a385fff8e183baf197ffe93b16c9c6d08a83749ba469e0
private def k421 : ℕ := k382 + 0xd4a0002d90000e3cff10cbffc33ffff10ada3ccaea8f32baa3ccb4d3ad973ccdf6e3850d73e8ca0
private def k422 : ℕ := k382 + 0xd4a0002d90000e3cff10cbffc33ffff10ada3ccaea8f32baa3ccb6402d9797f0cfffff0d799aca0
private def k423 : ℕ := k382 + 0xd4a0002d90000e5b5f10d397c33f0cf10ada3ccaea8f32baa3ccb4d3ad973ccdf6e3850d73e8ca0
private def k424 : ℕ := k382 + 0xd4a0002d90000e5b5f10d397c33f0cf10ada3ccaea8f32baa3ccb6402d9797f0cfffff0d799aca0
private def k425 : ℕ := k382 + 0xd4a0006a50000686ae3d71ef5b5c7a6a55b23d353a8f4d4ea3d35996b0dec5acb1316b0deb68000
private def k426 : ℕ := k382 + 0xd4a0006a50000e1eb208f86b96d61a6c342920ea1e4fd6cc997fdfc188d72248ce9b1894909d340
private def k427 : ℕ := k382 + 0xd4a0006a50000e1eb208f86f5e171ae4479bda97bb77c952be60b63ff10cbffc6180cf149835340
private def k428 : ℕ := k382 + 0xd4a0006a50000e1eb208f86f5e171ae4479bda97bb78bc52be60b63ff10d397c618fff149835340
private def k429 : ℕ := k382 + 0xd4a0006a50000e1eb208f86f62d61ae5b4292497be50bee2197ffffff0df300005a2d0000035340
private def k430 : ℕ := k382 + 0xd4a0006a50000e1eb208f86f62d61ae5b4292497be51b1e2197ffffff0dfa98005b200000035340
private def k431 : ℕ := k382 + 0xd4a0006a50000e3d02d8ffffc39a2cf0dd4a2daa1aa3491f23d35996b2b595b07f1586000035340
private def k432 : ℕ := k382 + 0xd4a0006a50000e3d02d8ffffc39a2cf0dd4a2daa1aa385df23d35996b2b5a4e172176c000035340
private def k433 : ℕ := k396 + 0xb6403cb86807954562d8f8696c7e1a797e1959dd4df8a464dc3b75d40fa9069ab241a6a8d5982df
private def k434 : ℕ := k396 + 0xb6403cb86807954562d8f8696c7e1a797e1959dd4df8a464dc3b75d40faaec7c5241a6a8d5982df
private def k435 : ℕ := 0x1e6001ed98003ea6000fb4e7cd6c80f3003cc007988a1c800f300003d39879c2720f307983cc000003b65
private def k436 : ℕ := k435 + 0x5b203cc000000000000000000000000000000000
private def k437 : ℕ := k435 + 0x3cbffff86433ff867fffffffffffffff867ffffffffffffffffe1a0000000000000000000
private def k438 : ℕ := k437 + 0x3cc03cc000000000000000000000000000000000
private def k439 : ℕ := k437 + 0x716e7ff2b60003c83400797ff0d001338c0000797ffc3400f3fa97fffffffffd60
private def k440 : ℕ := k439 + 0xf2fe1a3cda94079ea534ae800d55dd81a86b9527cae549f2b7a9407a76cc00
private def k441 : ℕ := k440 + 0xf300003d94a007cd29a8c8666a40df3d49e53032f94c0ccf6ae197ff0d0000
private def k442 : ℕ := k439 + 0x3cbffff0d00001e5fffffff0ee5fffe937fff867c33e19f0d7224a1be60f6cc00
private def k443 : ℕ := k442 + 0x1e600007983cc1e60f307981e6000000000
private def k444 : ℕ := k435 + 0x3c833ffff417387893871e7fc442286b42d680e40cde5c33ff956e07749ba4dcad83dd70b9f
private def k445 : ℕ := k444 + 0x79f9800000000
private def k446 : ℕ := k444 + 0x1a94d4a00035280006a4ffffffffffffffe1be60000000000000007906800000000
private def k447 : ℕ := k446 + 0x6a50001a93ffc340000000000
private def k448 : ℕ := k446 + 0x79800000000000000000000000000000000000000000000000
private def k449 : ℕ := k448 + 0x6a50001a93ffc340000000000
private def k450 : ℕ := k444 + 0xef34d4a00035280006a5001a940006a4ffe29300006a50001a94007906800000000
private def k451 : ℕ := k450 + 0x1da9c0000000000000000000000000000
private def k452 : ℕ := k444 + 0x79433fffffffffffffffffffcad7fff2b5ffffffffff2b5fffcad7fff95b00000000
private def k453 : ℕ := 0x1e6003d3983cc1e6079801e67980799e601e6798f3003cfcc00f379803cc1e607987981ed98003df97304
private def k454 : ℕ := 0x1e60079f9801e7e6003cc0222c00088b3cc0f307a730f303d008c0798f3079800f4e6f35b5cc00f30b245
private def k455 : ℕ := k454 + 0x3cbfed04f2ffffffff8687980e4c33c7fb0bfff1c28e1bbcb386f3efadbbcee5520
private def k456 : ℕ := k454 + 0x1e6000000005757cc16c8b646a535191b00c84e583288570e2c8f212b23c66894f2169bb20
private def k457 : ℕ := k456 + 0x79897df0d0000000000
private def k458 : ℕ := k454 + 0x3ada0000b6401c7a00071e4342e82859c2fffc6cf3ff95a8678a4c6a3283e923b402eb1f8bf
private def k459 : ℕ := 0x1e600f37980001e600f30000f31e603cc1e60f3007983cc7983cc07983cc79803cc0000f379803d59f084
private def k460 : ℕ := k459 + 0x3cbffff49c00e3d5b24823e1ae3d79fa6f52233c3b9f97c51ee54c001e5f2aee17ff686381
private def k461 : ℕ := k460 + 0x1de76f3b79a001de76f3d5fa00
private def k462 : ℕ := k460 + 0xf300003cbffff868001de76f3b79a001de76f3d5fa00
private def k463 : ℕ := k462 + 0x1e60f30797ffff0d0f30798000
private def k464 : ℕ := k460 + 0x6a53529a940006a535190cbffc432fff10cc01de76f3b79dca37e76f3d7e000
private def k465 : ℕ := k464 + 0x1e60f307983cbf0d0f30798000
private def k466 : ℕ := k459 + 0x3cc0000000003db2e1af6cbe1dcbfffc34b6395affffa4e3cb8e183cc1e60fa1e8000798a80
private def k467 : ℕ := k466 + 0xb640002d900003cc000000000000000000000007980001e6000000000000000
private def k468 : ℕ := k466 + 0x6a4ffe19ffff867fffd27000000000000001e41a00007980001e5ff86f9800000000
private def k469 : ℕ := k468 + 0x809e800000000
private def k470 : ℕ := 0x1e607987983cc1e6001e9cc1e60f307980798f3003ccf300f33cc01e67987980799e601e9cc003dd37b04
private def k471 : ℕ := k470 + 0xd4637cbff0df2fff8a4c001a940006a50000d49fffc33ffff0d0003cc0000000000
private def k472 : ℕ := k471 + 0xb640002d900003cc00000000000000000000003cc0000f30000000000000000
private def k473 : ℕ := k472 + 0x2c9d00000000000000000000000000000
private def k474 : ℕ := k470 + 0x77963462b70d18adf86f1e8ef3349fbccd277799c338e17ffe38600000000025f800
private def k475 : ℕ := k474 + 0x16c80005b200007971c30b6070c2da6c803cc71e8001c79ffc70bfffda0800
private def k476 : ℕ := k474 + 0x183480060d200081172b60b60ad82da6c803cc71e8001c79ffc70bfffda0800
private def k477 : ℕ := 0x1e60f307980001e600000000799e607980000799e6003cc0003cc00003cc1e603cfcc01e679803d1d31a4
private def k478 : ℕ := k477 + 0x16c61a000000007961a003cbfffd27000000779a03e693ffff8680002604c0
private def k479 : ℕ := k477 + 0x79807961a0000000079619ffffffffd27797ffffe1a0003cbffffa4e00025f740
private def k480 : ℕ := k479 + 0x16c7ffffe1a000000000
private def k481 : ℕ := k479 + 0xf30000000000000000003cbffffff868000798003e2c7ffffe1a000000d80
private def k482 : ℕ := k481 + 0x1e5ffc3b9800000798000000000000000797fffffffca0
private def k483 : ℕ := k482 + 0x3cbfffffff8680000000000000000000000000360
private def k484 : ℕ := k481 + 0x1e5fa4dffff8680079f9801e600003cbfffffffe19fffffffffffc34360
private def k485 : ℕ := k484 + 0x7980000000000
private def k486 : ℕ := k484 + 0x1e5867fffe19ffffc3400000001e600007980000000000
private def k487 : ℕ := k484 + 0x1e5868079619ffffc3400000001e600007980000000000
private def k488 : ℕ := k484 + 0x5b200007980000000000000000000000000000000079800003cc000
private def k489 : ℕ := k484 + 0x5b20000799e5868079619ffffc3400000001e6000079800003cc000
private def k490 : ℕ := k477 + 0x3d39816c80000000000798000000797fd28e60000779a03e693ffff868000260160
private def k491 : ℕ := k477 + 0xf3079816c619fa4e00007980000b63fffd28e6003d379a03e693fe930680002606a0
private def k492 : ℕ := k491 + 0x1e605b1ffffffe19ff49bfffffe19ffc34000000000017417fffffffac0
private def k493 : ℕ := k492 + 0x797ff867fffe937fffa4e0000000000
private def k494 : ℕ := k492 + 0x79800000000000000000000000000000
private def k495 : ℕ := k492 + 0x1e600007980001e5fffffffffffffffff8680000000000
private def k496 : ℕ := k495 + 0x7980000000000
private def k497 : ℕ := k477 + 0x3cc0000f3109c61a1e60000811800003d397fd27000000779a03e693ffff8680002604c0
private def k498 : ℕ := k497 + 0x1e5f868f2fe1a1e600007980000000
private def k499 : ℕ := k498 + 0x7970d000000000000000000000
private def k500 : ℕ := k497 + 0x797ff8a4bffe21980001e6000000000
private def k501 : ℕ := k477 + 0x1e600007987aec61af300003d3961af33cc03c92700f300779a03e693ffff8a4c0026f7c0
private def k502 : ℕ := k501 + 0x1a9400000000
private def k503 : ℕ := k501 + 0x1e50d0079433ffff0d0000000000000007943400000000
private def k504 : ℕ := k503 + 0x7980000000000000000000000000000
private def k505 : ℕ := k477 + 0x5b20001741816c8000000003d3961be63cc03c92700f300779a03e693ffffa4e00026f7c0
private def k506 : ℕ := k477 + 0xf300003cc03e2c61af300003d398000000797fd28e60000779a03e693ffff8a4c00260160
private def k507 : ℕ := k506 + 0x7943401e50d0001a93ffffffffffffffe21980000000000000007943400000000
private def k508 : ℕ := k506 + 0xef3b943401e50d0001a93fe2197ff8865ffe21980000000000000007943400000000
private def k509 : ℕ := k477 + 0x7980000000f316c656c0000f3079619ffffffffd2922c0000d4a03cfcbffffa4e00062c160
private def k510 : ℕ := k509 + 0x1e6000000000000000000003cc0000f2fffe1a000000000000000000000000000000
private def k511 : ℕ := k510 + 0x3cc00000000000000000000000000000
private def k512 : ℕ := k477 + 0xf30000000f3090461a1e6000081180000001e5fd27001e603ada03d76400016c8000260160
private def k513 : ℕ := k512 + 0x5b1ffff0ee6000000000000000
private def k514 : ℕ := k512 + 0x3cb86786807961a01e5867e938000000000007799fe19ffff867fffe386000000000
private def k515 : ℕ := k512 + 0xf2f8678681e5e19fffffffe1a1e5fe1a798000000000000000000000000000000000
private def k516 : ℕ := k477 + 0x3cc00000001e5fffe56c0000f307961a00000000001e6003cbe19fe386000025f7ffffff880
private def k517 : ℕ := k516 + 0x3cc0001e60000000000
private def k518 : ℕ := k516 + 0x5b216c9a93ffff0cf869e600b63fffd270000007980058fd3fe983effffe94e20
private def k519 : ℕ := k477 + 0x3cc00000000001e61fcc61a7980000fa980000b6b97fd27000000779a03c83400071e8000260820
private def k520 : ℕ := 0x1e60f56718003ea60f307aee661e601e6003db3003ccf3003ccf301e679e2b8079879807aafc03d433844
private def k521 : ℕ := k520 + 0x17f7bfffa4e006684000000000
private def k522 : ℕ := 0x1e616c87980001e603cc3cc1e60f301e61e6079ad900f379800f300003d398007b66001ed98003d7ff9c4
private def k523 : ℕ := 0x80000000200000000800000002000000800004040000010100000020400000041000000002000010008000040010001800020000000020000000080000400100001800200e50e6426
private def k524 : ℕ := k523 + 0xfffffffffffffffffff7ffffc8c00000002ffffffe8bffffffe100000007e3fffeffffffffbfff3ffe801ff007ffffff01ffffffc07ffbfffffffe80000023fdf800
private def k525 : ℕ := k524 + 0x400000000ffffffff8fffffff040003fff800017ffdffffffff81c0000000000000000c0017fe00ff8000000fe0000003f80000000100000000318020800
private def k526 : ℕ := k525 + 0x40000000000000000000000000000000003ffffffff18000000000000000
private def k527 : ℕ := k525 + 0x80000000200000000400000000800000000000000000000000040000000000000000000000000000000003ffffffff18000000000000000
private def k528 : ℕ := k527 + 0x80000000200000000400000001e80000000000000000000000000000000000000000000000000
private def k529 : ℕ := k523 + 0x40000000800000000fffffff80fffd03ffffff40fffffff3c000000010000007fe0100000f7ffffdfff23fe81ffe0410003fe003fffff900ffc001403fe81fe001b9bd701
private def k530 : ℕ := k523 + 0x800000002000000007ffffff81fffc7c00ffffff00400003bffffffdf00400fffe0200300f80000bfff023ebfffe080000bfe00000fff80fffdfff0fffe9ffe0f1afbd701
private def k531 : ℕ := k530 + 0x7e0000000000000007dc000001f800ff8000003f0000300fe0000003fe0003000200000
private def k532 : ℕ := k530 + 0x7fffffff3ffffffff000000001ffffff00ffffffc03ffffff00fffebfc0400000000000000000000700000000000000000000000000
private def k533 : ℕ := k530 + 0x7f800000ff0000001fe0000001fdffffff00ffffffc03ffffff00fffebfc0400000000000000000000700000000000000000000000000
private def k534 : ℕ := k533 + 0x7fff00001fffc00007fff00001fffc00000000000000000000000003fff000000000000000000
private def k535 : ℕ := k530 + 0x7ff80070fff0001c1ffe000001ffe001bff0ffffe7fc3fffffff0ffffe3fc3ffffa0000000000000000300000007000000003000200000
private def k536 : ℕ := k530 + 0xfff87ff03ff01ffc0ffe000003ffe1ffbff7ffffe80c00000000fffffe3fdfffffa00000000000000003000007ff000000003000200000
private def k537 : ℕ := k536 + 0x7fffffff3ffffffff0000000020000000000000000000000000000000000000000000000000
private def k538 : ℕ := k530 + 0x5fffffffffffffffff000087feffff4fffc00001000000021ffc00003ffdfffff0002010058013fffffffa0fff500003ff000011ffe580003ffe3fff200408180
private def k539 : ℕ := k538 + 0x40000000000000000000000000000000c000003feffffffffe0000000000000004000000400000000800000000000002000
private def k540 : ℕ := k524 + 0xfffff0004000000010000000010003affffffffc4000003b00000001e10001ffc0c220010fc00020000c000001ffff820040f1e080103c7820000f0001ffffe1f17131b01
private def k541 : ℕ := k540 + 0x7dfffffe0000000007dffffffffffffffffffffffdffffffc0000000000000000000000000000
private def k542 : ℕ := k541 + 0x2040002007ffffff820000000000000000000000200000040000000000000000000000000000
private def k543 : ℕ := k540 + 0x400000000000000001001c0000000f0fcc0001c00100003bff807dffbefe017effc0082003f00007fbfeffffffff2e007fffc37ffffff20001fffffdfdfed7e00
private def k544 : ℕ := k543 + 0xffffffffffffffffffff3fffffffdffffffffffffffffeffffffff800003fffffffffffe000000000000000
private def k545 : ℕ := k540 + 0xffffffffdffffffff8000000013ffc30028fff03c001ffc000001ffc3f0002002f00603effbfffeffff02803fbff02de052f007f804bc021e010f0007e0440001e0004400
private def k546 : ℕ := k545 + 0x17ffffffffc003cffd70004c001e003fffffe003c0027bff90fd8040004007f0000fd8040003fd21facffd807fb3ff7e1fef000781fbbfffdffff7c00
private def k547 : ℕ := k545 + 0x6000000000000000008fffeffd6ffffdfffeffffffffdfffdfffffffd00000c00000000fffffdffdffffff5ffaf7fd8fffa5ff5effeeffffbffbdffdf00004000
private def k548 : ℕ := k523 + 0x40000000800000000ffffffff8ffffc7c07ffffff02000003bffffffdf020000ffe07fff40f7ffffd022fffe83ffe2008003fe010000ff801ffbfff801fe8000039c7bd701
private def k549 : ℕ := k523 + 0x800000002000000007fffffff9ffffc7c00ffffff00400003bffffffdf00400fffe8020308f7ffffc1ff801ec00000001003fe0003ffff8400fc4071003e7ffe3f1b1bd701
private def k550 : ℕ := k549 + 0x7fffffff3ffffffff000000001ffffff00ff81dfbfbfffffffeff80dfc03fe07ff007fffffc100003ff01bf7fffc01fffcfffe00000
private def k551 : ℕ := k550 + 0x7fff00001fffc00007fff00001fffc00000000000000000000000003fff000000000000000000
private def k552 : ℕ := k549 + 0x100600000003000000ffe0000087ff000007ffc7fffd0000001a1ffbff00ffffdfc0708000000007fdfc03ffffff0fc007ffd00007bff1fbf8f1bc00001c420e028ff
private def k553 : ℕ := k523 + 0x40000000800000001000000000800003fc04000eff080001e3c000001bf0100000fe007ff04f7ffffc0ff007e803fe0208003fe0100003f801ffc0ff001fe83fe015b8bd701
private def k554 : ℕ := k553 + 0x7fffffff3fffdfffeffff80001fffdfffee3800000
private def k555 : ℕ := k523 + 0x800000002000000008000000017ffffcfc007fff3f001ffff3bffffffff00200007e023ff10f7ffffc1ff023e801fe090000bfe00000fff80fffdfff23ffe9ffe0f1afbd701
private def k556 : ℕ := 0x80000200200010000800000082000009000000900000010400000009000000022000000080400000208000000804000002010080000010200000040800000100000200201090c5c26
private def k557 : ℕ := k556 + 0xe0000000000000000000000000000000000000000000000000000000000000000
private def k558 : ℕ := k556 + 0x7fff80001fffe0000000000002000000000000000000000000000000000000000000000000000
private def k559 : ℕ := k558 + 0x1ffffffffffffffffe00000000000000000000000000000000000000000000000
private def k560 : ℕ := k556 + 0x3800000000000078000000f00000000780000001e00007fff80001fffe00007fff80001fffe000000000000000000000000000000001e0000000000000
private def k561 : ℕ := k560 + 0x7ffffffffffff87ffffff0ffffffff87ffffffe1ffff8007ffffe00ffffff8007ffffe002000000000000000000000000000000000020000000000000
private def k562 : ℕ := k561 + 0x7ff7fffffffc00000000800002022000000000000000000000000000000000200000000000000
private def k563 : ℕ := 0x8000200020001900080006400200019000080004001000080002000080002000200040000040320000800c800010032000010040800004008000080d800000814a000020421087b26
private def k564 : ℕ := k563 + 0x7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffe0000000000000000
private def k565 : ℕ := k563 + 0x100000000400000000fffffffffffffffffffff000080001ffff000000000000200000000800000001fffffffffffffffffffffffffffffffffe0000000000000000
private def k566 : ℕ := 0x800040002000000008000000020000000080002000200008000000008000000010008000020000000080000000080000000100c4000020100000080140000100040000201110ffca6
private def k567 : ℕ := k566 + 0x80000000100000000000000000000000000000000000000000000000000000010000000000000000100000000
private def k568 : ℕ := k566 + 0x40000000000000000000000000000080000800000001000040000001fffff90000800000013ffffffbc0000001000000006bffffffffc0000000ffffe800
private def k569 : ℕ := 0x800042002000008008000010020000040040002000040002000200020000200020008000020020000020080000100200000100c0000020040000020c00000200400000201210faf26
private def k570 : ℕ := k569 + 0x2000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def k571 : ℕ := 0x80006000200000000800000002000000008000200020000800080001000000002000c000020000000080000000040040000100c0000020200000080000000100000000201090ffc26
private def k572 : ℕ := k571 + 0xffffffffffffffffffffffffffffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffdffffffa07fffffffffffffffffffffc000
private def k573 : ℕ := k572 + 0x20000000000020000000000000000000000000000000000000000000000000020000002000000000000000000000002000
private def k574 : ℕ := k573 + 0x4000000000000000000000000000000000000000000
private def k575 : ℕ := 0x3b9aca00004a817c800012a05f20001ebbd02800012a05f200003b9ace30e23400003f5476a0007823ff280010c388d00000fd51da83b9ca6d65003b9aca0773d07770d6500ee7389c4680ee6b281deb3265000079126c2cd653b9ad1735947735940010cafc2a2e6b2f7399a88b09
private def k576 : ℕ := k575 + 0xee2f8d36000ee2f8d3601dc5f1a6c003b8be34d8003b8be34d8737bcd4c488e2f8d35ffff890606ca10b4b08cfcec764728d800000000ee6ab0ca6c00000000000000000000218700dc77300000000000000000
private def k577 : ℕ := 0x2b3fb00000000acfec0567f602b3fb00acfec0acfec0567f602b3fb01037e20acfec01b07ce159fd802b3fb0567f600acfec0159fd80567f62b3fb00acfec02b3fb00567f60567f60159fd800000002b3fb00000000acfec0567f6002b40067f6000567f6567f6000567f60d83e700acfec00000000acfec00000002b3fb567f60000ad553f6000015a02e7f60000159fe583e70002b5ac2b3dfd841a2a
private def k578 : ℕ := k577 + 0x567f60000000000000159fd80000000567f6000000029e5b2800000081bf10000000288bb50000000a796ca000000159fd80000000567f6000000001037e1ffffffd4c04ffffffffd4c050000000048fb7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def k579 : ℕ := k577 + 0x2b3faffffffa9963fd800000acfebfffffffaa2d9ebfffffefc828cfebfffe5c0387860282b3faffa980a0acfebffea607ea537b9d4c050b7ceabfd4c05af5c3b9fa980aae58bd80567f5fd61a4d82b3faf586960e930a0288bafada9d7faee890981f9fd800000b7ceabfa98353fafffff7e4bbfebffffdf92ea930a000206a5c0f67f600025d7ba0000159fca7c23cfebfefc81ded7eab100
private def k580 : ℕ := k579 + 0x51176a0000000000000000000adabbec0000029e5b2800000000000000000003d7e8e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def k581 : ℕ := 0x2d1e11f1ce00003865966e418000b74a28e654e00003865966e418000b74a28e654e00003865966e4180002feff310eae00003870ddf2be4dbc26b631977b3640f8e7b47847ccdbc26b84f00528d51ea2bbb300f00a0f08fc6d597d7320f8e7b47847c7923c23e3a748ed6d030e70168f638f47077f9cb48edc73f3253a1a3c29875e3e39cb48ed6d030e7001694b25ee777f9c168f0e9ca93e504f0ea24d007826de11f1ce5a3c254c8cea24d0078050785e6cd5a5a23bc8cea24d0077fc91e11f1d9fbfcc70c9924c0a23e66de1563664e296d
private def k582 : ℕ := k581 + 0x2d12ca6d518c8b476ded6a87190002d12ca6d518c8b483350f908fe4000b3c3cf7f70c8b47831382f07190002d0782e8d51900000000000000000000016a5925e1da8c63fffffffffffffffffffa5c3dc1c640000000000000016a58c05e322c548000000000000000000000000
private def k583 : ℕ := 0x767f9de620651200001d9fe779890643bbcc48321dde624190eef3120c8777988199d5fb6740045abe2066757ed9d00116af890643bbcc48321dde620654d3fcf10b01a028819534ff3c42c0680a20651967f9de62065120767f9de627cd0bde6223f1077989f342f798854844ef310354ffdb3669c5ce3988246076cd96bd769f386b226e620db919de62066ebfe779fe98e266206c79f9de70d644dcc40cdd7fcef3fd31c4cc42a4227798836e467798f813e5e620db919de62f3505bcc42a422779888fc41de620a051cef31f027cbcc447e20ef32dd27079888fc41de6223f1077988281473bcc7c09f2f3111f883bcc447e20ef3111f883bcc40ca2400001d9fe77988194480000767facb61421d60ca24ecff3bcff4c71331032ff7facb61421d60ca24ecff3e933e7d88c26045fe77a7518804c40cbfdfeb2d850875832893b3fcef4ea3100988197fc3c0fe35dec6843119db02bb0

/-
FAR nonhalting certificates for write-0 transition at state 1 blank, hole at (3, 1).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/
private def g0000 : PLift (Goal 0 0 0 0) := ⟨solve0 [k282 + 0x21000040001000000000f8003e0000000]⟩
private def g0001 : PLift (Goal 0 0 0 1) := ⟨solve0 [k300 + 0xc0003c000f0003c0000000]⟩
private def g0002 : PLift (Goal 0 0 0 2) := ⟨solve0 [k293 + 0xfff837fe0c0002fffff000]⟩
private def g0003 : PLift (Goal 0 0 0 3) := ⟨solve0 []⟩
private def g0010 : PLift (Goal 0 0 1 0) := ⟨solve1 [[k282 + 0x300004000000ffc0400f8003e0000000], [0x207820c4089e0, k300 + 0x3000000000000, 0x207820c4089e0, k128 + 0x400000000040000000000000000, k50, k292, k50, k423 + 0xf2fffc70c003c83480da4d1115f0d80db49323d906a5b6475b6d88e5531c9bd8b5e219b54dbeff, k400 + 0x88affff0cff867fe228c2f48253730ed6d007d53981d5e8643cbf0cf8a40, k406 + 0x111686ca71e7867e1dcc03ce22c0b630cffffbf834ee7c0b17b121799f0c8a40, k99, k43, k290, k43, k39, k406 + 0x7799f867867e1dcc03cc0000b630cffffbf834ed890b17b121799f0c8a40, k99, k547 + 0x17ffffffffb043e02220000e087f040000000007e01ffc04001f7f00ffffffe01ffff7fe01fffdc03fd821f00ffdffff0400007fc03fdfffefff00400, k290, k133, k133, k300, 0x100a8c00a00120004805008040200802160105922, k280 + 0x4000000003fff3fffc00000000, 0x100a9400a00120008805008040200402160105922, k99, 0x100aa400a80420010805408140201002150105d22, k126, 0x100ac400b00420020805808140201002160105922, k99, k287 + 0xffffbffffff803fdfffffffffff000, k99, k280 + 0x200008000000003fff3fffc00000000, k126, k371 + 0xf300000000000f3003cfcc00f2ffffe1dcc00079800003cc000798445800, k116 + 0x7fe01ff7ffef803bdefffffffffb000, k361 + 0xf300000000000f3003cfcc00f2ffffe1dcc00000000003cc000000079800, k300 + 0x1000040000000, k292, k379 + 0x16c800000000016c8003cc0000f2ffffe1a01e60f307985b1f0d0f30b64000, k379 + 0x3cc0000f2ffffe1a000000000000000000000000000], [k282 + 0x500004000001ffc0800f8003e0000200], [k22, 0x1e610246c803d1b200f3f308118008118000811a047e9cc79fd4c1e7e9cc9859bcfea61e679803d1d31a4, k497 + 0x4bb34012ed66d6383ca1a0078fee7ffffc2cffe2d925f7ff8ffdfc196c0000797fffe19340, k545 + 0x195280000654a000019527c00093fd700103fffe000cffffe003cffffc03903db26530800c99500fdb265400fd607a9005807fa4076aa93f007f87fbc01e2212abfff, k532, k545 + 0x4003d0006ffffc003e001fffffdfffc003fc03cfff7fc03ffffff00fffd7fc03fffd1ffecfff8000a3ff5e000f000f7ffdbffddfff00000, k563 + 0xc0000000000000000a80008000ffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffe0000000000000000, k552 + 0x2000003ff00000000a00006fc00000efffff8006000000023f000000effc0201300000804e00002013bff00086ffffc001000000caaffff416b3fffffffffe1500, k477, k506 + 0x1a7d381d6d0001a8c67ffffff88662d72197ff8865fc196c000075b3ffe196a0, k533, k564, k565, k22, k16 - 0x10000, k16, k16, k17, k252 - 0x40000007fffffffffffffe000003f80, k17, k0, k10, k10, k0, k46, k0, k46, k128, k128, k18, k96, k18, k2, k29, k69, k29, k2, k46, k2, k46, k69, k131, k69, k131, k9, k9, k0, k30, k11, k30, k0, k0, k11, k371, k11, k361, k18, k96, k18, k2, k29, k69, k29, k2, k46, k2, k46, k69, k69, k379 + 0xf300000000000f3000000000000000000001e60f307983cbf0d0f30798000, k379], [k282 + 0x900004000003ffc1000f8003e0000400], [k292 + 0xc000c000300000000], [k282 + 0x1100004000007ffc2000f8003e0000000], [k17, 0x10088c002201200048011080042059040401059a2, k17, k17, k36, k563 + 0x40000001100000004400000010f8041bfff000fffffe00207fffe001efffc00401bfce010000000087fffde001ffffff8000000f7ffff8ff0987fffed6200000000012000, k36, k17, k54, k37, k54, k563 + 0x3ffff7fffffffdbfffffff7ffff8041bfff000fffffe00207fffe001efffc00401bfce00fffffbfffffffde001ffffff8000000f7ffff8f47ffffffed6000000000012000, k318 + 0x798000798000071e8001e600000000001e23b98002045fff065b00000009c0, k478 + 0xf30e3d00018ae00071e80000000007980001e5fffffffffffffffffffffc34000, k282 + 0x210000040000fffc4000f8003e0000000, k17, 0x80002100a0001942380006508e00019423000104000000280000001100000004100000010040000020800ca11810010804010000800008008000010ca1180081080000204211a1b26, k17, k17, k36, 0x100814000c0120008800408008200402140105f22, k36, k17, k54, k37, k54, k282 + 0x40100007ffffffc07fff7fe3e0000580, k292 - 0x40000000003fff3fffd00000000, k282 + 0x804000100003ffc1000f8003e0000400, k280 + 0x800020000000020000000000000000, k280, k282 + 0x201000040000fffc4000f8003e0000000, k280, k294 - 0x83801f03ffc0ffff000, k211 - 0x100fffe40001003e0000000000000000, k535, k222 - 0x301fffe80002003e0000000000000200, k128, k129, k130, k128, k131, k369, k369 + 0x3529a94d4a0000d4ba94d4a000, k370, k213, k536 - 0x7f8000001fe000000000000001fe00070000000fc0000001f00000001c0000000000000000000000000007f8000000000000000000, k224, k128, k129, k130, k128, k131, k359, k359 + 0x3529a94d4a0000d4ba94d4a000, k360], [k282 + 0x210000400000fffc4000f8003e0000000], [k290 + 0xfc0fff040007fffe000c000300000000, k400 + 0xf2ffff0cff86470c0f249bfbf3738670d790a4c1e409daa0433f0cf8a40, k290 + 0xfc1fff080007fffe000c000300000000, 0x20f7a1e4089e0, k567 + 0xfffffffffffffffffffffffffffffffffffffffffff7fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffff00000000, 0x20f7a1e4089e0, k0, k1, k1, k0, k2, k0, k2, k352, k351, k282 + 0x200400010000fffc4000f8003e0000000, k289 - 0x8000200000000001000, k282 + 0x200800020000fffc4000f8003e0000000, k280, k297 - 0x30000400000080001f3fffd00001000, k280, k297 - 0x20000000000080001f3fffd00001000, k290 - 0x3fff3fffd00000000, k405 + 0x260ec7f867f0ce9380f48afe9c833867fffea2e1d6dd4e751e19e19f0c8a40, k535 + 0x23f8000008fe000000000000008fe00070000000fc0000001f00000001c0000000000000000000000000023f8000000000000000000, k405 + 0x1e5ffff867f0ce9380f3f3003c833867fffe56c3cbf0ce751e19e19f0c8a40, k376, k378, k378, k377, k376 + 0x79800000000000000000000000, k376 + 0x7890c486234001d70c4866000, k376 + 0x3cb2b595ac3400f22b58680000, k376 + 0x1e51c28e143401e51c28e18000, k21, k565, k21, k11, k12, k12, k69, k11, k69, k375, k368, k549 + 0x400018408fffffff8400018409c21003feffff27ffc7ffdd000308400ffbff107fc0104490800c20e808010451feffff004003ffc10007bff01bf82ffc02001c420de3dff, k536, k549 + 0x400018400fffffff8800018403c21103feffff47ffc7ffdd000308440ffbff107fc0104390800c20e808010445feffff004003ffc10007bff00bf86ffc04001c420de3fff, k365, k367, k367, k366, k365 + 0x79800000000000000000000000, k365 + 0x7890c486234001d70c4866000, k365 + 0x3cb2b595ac3400f22b595b0000, k365 + 0x1e51c28e143401e51c28680000], [k296], [k211, k302 + 0x1e0000000000f00000004f0003c000000, k222 - 0x100004000000000000000000000000, k112 + 0xe00037ffff837fdffffffffffb000, k282 + 0x801000040003ffffffffbffff0000400, k297 - 0x3f0007c000007d001f0000000001000, k237 - 0x100004000000000000000000000000, k302 + 0x10000000000000, k211 + 0x1e0000000000f00000000f0003c000000, k112 + 0xe00037ffff837fe007fffffffb000, k211 + 0x3e0000000001f00000001f0007c002000, k297 - 0x3f0007c000007d00200000000001000, k381, k380, k547 - 0xcffc1ffdffff01ffc0ffdffffffffe1ffc00000000800000000010000007fe000001c00027fdf00001fff8ffffffee40002000100100000, k211 + 0x100004000000000000000000000000, 0x100814008002200088040084002040040401059a2, k222, k124 + 0xe00037fffffffffffffffffffc000, k282 + 0x802000080003ffffffffbffff0000400, k237, k222 + 0x1c0000000000e00000000e00037fffe00, k237, k222 + 0x3c0000000001e00000001e00078001e00, k280 + 0x2000080000003ffff0000000000000, k297 - 0x3e00078000007d00200000000001000, k211, k568 + 0xffffffffc00000000fffffffffffffffffffff7ffff8001ffffeffffbffffffe000007007f8000001ec00000043ffffffeffffffff94000000003fffffff00001800, k222, k100, k101, k349, k101 + 0x800020000000, k100, k100 + 0x2000080000000, k349 + 0x3c48624311a000eb8624311a00, k350, k280 + 0x800020000000400000000000000000, k349 + 0x6a53529a940006a53527fffe19ffff867fffe93067c5241a0dc3067c33ddd40, k282 + 0x20100004000100000000f8003e0000000, k282 + 0xf8003e0000000, k294 - 0x80001f03ffc0ffff000, k545, k535 + 0xff8000003fe000000000000003fe000f00000003c0000000f00000003c000000000000000000000000000ff8000000000000000000, k372, k374, k373, k372 + 0x79800000000000000000000000, k372 + 0x7890c486234001d70c4866000, k372 + 0x3cb2b595ac3400f22b58680000, k372 + 0x1e51c28e143401e51c28e18000, k395 + 0x16c800000000000000b6400000000000005b4e846c800000000000000000, k537, k395, k362, k364, k363, k362 + 0x79800000000000000000000000, k362 + 0x7890c486234001d70c4866000, k362 + 0x3cb2b595ac3400f22b595b0000, k362 + 0x1e51c28e143401e51c28680000], [k300 + 0xc000f0003c0000000], [], [0x20982104089e0, 0x20982104089e0, k73, k73, k76, k93 + 0xdfe0000, k76, k69, k82, k69, k82, k172, k90, k69, k90, k69, k172, k69, k474, k476 - 0x16c80005b200007972b60b60ad82da6c803cc6a50001a93ffc70bfffda0800, k410, k433 + 0xe9fb803a7ee00716e8f2e0e9fcb83a5937fc341de6800779a03cb868025f800, k544, k333, k76, k93 + 0xdfe0000, k76, k69, k82, k69, k82, k90, k69, k90, k69, k69, k575 + 0x1a13b8600002cb4178000000000000002cb4178000000000b2ee34b52f9cce41660007dba8217fffffffffffffff1196f123ea6575bc2edcd35f88ca6c000000ed7cb4763b98684ee17e218874f312f7c945b43fffc81edb2ca6b903dc53ff6a8d44b6594d08c6dc01b00, k336 - 0x16c80005b200007970d00b603402da6c803cbffffffffffff867ffffda0800, k543, k453, k468 + 0x7783381de0ce03bc568ef3349fbccd25937fc346a50001a94007906800445800], []]⟩
private def g0011 : PLift (Goal 0 0 1 1) := ⟨solve1 [[k282 + 0x2010000401000000000f8003e0000000], [k282 + 0x21000004001000000000f8003e0000000], [k282 + 0x4020000801000000000f8003e0000200], [k282 + 0x300000040000ffc0400f8003e0000000, 0x2073a0c4089e0, k303 + 0xffffffffffff7fbfe02fffffffff000, 0x2073a0c4089e0, k99, k45, k134, k45, k99, k303 - 0x8040200000000001000, k99, k303 - 0x40000000000080401feffffc0001000, k134, k133 + 0x8000200000000, k282 + 0x500000080001ffc0800f8003e0000200, k17, k550, k17, k0, k1, k1, k0, k2, k0, k2, k413 + 0x1e586800000001e58590ccd4645158590ccd86467cbc9219628b67cbcb0000, k413 + 0xf286800000000f28590ccd4644228590ccd67e67cb4f9dca37e67cb518000, k230, k292 - 0x3fffffffff3fff3fffd00000000, k240 - 0x200007ffffffffff07ffc20004000, k132, k254 - 0x20000800000000000000000004000, 0x100ac400b001201608058081602001040041059a2, k566, 0x100ac400b002201608058081602002040081059a2, k0, k1, k1, k0, k2, k0, k2, k416, k415, k296 - 0x380000000000000000000000000, k302, k550 - 0x80000000200000000000000001ff0100017fc03ffffff0100007fc04000600000000000000004000000007fffffffcfffe00000, 0x10081400040220008800208400200204008105ba2, k281, k282, k413, k282 + 0x800020000000, k281, k281 + 0x2000080000000, k413 + 0x3c48624311a000eb8624330000, k414, k300 - 0x2fffffffff3fff0fffc40000000], [k282 + 0x8040001001000000000f8003e0000400], [k300 - 0x2ffff3fffc3fff0fffc40000000], [k290 + 0xfc7fff200100003c000c000300000000], [k292 - 0x3fffeffffc3fff3fffd00000000], [k282 + 0x20100004001000000000f8003e0000000], [k283 + 0xfff83ffdfffffffffff000], [k295 - 0x80001f03ffc0ffff000], [], [k299 + 0xbff82ffe0fc003effff000], [k214, k252 + 0x6080000bf7ff0fffc4003001fffffc080, k225 - 0x100004000000000000000, k214, k230 + 0x98000012ffffcffff3ff03ffc0ffffc00, 0x100204000100200008001080042008041001059a2, k241 - 0x100004000000000000000, k136, k252 + 0x6080000bf7ff0fffc4000001fffffc080, k137, k265 + 0x40dfe007f7fe0f7c03e0180005fffb000, 0x100204000100200008001080042040041001059a2, k137, k274 + 0xffe017f8000f8003e08000200003000, k137, k421 + 0x79800f20d0000000000000f2ffffe1a071e43495fae41439a00777f360, k214 + 0x100004000000000000000, 0x100204000100200008002080082040040401059a2, k225, k139, k230 + 0x98000012ffffdffff7ff03ffc0ffffc00, k241 + 0xe0000000, k241, k138, k252 + 0x6080000bf7ff1fffc8000001fffffc080, k484, k265 + 0x40dfe007f7fe1f7c07e0180005fffb000, k485, 0x100204000100200008002080082040041001059a2, k274 + 0xffe017f8001f8007e08000200003000, k214, k549 + 0x7ff80070fff0001c1ffe000001ffe001bff00ff87dfbfbfffffffeff87dfc03fe1fff007fffffc0ffffdff01bf7fffc01fffe000100000, k225, k128, k129, k130, k128, k131, k423, k423 + 0x3528000d4a6a50d4a000d4a000, k424, k230 + 0x98000012ffffffffffffffffffffffc00, k241 + 0x60001800f8003e0000000, k132, k135 + 0xff803fe0f0003bffff000, k486, k487, k487], [k77, k91 + 0x40000, k77, k77, k83, k83 + 0x40000, k83, k66, k91, k66, k91, k66, k170 - 0x200007ffeffffbfefffffffffc000, k66, k514 - 0x3cc16c78685b20000796937fffa4dffffffffffa4dfffe937fff8865fffc34000, k77, k91 + 0x40000, k77, k77, k83, k83 + 0x40000, k83, k66, k91, k66, k91, k66, k66, k77, k77, k65 - 0x10000, k65, k65, k541 + 0x1f00000001c0000001f00000001f7ffc0000000013c007ffc00000000c3eff8003feffdfff3fc1f80040efffffffff201dffcf000780000001e000f0001e0000061e12fc000, k84 + 0x60000, k84 + 0x60000, k68, k68, k522], [k213, k252 - 0x1f8000040800f0003bffcffe000003f80, k224 - 0x100004000000000000000, k213, k230 + 0x20000003fffcffff3ff03ffc10000000, k237 + 0x2fe0001bfff8ffc04000000000000000, k136, k252 - 0x1f8000040800f0003bfffffe000003f80, k137, k137, k137, k421 + 0xf3000000000000000f2ffffe1a071e43495fae41439a00777f360, k213 + 0x100004000000000000000, k224, k139, k230 + 0x40000007fffdffff7ff03ffc10000200, k237 + 0x4fe0001ffff9ffc080000000e0000200, k237 + 0x4fe0001ffff9ffc08000000000000200, k138, k252 - 0x1f8000040800e00037fffffe000003f80, k484, k485, k213, k549 + 0xfff800703ff0001c0ffe000003ffe001bff00ff87dfbfbfffffffeff87dfc03fe1fff007fffffc0ffffdff01bf7fffc01fffe000100000, k224, k128, k129, k130, k128, k131, k421, k421 + 0x3528000d4a6a50d4a000d4a000, k422, k230, k240 - 0x200007ffffffffff07ffc20004000, k132, k135 + 0xff803fe0f0003bffff000, k486, k487, k487]]⟩
private def g0012 : PLift (Goal 0 0 1 2) := ⟨solve0 []⟩
private def g0013 : PLift (Goal 0 0 1 3) := ⟨solve0 []⟩
private def g0100 : PLift (Goal 0 1 0 0) := ⟨solve1 [[0x20682204089e0], [0x20c82204609e0], [0x20682204089e0], [0x20682024089e0, k157 + 0x3fffff000000000000000000000, 0x20682024089e0, k50 - 0x8010000, k50 - 0x4000000, k157 + 0x3fffff0001c0000000000000000, k50 - 0x4000000, k56, k273 + 0x7000000000f0003bff0fffe40000000, k56, k38, k42, k42, k38, k89, k154, k89, k157 - 0x1000040000000000000000, k512 + 0x3c4678681e5e1a0797867e2197ffe3860000779a03cc0000f2ffffe386000000000, k252 - 0x7ee003c0008000000007fe01fffff80, k398 - 0x3bcd000000007a6d4e7a72f87730000003bd479dcc1de680f4d6d00000000, k252 - 0x7de00380008000000007fe01fffff80, k154, 0x1e613393980f31e6003cc03ea6000fa98003db3007983cc1e60f567183d5a02c7980f31e61e603d433304, k154 + 0x200000000000000000000000000, 0x100484002008400210010082402018040401099a2, k154, k490 - 0x779a001de67fffe1a0016c80005b1fffffffffffffffffffffffe1a0000000000, k154, 0x1e60f6d3980f31e6003ccf31e603cc7980f30f3007983cc1e60f567183d3980079bcc01e61e603d433304, k154 + 0x8000200000000000000000000000000, k98, k312, k98, k89, k86, k86, 0x20c02084209e0, k89, k312 - 0xf2ffffc526000000000000000000000000000000000000000000000000, k89, k154 + 0x100004000000400000000000000000, k154 + 0x200008000000400000000000000000, k156, k154 + 0x800020000000400000000000000000, k273 + 0xf003fbff0fffe40000000, k156, k273 + 0x1000040001f003fbff1fffe80000000, k507 + 0x7799ffe56bfff95b00003527fffffffffffffff95b0000000000], [k50 + 0x18000000], [k222 - 0x1019bc087701880001ff983ff81059bf], [k50 + 0x18000000], [k493 + 0x3cbff10c468797e1a1e600007981e600007980001de680079800016c7fffe1a7980000000, k512 + 0x3c46786807961a001de6800000005b20001e5e1a03cc0000f2ffffe386000000000, k494 + 0x797ff10c469e5fe1a7980000f301e6000079800016c7ffffffffffffffff868f30003cc00, k56, k155, k56, k38, k42, k490 - 0x16c7ffffffe1a0001e6000079800016c8000798005b1fffffe1a0000001440, k42, k38, k89, k154, k89, k397, k507 + 0xd49ffe56bfff95b00003527fffffffffffffff95b0000000000, k506, k490 + 0x1e60000000000000000000000000000000000001e60000000000, k506 + 0xb640002d900003cc0000000000000000000000000000000000003cc00000000, k490, k512 + 0x3bcede6800779a001de6800000005b20001e5e1a03cc0000f2ffffe386000000000, k94, k155, k94, k154, k93 + 0x2030000, k93 + 0x2030000, k154, k95, k154, k95, k529 + 0x7ef80800ffbe02001ff0000001fbe0200ff8000703f0000000fdfffe403fe0001bf00ffffffc0401feff0103fdbfc03ffffffff800000, k87, k566 + 0x4000000010000000000ff83ffffffe1000000002000800004000ffffffffe4007ffff9001fffffc0001ffffffbc0000000ffffffffed0000000000000001f7fe6780, k87, k89, k87 + 0x2010000, k87 + 0x2010000, k89, k89, k89, k506 + 0xef34003bcd000ef3400000000000000000000000000000000000ef3400000000, k397 + 0x3cb49fdb2c3400f20d01d6d0025bb3ffe0acfff0d7987981f52e19fffffffce80, k490 - 0x3cc0000f2ffffe19ffffffffffffffffffffffffffffffffffffe1a0000000000, k382 - 0xef34003bcd000ef340000000000000000001de76f3b79dbcede76f3b79a00], [0x20c82204209e0], [0x20c0a204709e0, k96 + 0x8040000, 0x20c0a204709e0, k398 + 0x3cc1e7d6cf8606800000000797fffe1a00000000000, k155, 0x80007b40200004100800000002000004008007a000000044000000004000000220000004020000008080000008100000040100f6f80020008200040001000040000000203290fd926, k154, k398 - 0x3cbffffffffffc33ffe2930000000000000000000000000000000120, k154 + 0x200000000000000000, k542, k154, k398, k154, k540, k156, k541, k154 + 0x200008000200000000000000000, k85 + 0x1c040000, k222 - 0x1f98fff85f016ffffffe17dfc80845bf, k85 + 0x1c040000, k397 + 0x6a88f41a940006a5b816d0f18fb3ffa3ed03ae11e8001c892e1b6c7ffffc340, k87 + 0x1e040000, k96 + 0x8040000, k87 + 0x1e040000, k91 + 0x1e040000, k222 - 0x1818ff085f01767ffffe12bfc79019bf, k91 + 0x1e040000, k529 + 0xffef84003ffbe8000fff000003ffbe1007ff8003f1ff0000007fdfffdd1ffe000fbf07ffffffd00007eff2003fdbfc2000000047800000], [0x20c82204209e0], [], [k50 + 0x18030000], [k222 - 0x1015fc07ff01870001d8143f079019bf], [k50 + 0x18030000], [k557, k579, k558, k561, k580, k556, k579 + 0x158a3827fffffffffffffffffffffffffffffffffffffffffffffa980a00000000000000014f2d93fffffffffffffffffffffffffffffffffffffffffffffffffffffac349b00000012ebdd0a7969f16cf5fffffffeb0d26c0000000aba4c27ffffe7ac2d0000000000000000000000000000000000000000000002ae930a0000000000000000000000000000000000002ab7000, k562, k559, k577 + 0xacfebffa980aacfebfff53014159fd7fa980a2b3faffefc81e567f5ffe4f83240df92d29ffb0567f604baf7429e5b280567f5d4c07b4a7fec288bb5154958aa796ca0159fd80005694d4985000567f5530299a70b6fe94eb3931fa53a8e09a9835554a7009f27eccfa53178cd6c05674901967f5fffd61a5db7e359fcd2d60050567e05fe720780001b0816fb7a59facb00d3dd42cc5d01, k560 + 0x3800001ff00000000000000000ffffff8007ffffe00ffffff8007ffffe002000000000000000000000000000000001000000000000000, k529, k556 - 0x800000000000007fffe001000000000800000002000000008000000020000000080000000200000000000000000000000000000000020000000000000, k539, k538, k560, k569 + 0x80000000000000000a000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000, k569 - 0x3fc0000003fc000001fc0000001fc0000000000000000000000000000000000000003fc0000003fc000003fc0000003fc00000000000000, k382 - 0x1de6800779a001de6800000000000000000000000000000000000000000000000, k569, k382 + 0x797ffff0d0000000000000000b64000000000000000000000000000000, k570, k382]]⟩
private def g0101 : PLift (Goal 0 1 0 1) := ⟨solve0 [0x20a82024809e0, k237 - 0x7019ec087e05883fc1f0783c201057bf, 0x20a82024809e0, 0x20a82024089e0, 0x20a82024089e0, k73 - 0x10010000, k73 - 0x10000000, k73 - 0x10000000, k79, k274 + 0x7ffffc0000ff803fe0100003ffff000, k79, k60, 0x20812004109e0, 0x20812004109e0, k60, k63, k162, k63, k173, k80, k72, k80, k61, k85, k69, k85, k61, k63, k69, k63, k69, k174, k69, k166 + 0xfff83fffff7fffe007ffffffff000, k162 + 0x200008000000000000800000000000, k162, k252 + 0xdf841ffcffff3fffd0000002000000080, k167, k252 + 0xdf881ffdffff7fffe0000002000000080, k162, k162, k571 + 0x20003fffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000, k170, k80, k72, k80, k61, k85, k69, k85, k61, k63, k69, k63, k69, k69, k437 - 0x79bcc798000003cc000003d397ffc34000000003cc3cc0000000000000000a20, k437 - 0x80a24c7961a000352800003d39800000000000003cc38f3ffffffffffc33e2420, k438, 0x20c82044809e0, k74, 0x20c82044809e0, k493 + 0x3cbff49b868797e1a1e600007981e60000797fffff8866079800016c80005b20000000000, k274 + 0xfffffc0000ff803fe100003fffff000, k494 + 0x797ff49b869e5fe1a7980000f301e60000797ffff86bcc00000000000000000000003cc00, k174 + 0xf0003c0000000, k85 + 0x60000, k479 + 0x3cc0000f300000001e60001e600007980000000000798003e2c8000779a000000a20, k85 + 0x60000, k60 + 0x80000, k62 + 0x70000, k163, k62 + 0x70000, k514 - 0x6a500003cc0000f2fffe937fffa4dffffcad7ffa4dfffe937fff8866000000000, k174 + 0xf0003c0000000, k479 + 0x3cbc340f30f300001e60001e600007980000000000798003e2c8000779a000000a20, k73 - 0x7f90000, 0x20c0a1c4809e0, k237 - 0x7ff900045fe776bbfff07824200e57bf, 0x20c0a1c4809e0, k437 - 0x810c6032fc34003bcc147a197ff8772f860a4fc4e183c2913077244bff867cd60, 0x20812184809e0, k70, 0x20812184809e0, k163, k64 + 0x70000, k70, k64 + 0x70000, k70, k237 - 0x7818ff085fe7723bfff070bc1f9003bf, k70, k73 - 0x7f90000, k74, k237 - 0x7015fc07ff8784300170743c1f9013bf, k74]⟩
private def g0102 : PLift (Goal 0 1 0 2) := ⟨solve0 [k24 + 0x1e078000, k265 - 0x201dbf07cfd1f900003f0783c2010a7bf, k24 + 0x1e078000, k493 + 0x3cc0000f30000000000000007980001e60000797ff8866079800016c80005b20000000000, 0x20e3a0c4089e0, k491 + 0x7985b21e5fffe19ff49de5fffe2197c2c67fffe938016c9e5ffffffac0, 0x20e3a0c4089e0, k109, k62, k493, k62, k109, k72, k109, k72, k494 + 0x7980001e6000000000000001e600007980001e5ff86bcc00000000000000000000003cc00, k24, k24, k0, k1, k1, k0, k2, k0, k2, k508 + 0x3cbfffffffffffffe56bfff95afffe56bfff95b0000000000000000000000000000, k494, k508 + 0x3cbffffffffffffff0cffffc33ffff0cffffa4e0000000000000000000000000000, k492, k514 + 0xf3000000016c7fffe385fff8e17ffe3860000000005b200016c8000779a000000000, 0x20e7a1c4089e0, k567, 0x20e7a1c4089e0, k0, k1, k1, k0, k2, k0, k2, k463, k462, 0x20a2a084089e0, 0x20a2a084089e0, k63, k62, k62, k63, k63, k63, k237 - 0xe000380070000000070001bffc000, k568 + 0xfffffffffffffffffffff800000001fffffffffbffffffe000007007f8000001ec00000043ffffffeffffffffa4000000004000000000001800, k239 - 0x608000200600018001000, k110, k111, k460, k111 + 0x800020000000, k110, k110 + 0x2000080000000, k460 + 0x3c48624311a000eb86244f7a00, k461, 0x2024a104089e0, 0x2024a104089e0, k14, k14, k15, k13, k15, 0x2024a104089e0, 0x2024a104089e0, k14, k14, k15, k13, k15, k41 + 0x1e070000, k265 - 0x2017bc070f71f900003f0783c2010a7bf, k41 + 0x1e070000, k496, k62 + 0x18070000, k0 + 0x20080000, k62 + 0x18070000, k11 + 0x20080000, k265 - 0x1f9f7ff807f1f780001f0723c1f9057bf, k11 + 0x20080000, k456 + 0x1de76f3b79dbcede76f525c42fad61dbeb5e28f8f200016c80005b1fffffda080]⟩
private def g0103 : PLift (Goal 0 1 0 3) := ⟨solve0 []⟩
set_option maxHeartbeats 0 in
private def g0110 : PLift (Goal 0 1 1 0) := ⟨solve1 [[k220 + 0xff003fc000000000000000], [0x10008c02000120005010008400208802044109922, k255 - 0x1f80fffc3fffffffffff9000000000000, 0x1e612fe5f800097e0f3000204600081180010231e6003d39800f4e6003ce148379f9801e61e603d473bc4, k507 + 0xf300003cbffc43306a4e21b65ffe2197e1a1e5f868797ff8865f886d941d565ff8865ffffff5e0, k514, 0x1e6135b658001116000466d9460008118001f5300079bcc01e6f3003cfce157679f9801e61e603d477884, k532, k501 + 0x7905137fffffffffffffffffc33ffffffffffff86bcba373800001a93ffffe860, k479, k494 + 0xd49ff10527fe93620a50001a940000f30000f2fff8865ff88293a3737fff886600004aac0, k479 - 0x79800000000000000000000000000798000000001e6000000000000000a20, k507 - 0xf31de68000000001de6800779a000000000779a03e2c8000779a000000a20, k583, k510 + 0x6a500000000000000000000000000000000000000000000000000000000000000, 0x400000000000000010000000080000000400000001000000010000000040000000400000002000000010000000020000000400000000800000010000000004000000000000001000000010000000040000000200000000200000008000000004000000400000000800000004000000008000000100000000100000000800000001000000200000000004000008000000000100000040000000000200000800000000020000100000000004000001000000000008000020000000000800000200000000008000000000000000100000000000000004000000800000000020001000000000000400200000000000080000020000000000800040000000000010000004000000000100240100807df606b581a2e, k501 + 0xf2867c1d380000000000001e50cc3b943401e50cff86bcba373800001a93ffffe860, k515 + 0x1e58681e5e1a07978681e5e19fe19ffff867fffe386000000000, k493 + 0x3cbfffff86bb5361dcc000079801e600007980001de680000797a4dfffffe385fffffebc0, k491 - 0xf2e19fa4e00000000000b5c68000000003d398003e2c7fe9361a000000f60, k255 - 0x1ff0fffc3fffffffffff9000000000000, k534, 0x1e611542c80799e600010231e603cc7980f30f30001e9cc007a73001e9ceff71f9f9801e61e603d7ff304, k509 + 0x5b200000000000000000000b640001e5fffde4d8001e600000000000000000000000, 0x1e615416580799e60003db31e603cc7980f30f300079bcc01e6f3003cfcf087679f9801e61e603d843884, k563, 0x1e6111e1180799e60007a731e603cc7980f30f3000f33cc03ccf300f33cefb2c79f9801e61e603d80e604, k511, 0x1e61134d980799e6001e6f31e603cc7980f30f3003cc3cc0f30f301e63cf069079f9801e61e603d83bf04, 0x1e611167980799e6003ccf31e603cc7980f30f3007983cc1e60f307983cef76079f9801e61e603d7ff304, k509, k510, k515 - 0x3cc0000f2ffffe1a797e1a1e5f868797e1a1e601e600007980001c7a000000000], [k215 + 0x2ff003fc00ff003fc000000004000000], [k22, k141 + 0x40000000003ffffbffff0000000, k22, k16 - 0x10000, k34, k141 + 0x4000000001fffffbffff0000000, k34, k17, k253, k17, k0, k28, k28, k0, k46, k0, k46, k140, k140, k53, k253, k53, k46, k57, k512 + 0x3beb586807961a01e5867e2197ffe3860000779a03cbffff867fffe386000000000, k57, k40, k46, k252, k46, k509 + 0x3cc000000000000000000007980001e5ffde4d8006a4ffffc340000000000000000, k459, k512 + 0x3c09b8680f2e1a01e5867e2197ffe3860000779a03cbffff867fffe386000000000, k157 + 0x40000000, k26, k575 + 0x2cb4177fffe5ec47a00002cb4177fffffffffcbd892f9acacce416600076472c91ac9ffffffffffff1198917fea0bab8ce17d7d15586ca9593fffffffff1195c66b27fffffe232c040bdc6edb1a090891ca53cd68b239648d64111da439efabef79a5dbf00, k26, k0, k58, k11, k58, k0, k0, k11, k11, k53, k307, k53, k46, k57, k57, k40, k46, k158 + 0x1ff807fe0000007ffff000, k46, k124, k114 + 0x200007fffff7fffdff7fffdffff000, k110, k114 + 0x80001ffffff7fffdff7fffdffff000, k252 - 0x6fdffffffffffc3ffffffdfffffff80, k110, k265 - 0x80001fe7fff9ffff000], [k23, k50, k23, k16, k34, k73, k34, k36, k45, k36, k1, k28, k279 + 0x7fffe0000fdf81f7df83fff8ffff000, k28, k1, k45, k1, k45, k141, k276 + 0x7e001f7fffff7dffdf83fff8ffff000, k141, k50, k209 + 0xfeffffbff0400010000000, k50, k73, k73], [], [k23, k50, k23, k16, k34, k73, k34, k36, k45, k36, k1, k28, k28, k1, k45, k1, k45, k140 + 0x800020000000, k140 + 0x800020000000, k50, k26, k64, k26, k1, k43, k12, k43, k1, k64, k1, k64, k12, k378, k12, k367, k50, k242 + 0xfffdfffffffff83ffdffbfdfffffef80, k260 - 0x200000000000000, k236 + 0xffcffff800000040ffff3fffe0000000, k111, k205 - 0xfc00000000000, k207 - 0x3ffffffffbffffffffff0000000, k260 - 0x200000000000000, k111, k264, k374, k364, k73, k73], [k497 + 0xf2f0cf867ffffffffffffffffffc34000001e600000000000000000000797ffffca0, k508 - 0x16c7fffffffffe2197ff8865ffe2198000000000000000779a000000000, k17, 0x1e613597f800097e1359062046000811800102326b20fcc0f30f307983d5ac8379803cde600f33d473bc4, k17, k17, k35 + 0x2000000, k35 + 0x2000000, k17, k52, k37, k52, k17, k109, k17, k0, k28, k480, k28, k0, k46, k0, k46, k401, k20, k43, k20, k10, k28, k514 - 0x7943400788d001e233fffffffffffffff8e17ffa4dfffe93800001a9400000000, k28, k28, k43, k43, k43, k510 - 0xef34003bcd000ef33fffffffffffffffffffff95afffe93800001a9400000000, k512 + 0x7970d3528000d4a0003527f0d00001e600007961a03cc0000f2ffffe1dcc00000000, k20, k43, k20, k10, k28, k205 + 0xfffffffffffffffe00000000000000000, k28, k28, k43, k43, k43, k205, k510 - 0xe3d00038f4000eb67fffffffffffffffffffff95afffe938000016c800000000, k495, k508 - 0x779a001de67ffffffffe2197ff8865ffe2198000000000000000779a000000000, 0x10008c00228820045000108004201102044109922, k109, 0x10009c00068c2004d00010800820000204c109f22, k0, k230 - 0x6bdffff80000000000fc003efffc000, k237 + 0x96200187fffffc20000000000004000, k0, k252, k0, k158 + 0x1ff807fdfffffffffff000, k55, k55, k46, 0x20622044309e0, k263 + 0xff0fffc80000f001fc00f000040000000, 0x20622044309e0, k46, k46, k46, k264 + 0x10c00060000000, k213 + 0x2001c80000000000070001c004000, k144, k224 + 0x200187fffffffffffe00018004000, k140, k572 + 0x400000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000, k140, k403, k403 + 0xf300003cc00007980000000000001e60000000000000, k153 + 0xffffffffffff7fffdfffffffffff000, k144, k142 + 0x40000000000200007ffeffffc0000000, k140, k231, k572, k240, k140, k157, k405 - 0x779a001de680000000000000000003bcd000ef3b79bde85e67c3400, k405 - 0x779a001de670cffffc33ffff868003bcd000ef37adbde85e67c3400], [k217, 0x10048403208020241010008400201002040109922, k228 + 0xff003fc000e00038000000, k18, k96, k18, k2, k29, k69, k29, k2, k46, k2, k46, k111 + 0x800020000000, k69, k69, k236 + 0xfc003f0000000000000000, k279 - 0x1ffff0207c08207000040001000, k246 + 0xffbe000000f7f83dfe00bfe02fffef80, k209 - 0x3ffff00ffc0400effffc0000000, k261, k196, k271 - 0x80001ff3fffcffff000, k78, k91 + 0x16000000, k78, k69, k84, k69, k84, k92, k69, k92, k69, k69, 0x1004c4000300402610001080042010040401099a2, k173 + 0x8000040001000040000000, 0x1004c4000500402610002080082010040401099a2, k142, 0x100484000900402410004080102010040401099a2, k140 + 0x200001000040000000, 0x100484001100402410008080202010040401099a2, k142, k273 + 0xf0001c0000f0003bff0fffe40000000, k273 + 0x20f0001c0001f0007bff0fffe40000000, 0x1002040081004010100400810020100404010d9a2, k173 + 0x8000200001000040000000, k279 + 0xff3fdfe0000fdf83f7df8ffdfbfffef80, k252 - 0x1d7fe0000000f0003bfffffdfffffff80, k252 - 0x1b7fe0000000e00037fffffdfffffff80, k142, k231 + 0xc00030000000, k140 + 0x200001000040000000, k240 + 0x800020000000, k142, k157 + 0x1000040000000], [k35, k305 + 0x38f3e937fffa4dffff8680079749bfffd27071e4340797fffe19ffc33ffff6fb800, k35, k9, k26, k124 - 0x1fffff800000000000, k26, k37, k59, k26, k59, k124 + 0x800000000000, k35, k453 - 0x3b4be80370e1c63380718ce01d6568eb68001b8700071e80000f300003cc007697d00b23740, k35, k9, k26, k114 + 0x200007fffff7dffdffffffdffff000, k26, k37, k59, k26, k59, k239 - 0x8000200000000001000, k211 + 0x200007fffffc04000700000004000, k109, 0x80007b7fe0000000280000000200000001f6ffa000000044000000004000000220000004020000008080000008100000040100f6ff8020000220040001000040000000203299fd926, k0, k30, k109 + 0x1c0000000000000000, k30, k0, k0, k110, k167 + 0x8000200000000000000000, 0x20712024389e0, 0x1000a401200440011009008040201004050109da2, 0x20712024389e0, k30, k30, k581, k30, k30, k57, k58, k57, k548 + 0xf80000043f4000004ff0000787f8000100fe0001de0000001e1fe007f0003801fbf01001fefdd0001fc000dff87fc007f001f000fe08000182821fffffe1f7fcbff, k582, k566 + 0x100004000000000000000080000800040001000000000002000000007fffffc01ffffffffbc0000000ffffffffebffffffffbffffffff7ffff80, 0x20712024389e0, k575 + 0x1dc9ab536000ed7cbcd8ee694b29b000860d5fcd8f047c2b620581331003b62e8e2a01d58faad7803a9604cc4003aa4eb7ebfffe25068dbf9f93d6be5ab2359a0ed0758ba5aef16cb417f556efc062876bcbd2e9d4779ad2fbf29523f0418a1cc0c600e5eb2bbfb5ae9fd1f, 0x20712024389e0, k30, k30, k413 - 0x3cc0000f2f1a4a7947857ff94bd7a73ef529cbf142dafc524974833a4de385fffff7f2101, k30, k30, k57, k58, k57, k237 - 0xff9dffe78007ffffffff7fffffffc000, k548 + 0xf8000004ff8000005010000783f8000100fe0003de0000003e1fe007f0003801fbf01001fefdd0001fc000dff87fc003f001f000fe20000182823fffffe1f7dcbff, k541 + 0xf00000401c00005fff00000bfff001bd000000703c00003be0000003c1eff9fffbf3fe7feefcffc000000003ffbfffffe7fbf0fffa7f0037ffffff2037e40001e200eccfff, k349 + 0x6a8c469aa33006a8c63ed0f18fb43c63ed0f11d4eb401c893d4b6c8001e1fe0, k195, k21, k126 + 0x20000800000000000000000004000, k21, k11, 0x20242044109e0, k126 + 0x200008000001c0000000000004000, 0x20242044109e0, k11, k575 + 0x684ee17fffe5ec47a00002cb4178000001dcd296536077357296bc009a51e37438b34a594d80773497255b13ffe2329eba605ed0950fb152d2a6e536b1f9e43f9b5bcea24f7abc080c49306930f1359064206c0f0620843dfe7ada3f72786b2faef4230c80, k371 + 0x3cc0000f2ffffe1a0000000000003cc000000079800, k371, k571 + 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, k371 + 0x1a940006a50001a93ffffffffffff1c2ffffffe38600, 0x8000620020000000080006200200000200c4002000200008000c40010000800020000400020001000080001000080002000100c4000020310000080000000103100000202110ffca6, k371 + 0x1e23400788d00075b40000000000088b00000001e6000, k371 + 0xef34003bcd000ef34000000000006a4fffffffe1a000, k571 + 0x6000000004000400000000000000003ffffffffffffffff80000000100000000200000400000000000000000010000000000000000300000000108000080, k195 + 0x8000200000000000000000000000000, 0x8000622220000000080006222200000002c4442000200008000c44410000000020000004020000010080000010080000020100c4440020311100080000000103111000202110ffca6, k361 + 0x3cc0000f2ffffe1a0000000000003cc000000079800, k361, k583 + 0x3b3fd6d189aed126b623300e1d3a6af64194444c031836f6b5d206511fa7222391df4cb41447e9cf7a5eb84f12f111300c60dbdad74819447fc536b0aad5eddc11fff1300c433bf35dbfffff899e03db57d99391f68935b119806306ded6ba40ca06601c3a75112c521ba797bbe0aebd54aa95ef96feb786f36369078ac0979affffc4c0310cefcb9d018863ca6ec8d6645acec422f7b8a164c25ac6d3048bc0e4123fe26ee87a357a277692b14c999e8d5e89dda4ad3faf23d1aae43c78c97d901df094ba2a5b41d13955336f96929cf1912fb678366dc7ed99cedf72c8556e9c1b04743b68ddd00ac9183a23ffc4cf0100ac9183bfe7c9e2411f8f498d2067fada3135da24d6c55300c7e7bc250df0284267a4994654aa1f4fa31abf5e346e28eef986b09dc4ab073da0a700c424f2f61c2b245218989e0ef7e980e41d5bf6cd7569923677e6bb7ca239783fa217cea76c8cec0, k571, k361 + 0x1a940006a50001a93ffffffffffff1c2ffffffe38600, k538 + 0x10fff38000fffb04000ffdf00003ffbe3ffff00c000a040103fdfe00a7fd0040003fdf2004ffffc80183fde1ffc8fefc200400021fd0b680, k361 + 0x1e23400788d00075b4000000000002d8fffffffe1a000, k361 + 0xef34003bcd000ef34000000000002d8fffffffe1a000], [k217 + 0x40000000, k276 + 0x7e00037fffff7fffdf9fffffffff000, k215 + 0x2000000400ff003fc000f0007c000000, k175 + 0x400010000400001000080000000, k236 + 0xfc003f0000000040000000, 0x20b52024209e0, k96, 0x20b52024209e0, k69, 0x20e62044209e0, k69, 0x20e62044209e0, k491 + 0x5b21e5ffffffff4a397fffe937fc2ce17ffe386016cbcbffffffac0, k92, k69, k92, k69, k69, k233 + 0xfffe001000fbf83efe00bfe06fffef80, k55, k479 + 0x7980000f300000000000000f300003cbffff8e1800079803c64e00001e6000000a20, k55, k2, k29, k29, k2, k40, k2, k40, k261 + 0x40000000, k195 + 0x2000080000000, k255 + 0x200f0007c000000000000000040000000, k78, k91 + 0x16000000, k78, k69, k84, k69, k84, k92, k69, k92, k69, k69, k276 + 0x7e001f7fffff7fffdf9fffffffff000], [], [], [k545 + 0x8000000003ffffffd900014000600000001e00000007c04cfffffc03ffffff053ffd7fc03ffff5ffafffd8fffbfff5fffefffff9ffbfffe000000200, k393, k394, k505 + 0x3cbffff868f2fe1a1e5fffcad80000000000000000000000000000000000079800000000, k505 - 0x1e326ffff86800000000000000000000000000000000000000000000000, k505 - 0x7906801e50d000000000000000000000000000000000000000000000000000000, k493 + 0x3cbff0e64f72ffe1dcc00007980001e63cc03cbfff95b0079800016c7fffe386000000360, k493 + 0x3cbff0e64ebcbfe1af300000000001e63cc03cbfff95b0079800016c7fffe386000000360, k576, k509 + 0x5b200016d730000000000000000001e63cc03cbfdde33006a500016c800000b640000f660, k505, k574, k541 + 0xf00000fffc0000000300000003f0003d000000f03c000003d0000001c1eff801fbf3fe006f03ff801fff400003c00007dffbf101f7ff00387dffff1001000001e0e96ce4ff, k541 + 0xf00000fffbffffffff00000003efffbd000000703c00001bcfffffffc1eff801fbf3fe006f03ff801fff400003c00007dffbf101f7ff00387dffff1000e00001e0e8ece4ff, k524, k481, k502, k524 + 0x1f8000000700000001f80000003e0000001f8000000000000000000000003e00000000000000000000000000000000000000000000000, k478, k358 - 0xd4a0003528000d4a0000000000000e3d0000001c7a00, k403 + 0x3ada000eb6749bfffd26ffffa4e001d6c149f5b5e60eb76b6800000, k405 - 0x3cc0000f300b640002d900005b2001e61de6f98779af30f3075b400, k552 + 0xffffffff7fffffffd03ffff005fffff87fffffffbfff7ffe7ffffffe600007ffeffc0000b00000000dff402003dff007ff000081feffffc07fdfffffe523fffffce801f800, k575, k383 + 0x3bcd000ef33ffff49c00d2407ff8a69e6800779d528ef4321498000, k530 + 0x78fff000f03ffc001e00000001e3ffbff7ffffe80c00000001003ffe3fdfffffa07ff80000fff13fff1ffe002301ffe3fff204900000, k383 + 0x6a50003563cd06b3f33ffff0cfffdec6fff8a69e686ac79d7a6cf43214d4c00, k572 + 0x1fff83ffffffe10005fff8080000000200000000000000040000000100000001c00000004000000020000006000000000000000000000004000, k358 + 0xf300003cbffff86800000000000003cc000000079800, k349 - 0xd4a5b23cc0000d4a788cffffc303479f97ffc3b79dbcee601d7479dbcee600, k390, k375, k405 - 0x3cc0000f3000000000000000000001e600007987980f30f2f868000, k383 + 0xf3025fc07cd0101f34012f285cbdec77978a69e6800779d528ef4321498000, k400 + 0x3bcd000ef33ffff49c00b366fff10e9e6800779cd90ef4321498000, k383 - 0xf2fda0f5c311ae40cbff0db6034213886875961980eb862b3230bcdeb68000, k402 - 0x3cc0000f2ff0cffffc33ffff868001e600007983bcdf30f30798000, k358, k391, k392 + 0x3c64e00f20cff0d1e5ffff86800020450d00790a465d21c20d00000], [], [k395 + 0x3cc00016c80005b20001c8563ffc46fb8590cbfc340f307980001e60f3079bcc0, k406, k406 + 0x3cc0000f300001e5fffffffffffc340000000000000, k505 + 0x79433fffffffffffffffffffffffffffffffffffe56c00000000, k573, k478 + 0xf30f300001e6000079800000000007980001e6000000000000000000000000000, k481, k501, k478 + 0x1e60f300003cc00007980000000000f300001e60000000000000000000000000000, k478, k506 + 0x38f40006a50001a93fe21983c4865ffe219800000000000000001a9400000360, k357 - 0xd4a0003528000d4a0000000000000e3d0000001c7a00, k404 - 0xb640002d900005b2000000eb68001c7a00000075b400, k405 - 0xb640002d900005b2000001de68003ad9fffffffc3400, k556 - 0x7bffffffffffffffffffffffffffffffffffffffffffff807fffff001ffffff807fffffe0200000000000000000000000000000000000000000000000, k396, k396, 0x1e610237980001e6012fc001e600007980000f301e60f301e60f307983d398007b66001e600003d4339c4, k560 + 0x78000000f00000000780000001dfffff807fffffe0fffffff807fffffe020000000000000000000000000000000001e00000000000000, k547 + 0x7ffffffff3fffe00004000e00000002000020001ffffc01bffe7f00700047e054001ffe100005ffffb80000001a000100070000000060003002ef180, k395 + 0x1c8563ffc432fff10cbfc340f307980001e60f3079bcc0, k566 + 0x200000100000000000800000001f8003ffffe001000000000880000002100000400000000400000000fffc02003fffffbc4000001000000006bffffffffc3fffffff7ffff80, k400 + 0x788d001e2330cff49835a6e0067110846800f120a33825251c30000, k547, k530 + 0x787ff000f01ffc001e00000001e1ffbff7ffffe80c00000001003ffe3fdfffffa0fff800003ff11fff0ffe002303ffe1fff104900000, k547 + 0x400000000000000004000000000000000000000000000000000000000000000000000000000000000800000000000000000000, k402, k357 + 0xf300003cbffff86800000000000003cc000000079800, k349 - 0xe3d5b23cc0000e3d788cffffc303479f97ffe21890c486601c81890c486600, k404, k368, k405, 0x1e610237980001e600f30001e600007980000f301e60f307980f30f303d398007b66001e600003d4339c4, k544 + 0xff00000fff80000003f0000003fe005fd00000eff3f40005fcfe0001c01f7f8200003fdfbff07ff7fffc03fffc0001007effbfe01f7feffc07dfffff0010000020108ff66ff, k546 + 0x1fc0000007fb7ffe01fc0000001fc7ffd82001f001f7fffc0782801f001f7fffc083dffc140038007ffe3e003fff83e007ffe428300000, k400 + 0x1e60788d011123400f249bffc066fff110846800f120a51e25251c30000, k400 + 0x788d001e233ffff49c01a666fff110846800f120a51e25251c30000, k400 - 0x1e5fd2771f6f34d4dcbff0db64003f99000eef7b980e3edf5eaddadae3d0000, k402 + 0xf300003cc000079800000000000000f3000000000000, k396 + 0x2d8ff867fffe1af2fe37b52403bccf876f3400000016c7fc340000000000000, k357, k404 + 0xf300003cc00007980000000000001e60000000000000, k405 + 0xf300003cc0000797ffffffffffffc340000000000000]]⟩
private def g0111 : PLift (Goal 0 1 1 1) := ⟨solve1 [[k220, k263 + 0x7000000000000, k228 + 0xff003f7fffffffffffff00000000000, k220, k236 + 0xfc003effffcffff3fff3fffd0000000, 0x10044403110020401000108004200802220109922, k249 + 0xfffdfffffffef7ffbdffbfdfffffef80, k17, k94, k17, k17, k27, 0x20a52024509e0, k27, k4, k44, k4, k44, k66, k149, k66, k149, k263, k209, k272 - 0x80001fffffffffff000, k75, k93, k75, 0x1002040003004000500010800420400410010d9a2, k81, 0x20a52024409e0, k81, k66, k88, k66, k88, k66, 0x1002040001004000100010800420400410010d9a2, k66, 0x1004c4000201400050001080042100042601099a2, k273 + 0x17000000000000000000000000000000, 0x1004c4000402400090001080042100042601099a2, 0x1004c4000301400050001080042100042601099a2, 0x100484000804400110001080042100042401099a2, k162 + 0x800200000100004010000000000000, 0x100484001008400210001080042100042401099a2, k115, k273, k115, k273 + 0x201000040000000000000000000000000, 0x1002040080404010100010800421000410010d9a2, k150, k171 + 0xf8003e0ffffffffff000, k150, k279 + 0xffffdfffffffef7ffbdfbffe17fffef80, k153 + 0x100003fffff7fffe0ffffffffff000, k253 + 0xffffffffff0fffc400f000000000000, k142 + 0x2000000400010000400effffc0000000, k211 + 0x6032000c7fffffc0400ff00000004000, k211 + 0xe072001c7fffffc0400ff00000004000, k115, k252 - 0x6fe0000000f0003bff0ffdfffffff80, k115, k265 - 0x1f083fc1f07fff9ffff000, k150, k150], [k497 - 0x7980000000000000000003cbfffffff867fffffffffffffff8680000000360, k507, k489 + 0x79800016c9e5fe1a7980000f2ffffff49c00000007980000000000000000000000040200, 0x2073a0c4089e0, k514, 0x2073a0c4089e0, k109, k45, k146, k45, k109, k514 - 0x5b20000000000000000000000000000000000001c7a00071e8000000000000000, k109, k145, k146, k501 - 0x3cbffffffffffffffe1af33c46bcbfff95afffffffffffffff86bcc00000360, k514 + 0x16c80005b200000000005b200016c8000779a000000000, k493 + 0x3cbff0deb772ffe1dcc000079801e60000798000000000079800016c80005b20000000000, k482, k506 + 0x1a940006a50001a93ffffffffffffffe21980000000000000007943400000000, 0x20e720c4089e0, k549 + 0x7f800000ff0000001fe0000001fdffffff007f81dfc07ffffffffff80dfc01fe07ff007fffffc100003ff01bf813fc01fffcfffe00000, 0x20e720c4089e0, k109, k6, k7, k6, k5, k5, k7, k7, 0x206220c4089e0, 0x206220c4089e0, k265 - 0x20083c020080001ffff000, k45, k47, k45, k47, k577 + 0x15cb17affffffa98b6febfffff545b3d7fffffa9809ffffffff008fd87fffffe50301d6b6a7681bf0faada9da06fc3fed1423511769d61a4da06fc3fd56d4ed037e1faada9d959fdab962f6000000ae58bd7fffffffac349b288bba67f5fffaee890980a000567f60d83e6ffa984d93830000000acfec0000000154958a0004bb4dbf6000015a2357ba000000009f7ad8ffffff28c50e47da8740, k47, k510 + 0x1a940006a4ffffcad8006a500016c8000779a000000000, 0x1004c4013100402610008080402001040041099a2, 0x1004c4013100402610008080402002040081099a2, k144, k151, k146, k152, k144, k549 + 0x7ff80000fff000001ffe000001ffdffffff007f80dfc07ffffffffff87dfc01fe03ff80000000c00000000ffc1beffe0007fc040000000, k145, k568, k146, k568, k514 - 0x3cbffff867fffffffffe937fffa4dffffffffffa4dfffe937fff8866000000000, k240 + 0x1ffff8fffe4000000, k240 + 0x1ffff9fffe8000000, k144, k151, k146, k152, k144, k549 + 0xfff800003ff000000ffe000003ffdffffff007f80dfc07ffffffffff87dfc01fe03ff80000000c00000000ffc1beffe0007fc040000000, k145, k568, k146, k568], [k220 + 0x4000000000000000, k273 + 0x300efe03c0000000003ff7ffe03fffff80, k215 + 0x2ff003fc000000004000000004000000, k229 + 0x2ff003f4000000004000200004000000, k236 + 0xfc003effffcffff7fff3fffd0000000, k230 + 0x30800003f07ffcffff7ff03fde20003f80, k236 + 0x8fc003effffcffff7fff3fffe0000000, k207 + 0x100007fffc003f0000000, k263 + 0x4000000000000000, k35, k94, k35, 0x100064033f9f2000d000108008200c0267c109d22, k57 - 0x6000000, 0x20e52024709e0, k57 - 0x6000000, k4, k87 + 0x40000, k4, k87 + 0x40000, k66, k488, k66, k488, k255 + 0x20ff003fbff00ffc08000000040000000, k506 + 0x97a3401e50d0001a93fe1a797f869e5fe1a3cbfffffffe2198007943400000000, k210 + 0x1000000000003f8000000, k226 + 0xc01e0007fffef7fffdffffe3fffff380, k215 + 0x12030001c000000004000000404000000, k117, k257 - 0x1fffffc00000000, k117, k255 + 0x200f0007bff00ffc08000000440000000, k488, k488, k75, k93, k75, 0x1002040005004000900020800820400410010dba2, k81, 0x20a52024409e0, k81, k66, k88, k66, k88, k66, 0x1002040001004000100020800820400410010d9a2, k66, k279 - 0x80001fffffe80001000], [k220, k229 + 0xff003f4000000008000000000000000, k207 - 0x400010000000, k207, k207 + 0x10000000, k17, k253, k17, k0, k27 - 0x2000000, k27 - 0x2000000, k0, k46, k0, k46, k140, k140, k51, k253, k51, k2, k29, k29, k2, k46, k2, k46, k142, k142, k37, k37, k0, k30, k167, k30, k0, k0, k431, k170, k442, k51, k51, k2, k29, k168, k29, k2, k46, k2, k46, k439, k426 + 0x6a500038ecc3271ca9210ca19c52bc128a5379d529de8295050c52800000000, k436, k432, k443], [k236 + 0xfc003f000000000000f0003c0000000], [], [k236 + 0x8fc003f000000001000f0003c0000000], [k17, k252 - 0x1e7f0003c00000003bff9000000000000, k17, k17, k36, k513, k36, k17, k54, k37, k54, k509 + 0xe3d797fc35e5ff0d7981e600000f2fffddd5e5ffffffffc340000d4a000000000, 0x1e613495c81065720000f3111600025f800088b2691cd9a0c7273001e9d398007be91c7e80c71bd433664, k512, k153 + 0x100003fffef7fffe0ffffffffff000, k254, k17, k512 + 0xf316c80005b2000079800000000000000001e5fe19ffff867fffe386000000000, k17, k17, k36, k230 - 0x4ff0000780000000800fc021bfffc080, k36, k17, k54, k37, k54, k142 + 0x300e0008000000007ffeffe3bfffff80, k509 + 0x1d6ee5ffc3b97ff0df301e600000f2fffddd7cbffffffffc340000d4a0000408c0, k143, k31, k31, k3, k48, k3, k48, k143, k143], [k19, k254, k19, k254, k33, k68, k33, k8, k48, k8, k48, k68, k151 + 0xfc003f0000000, k68, k151 + 0xfc003f0000000], [k237 - 0xe00e00038000003dfff07ffc1fffc000, k237 - 0xbffdffff8000003dfff07ffc1fffc000, k413 + 0x3c468000000003c47730f11dcbffff868f193067ccbc1a0079067cad61a00, k58 + 0x50000, k168 + 0xe000380000000, k58 + 0x50000, k3, k3, k421 + 0x38fb980f2f0d038f4ef423d7890cc075c2441e56362fbb87779af28e13fe0, k170 + 0x10000400000000, k421 + 0x38f4000f3000038f4ef423d7890cc075c2441e56362fb209779af28e13fe0], [k19, 0x20632084089e0, k95, 0x20632084089e0, k312, k45, k47, k45, k95, k95 - 0x40000, k95, k95 - 0x40000, k47, k441 + 0x1e5fffff0cfff8a4ebab6c80794a5126d00b9fd2b11bf32eae2b6f1ebaddc0, k47, k19, 0x2052a084089e0, k583, 0x2052a084089e0, k46, k45, k45, k46, k46, k46, k33, k68, k33, k8, k48, k8, k48, k68, k68], [], [], [k504, k522 + 0x797ffff0d05b20000797fffffffffffffffffffffffffffffffffffffffc34000, k520 - 0x79800000000f2149f9801e22e4dffc33fdff6bff86bcbfffa4e3ca937ffe2197e8d17bffffffe80, k483, k413 + 0x78ab5886234001d8b594bd00d82f5e5895900dc30862524292e930862432c340, k489, k522 + 0x5b20000797fffffffffffffffffffffffffffffffffffffffc34000, k489], [], [k498, k500 + 0xf3000d33b18174180003cc000000000, k501 + 0x3cbfff95a95affff2b5fffcad81e50d0079433ffffffff86f97fe1af3000000000000000, k499, k500, k541 + 0x1f00000007c0000000700000001fc03c2000200f01c00100c20000003c1effbfffff1feffeffc7f8fffff0803ffbff2002001effffbff1ff800005f00000001ffe0e0f07400, k497 + 0xf2fff8e17ffe38600003cc000000000, k497, k519 + 0x3cc0000000000000000000000000079800000000001e5f869e600001e5f8687980000000, k520 - 0x3cc0001e600f2e94ce201e580ce002d8fe19ffff86bcc0000f33d21c500006a4e94abf3ffff0b80, 0x1e617dda580001e60001e6204600081180010232fba67379800f300003d7ee967980001e7e6003d4339c4, k519 + 0x79800000000000000001e5ffffffff868f300000000, k519, k503, k483, k506 + 0x38f40006a50001a940000003cbfffffe21980000000000000007943400000360, k413 + 0x789c2886234001d7c28d2500d6494f28d2500dc3076f524292e93076f3b94340, k489, k489]]⟩
private def g0112 : PLift (Goal 0 1 1 2) := ⟨solve1 [[k217 - 0xf0003c000000, k255 + 0x7000000000000, k228 - 0x3ff00ffc04000100000000000, k215, k199 + 0xfff83fffff803fdfffffffffff000, k229 + 0x1ffffff8000000004000200004000000, k191 + 0xe0003fffff7dffdff7fdfdfffef80, k236 - 0x30000c000000000000c00030000000, k199 + 0xfff83fffff81ffdfffffffffff000, 0x10006402180120005000408020200c02030109d22, k215, k255 - 0xf0003c0000f00000000000, k242 - 0x8000200000000001000, k266 - 0xe0083801ffeffffffff000, k199 + 0xfff83fffff83ffdfffffffffff000, k276 - 0x1000040080082001f7fffe80001000, k236 - 0x30000bff03ffc10000c00030000000, k276 - 0x1000040000080001f7fffe80001000, k242 + 0xfffe000000f7f83dfdffbfdfffffef80, k215 - 0x1ffdffffff00ffc03ff00fdfffffff80, k255, k199 + 0xfff8400fff83ffe007ffffffff000, k266 - 0x80001fffffffffff000, k276 + 0xfffedfffbfffff7fffdfbffe17fffef80], [k508 + 0x1de6800779a001de680000000000000000000000000000], [k215 + 0x400ff003fc000000000000000, k273 + 0x2fff0dffc800ff003fbff7ffe03fffff80, k215 + 0x2000000400ff003fc000000004000000, k215 + 0x4000000000000000000000000, k203, k229 + 0x1ffffffc000000004000200004000000, k191 + 0xe0007fffff7dffdff7fdfdfffef80, k236 - 0x300008000000000000c00030000000, k203 + 0x1c0000000000000000, 0x10006402180120009000408020200c02030109d22, k210, k226 + 0x23fee0000000df8037dffffe03ffff380, k244 - 0x80001ffffffe8001000, k226 + 0x1df8077e00000077fff000, k203 + 0x3c0000000000000000, k236 - 0x300007ff03ffc10000c00030000000, k238 + 0x2ffff000007ff8f7c03dffffe200002f80, k276 + 0xfffedffffff7ff7e3fdffffe17fffef80, k230 + 0x30700ffff87ffcffff7ff03fde20003f80, k256 + 0xfffcfffe7fff3fffd0000c00230000000, k203 + 0xfffee00000000001bffffffe1ffffff80, k256 + 0xfffcfffe7fff3fffe0000c00230000000, k230 + 0x31700ffff87fffffff7ff03fde40003f80, k276 + 0xfffedffffff0ff7c3fdffffe17fffef80, 0x100484020002400090008082402090042001099a2, k276 - 0xe0083801fffffe80001000, k203 + 0xfffee00000040001bffffffe5ffffff80, k232 + 0xffee000000fbf83efdffffe017ffef80, k228, 0x1e613597f800097e0f30002046000811800102326b20fcc0f30f307983d5ac8379803cde600f33d473bc4, k210 + 0x100000000000000000000, k210 - 0x8000000000000000, k232 + 0xbfedfffffffff7fffdffffe00fffef80, k236 + 0xbfcffff800000000ffff3fffe8000000, k210, k228 + 0xf0003c000000000000000, k244 - 0x8000200000000001000, k215 + 0x20000004000f0007c000000004000000, k255 + 0x4000000000000000000000000, k236 + 0xffcffff800fc003effff4003f0000000, k255 + 0x200000004000000000000000040000000, k191 + 0xe000800fff81ffdff7fe3dfffef80, k276 - 0x80001fffffe80001000], [k215, 0x1e60f6d39800f4e60f3079897e00025f800088b0001e9cc007a73001e9ce046079f9801e61e603d433304, k229, k215, k236 - 0x30000c00030000c000c00030000000, 0x10044403110120005000108004200802220109922, k242 + 0xfffdfffffff8f7fe3dffbfdfffffef80, k215, k255 - 0xff003fc000000000000000, k199 + 0xfff840000f8003e007ffffffff000, k266 - 0x10000000ff083fc1fffffffffff000, k515, 0x1000cc02020120065000808060200102004109922, k555, 0x1000fc02040120079000408060200102008109f22, k183, k258 - 0x200000000000000, k493, k258 - 0x1fffffff0000000, k183, k183, k215 + 0x8000000004000000000000000, k491 + 0x7f32001e5fe1a78c9c01e5fe1a3c82c67fffe938016c9e5ffffffac0, k229 + 0x4000000000000000, k229 + 0x20200000000000004000200004000000, k236 - 0x200004000300008000c00030000000, 0x1004640311012000d000108008200402220109d22, 0x1000640210012000d000108008200402020109d22, k229 + 0x20200000000000003ffff00004000000, k255 + 0x200007ff00ffc08000000000000000, k243 - 0x8000200000000001000, k266 - 0xffffc00fe083f81fffffffffff000, k215, k229 + 0x8000000000000000, k175, k176, k176 + 0x10000000, k175, k176 + 0xc00030000000, k181, k176 + 0xc00070000000, k501 + 0xf28e106801e50cfffffffffffffc34000000000000000000000000079433fffffca0, k494, k494 + 0x79800000000000000000000f300003cc0000f2fff8866000000000000000000000003cc00, k492, k508, k575 + 0xf04f53dbdafffff88ca6ddcd490f715b34968f6f6ddcd6146532db5659000000000000035428fff7fff36d596b827b85d6a6c00ec902e864c81ee47562807ab4758d079543901cad5d53cc9f6e0dd69b40bc81978ce532f8d3d7447a3b4b5a6cf40b53e4b8653bfb5adf4ebf, k555 + 0x800000000000000000080000fffe0001000180000000200ffbffdc0fef000400fe4001401fdfffb00004002000000002ffff4001400000007000408180, k556 - 0xfbffffffff880000006fffffc4ffd000073ffdffff4fffffffe1ffdfc00403c7f00107f7fe00803e7fe0200f9ffffc00e2000000388000000e800020020108fc80ff, k181, k182, k181 + 0x800020000000, k181, k182 + 0xc00030000000, k181, k181 + 0x2000080000000, k215 - 0x1ffdff83ffe0fff83fffffdfffffff80, k577 + 0x159fd7fffffffa9809ffffffff5301400000000000000000000567f600000003b7791ea6028081bf0faada9d80000029e5b28a796c9d61a4d8acfebfda284625d7b9faee896159fd80567f5fda28460567f5f68a11800000002b3f5a2d9ebfaee890ada9d7fffffff3d6167fa980a000000000002b3faffffdf9036980a000a2296ebdfb000000567f60000159fcd3013fffffefc81dfe638bd00, k226 + 0x78001df8077dfffffffffff000, k201, k268, k268 + 0x400010000000, k201, k268 + 0xc00030000000, k201 + 0x2000000000000, k215 - 0x1ffdffffffffffc03fffffdfffffff80, k555 + 0x200000000800000000000000000080004fffe0001000100000000200ffbffdc07ef000401fe4001403fdfffb00004002000000002ffff400140000000700040a180, k226 - 0x7c08200000000001000, k184, k185, k460 + 0x3cc012fb8683cc3cc00007a720d1e9d010d180001e675b1271f643460003cc22a40, k185 + 0x800020000000, k184, k184 + 0x2000080000000], [k219 - 0x1f00ffc04000000, k255 - 0x1ffcdfff40000003bfff0ffdc3fffff80, k228 + 0x30000800000000400fe003f8000000, k219 - 0x200000000000000, k556 - 0xfdffffffff880000006ff7ffc4ffd000103ffbfffe5000000021ffbfffc403dffffd07ffffff803fffffe01007ffbc00e1fff000407ffe000f000000020108fca0ff, k229 + 0x20300004000000008000000000000000, k205 - 0x10000000400010000020000000, k205 - 0x1000000040000fc00010000000, k205 - 0x1000000040000fc00000000000, k205 - 0x10000000400010000010000000, k236, k233 - 0x80001ff400000001000, k236 + 0x40000000, k236 + 0xf0003c0000000, k277 + 0xfffbdfff00000001c000effe1ffffff80, k246 + 0xffbdffeffffbf7fffe0fbfe3efffef80, k236 + 0xf0003c0000000, k256 - 0xffffffffffff03ffc10000000, k205 + 0x1fff0000fffc000000023e0000080, k266 + 0x30000bff1ff7c7fe0e000380001000, k277 + 0xfffbdffefffc0001c000effe1ffffff80], [], [k219 + 0xffffffffffe0ff003fc000000, k242 + 0x3002e001bfffff803fdff8fdfe3ffef80, k273 + 0x2fff3dffe0007f0023bff7ffe03fffff80, k232 + 0x3001e0017fffff804fdffcfdfffffef80, k206 - 0x8040200000000001000, k256, k199 + 0x2003dff9ffffff803fe07ffe1ffffef80, k256 + 0x10000000, k256 + 0x400010000000, k273 + 0x2fff3dffe0007f0023bff0ffde3fffff80, k277, k277 + 0xfffe80000000, k199 + 0x2003dff9ffffff843fe03ffe1ffffef80, k215 + 0x2030001c00000000400ff003fc000000, k219 + 0xffffffffffe00000000000000, k493 + 0x3cc0000eb6bb5361dcc000079801e600000079801e04e0000797a4dfffffe385fffffebc0, k215 + 0x4030001c000000008000000004000000, k205 - 0x400010000020000000, k205 - 0x40000fc00010000000, k205 - 0x40000fc00000000000, k205 - 0x400010000000000000, k246 + 0xffbdfffffffff7fffe00bfe02fffef80, k246 - 0x80001ff3ffff0001000, k232 + 0x1801e0017fffff801fe00bfe077ffef80, k236 + 0x1000000000000f0003c0000000, k205 + 0xfffffffffffffffe000000003e0000000, k233 + 0xfffe000ffffff800fe0fbfe3efffef80, k205 + 0xffffffffffffffc200000003e0000000, k256 + 0xfc003f0000000, k256 + 0x40000fc003f0000000, k255 + 0x20030001bff0fffc8000f0003c0000000, k205 + 0x3e0000000, k277 + 0x1c000f000200000000], [k496], [k261 + 0xf0003c0000000], [k196 + 0xf0003c0000000], [k255 + 0x200f0007c00000000000f0003c0000000], [], [], [], [], []]⟩
private def g0113 : PLift (Goal 0 1 1 3) := ⟨solve0 []⟩

/-
FAR nonhalting certificates for write-1 transition at state 1 blank, hole at (3, 1).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/
private def g1000 : PLift (Goal 1 0 0 0) := ⟨solve0 [k296 + 0xe0083801fffffffffff000]⟩
private def g1001 : PLift (Goal 1 0 0 1) := ⟨solve0 [k300 + 0xc0083c020f0003c0001000]⟩
private def g1002 : PLift (Goal 1 0 0 2) := ⟨solve0 [k292 + 0x100083c020c000300001000]⟩
private def g1003 : PLift (Goal 1 0 0 3) := ⟨solve0 []⟩
private def g1010 : PLift (Goal 1 0 1 0) := ⟨solve1 [[k282 + 0x30000400000107c0420f8003e0001000], [0x207820c4089e0, k301 + 0x3000040000000, 0x207820c4089e0, k128 + 0x400000008080200000000001000, k50, k293, k50, k423 + 0xf2fffc70c00f2c3480da4d1115f0d80db5ffaf3d06a88f5e23aa48e5531c9bd8b5e219b56486ff, k106, k523, k102, k43, k291, k43, k39, k102, k291, k301, 0x100b8c00e001200048070080c04008021e0107922, k287 + 0x80000000000000000, 0x100b9c00e001200088070080c04004021e0107922, k102, 0x100ba400e804200108074081c04020021d0107d22, k127, 0x100be400f004200208078081c04010021e0107922, k102, k287 + 0xffffc0000000080000000000000000, k102, k280 + 0x20000800000080801f3fffc00001000, k127, k116 + 0x7fe01ff7fff0007bfefffffffffc000, k301 + 0x1000040000000, k379 - 0xd4be600007980d49ffc341e5f0d00001e620094f306a53529a94f3079bcc0, k406 + 0x7983ca19f867867e386003db3000b630cffffbfeda22b2b45e5656a19f0c8a40, k406 + 0x3ca19f867867e386003cc0000b630cffffbfeda22b2b45e5656a19f0c8a40, k293], [k282 + 0x50000400000207c0820f8003e0001200], [k22, k530 + 0x7fff80001fff000007ffe00001fffdffffff00ffffffc03ffffff013ffdbfc0400000000000000000ffff00000000000000000000000000, k22, k16 - 0x10000, k16, k16, k17, k105, k17, k0, k10, k107, k10, k0, k46, k0, k46, k18, k96, k18, k2, k29, k69, k29, k2, k46, k2, k46, k69, k135, k69, k135, k9, k355 + 0x38f400000000038f3e56b49b9508efe56b485383a1e0e0e3b38638ee2bd40, k9, k0, k30, k11, k30, k0, k0, k11, k11, k18, k96, k18, k2, k29, k69, k29, k2, k46, k2, k46, k69, k69, k379 - 0xd4be600007980d4a000001e6000000000020094f306a53529a94f3079bcc0, k395 + 0x3cbd821867fffe19f2b5e2197a4a432f8590cbda81656c0f2cad83cc000000000], [k282 + 0x90000400000407c1020f8003e0001400], [k293 + 0x8000c000300000000], [k282 + 0x110000400000807c2020f8003e0001000], [k17, 0x10090c004201200048021100044069040801069a2, k17, k17, k36, k36, k17, k54, k37, k54, k530 + 0x18000000000000bfff27ff0009bffff000007ffe007bff100ffdffc40009fff404ffdbfc4000181fff400807ff1009f1ffe001f01ffe007f20410fc00, k546 + 0x2fffb007e000000000fffc007d80401effff83ffc7f80403effff83ffc803dffc02003800007e3e00001f83e00007e404300000, 0x207320c4089e0, 0x207320c4089e0, k105, k45, k287 - 0x3ffff00000000, k45, k105, k287, k287 + 0x100000000, k356, k355, k17, k489 + 0xf2fffff869cf361a73ce000eb6619ffff86802d90079bc467fffe56bfff8e17fffda0140, k17, k17, k36, k318 + 0x1e6000073ce000eb680000b64000000007980000005b23cbffa4e0000001440, k36, k17, k54, k37, k54, k280 + 0x2000080000080081f0000000001000, k17, k17, k0, k1, k1, k0, k2, k0, k2, k354, k353, k282 + 0x80400010000407c1020f8003e0001400, k289, k280 + 0x800020000008020200000000001000, k283, k282 + 0x201000040001007c4020f8003e0002000, k283, k294 - 0x37fff03ffc10000000], [k282 + 0x210000400001007c4020f8003e0002000], [k290 + 0xfc0fff04000807fe020c000300001000, 0x20d321a4089e0, k303 - 0x7ffffffff7fffcffffc0000000, 0x20d321a4089e0, k64, k297, k64, k96, k297, k96, k530 + 0x140000000500000000000000004ff80007e00c0000000100007dbfe0001f800ff8000003f0000300fe0001403fe0003000200000, k297, k290 + 0xfc1fff08000807fe020c000300001000, 0x20f7a1e4089e0, 0x20f7a1e4089e0, k0, k1, k351 + 0x1c7a00071e8001c5c9249b8a4bffe1dc09ba4e000, k1, k0, k2, k0, k2, k518, k294 - 0x1c0007000000037fff03ffc10000000, k289, k294 - 0x180006000000037fff03ffc10000000, k283, k297 - 0x300003ffffffffffff3fffd00000000, k283, k297 - 0x1fffffffffffffffff3fffd00000000, k291 - 0x7fff3fffd00000000, k21, k530 + 0x17fffffff800007ffe000000005ffffff80000000c00000001003fffbfe0000000000000000001000000000000000000000000000000, k21, k11, k12, k12, k69, k11, k69], [k296 + 0x80001fffffffffff000], [k212, k302 + 0x3e0000000001f08000205f0007c001000, k222 - 0x100003fffff7fffdfffffffffff000, k112 + 0xe000380000037ffffffffffffc000, k282 + 0x801000040004080001ffbffff0001400, k297 - 0x3f0007bffffffcffff0000000000000, k237 - 0x100003fffff7fffdfffffffffff000, k302 + 0x8000210000000001000, k211 + 0x1e0000000000f08000200f0003c002000, k112 + 0xe00038000003800007fffffffc000, k211 + 0x3e0000000001f08000201f0007c001000, k297 - 0x3f0007bffffffd00000000000000000, k211 + 0xe070007c000708000200000000001000, k530, k222 + 0xc0600078000608000200000000000e00, k105 + 0x400000000000000000, k294, k265 - 0x20000800000000000000000004000, k288, k531, k288 + 0x100000000, k211 + 0x100004000008000200000000001000, 0x100814008002200088040104004040040801069a2, k223, k124 + 0xe00038000080001ffffffffffd000, k282 + 0x802000080004080001ffbffff0001400, k238, k222 + 0x1c0000000000e08000200e00038001e00, k238, k222 + 0x3c0000000001e08000201e00078000e00, k280 + 0x2000080000084001f0000000001000, k297 - 0x3e00077ffffffd00000000000000000, k212, k223, k103, k104, k104 + 0x800020000000, k103, k103 + 0x2000080000000, k518, k280 + 0x800020000008400200000000001000, k282 + 0x20100004000100800020f8003e0002000, k286 + 0xf8003e0000000, k294 + 0xfc003f0000000], [k301 + 0x8000f0003c0000000], [], [0x20982104089e0, k578, 0x20982104089e0, k73, k73, k76, k93 + 0xdfe0000, k76, k69, k82, k69, k82, k90, k69, k90, k69, k172 + 0x8000200000000001000, k69, k474 + 0xb640002d900003cc000000000000000000016c800, k577 + 0x2b3faffa980a0acfebff53014acfebffa980a0acfebfefc81eacfebffe4f832975ee8288bb654958b5950819669c034248189d4c05b1b9b73fd4c05c248189fa980aaba4c7e800cfec00000002b4005d2616ae930a012ebd79abe00628e0c5d7ba002731b77530140a22ed402b4109f2b01559fdd67cac04b450a19fcd2ab6d9ebffeb1238e39ebffebba18a917bffd4fbbcac52ff80301, k476 - 0x16c80005b200007972b5fffcad80016c800006a50001a93ffc70bfffc34000, k546, k410 + 0xb640002d900003cc1e6000079800000000025f800, k452 + 0xd3338034cce0069d68f286803ca19fe9380000779a001de6803cb0d003cc000, k333 + 0xb640002d900003cc000000000000000000016c800, k76, k93 + 0xdfe0000, k76, k69, k82, k69, k82, k90, k69, k90, k69, k69, k524 + 0x660000004000000007fffffff74002cbf000007fff800000ffdf0000fff804007ffffc00400001c003ffe00fffffffff80cbffffff800000102000000003b7fdfb00, k336 - 0x16c80005b200007970cffffc3400016c7ffffffffffffffff867ffffc34000, k453 + 0xb640002d900003cc00000000000000000001e6000, k468 + 0x7783381de0ce03bc568ef34003bccffe93800006a50001a940079068003cc000], []]⟩
private def g1011 : PLift (Goal 1 0 1 1) := ⟨solve1 [[k282 + 0x2010000401000800020f8003e0001000], [k290 + 0xfc7fff800100083c01fc0fff04001000, k298 + 0x3000040000000, k290 + 0xfc7fff800100083c01fc1fff08001000, 0x20732024089e0, k106, 0x20732024089e0, k44 - 0x2020000, 0x20622044109e0, k287 + 0xffffc000000000000, 0x20622044109e0, k105, k581 + 0x2d1de4d3bc0e31ffff4b87b838e7bec85d7130a0e325a3b6f6b5438c8b47844f556e0e320b47575e618e34d1e11b95d220d448424f86708a4ab7f3c273321cabb002a855d1c008abfd70540eb948397b0f573d14eca66dd574edf9a16c13c9c485892aa9831dcfb03848951bba4280179fec3b8f067cf1959e1e7bfb864000b3c3b8f60b915744f0efcac910cfce2b0f56e8b4f0976e8f15db468786b823f2d4f3a4c0e8f5043662d1691a155a1935778701041554151d1694fa910d2b0ba7c58274ab57b338090a309b5dfdd822ff, k305 + 0x7980001e233e03383c40ce07885681e600007980000eb67fffffffffc33ffcad7fff49c000, k288 - 0x4000000000000, k295, 0x20e72024509e0, k47, 0x20e72024509e0, 0x20e72044609e0, k287 + 0xffffc000100000000, 0x20e72044609e0, k47, k47, k287 + 0x3ffffffffc000100000000, k47, k287 + 0x40000ffffc000100000000, k295 + 0x400010000000, k94, k106, k94, k105, 0x20e72044709e0, 0x20e72044709e0, k105, k95, k95, k298, k287 + 0x10000400000000000000000, k298 + 0x1000040000000, k287 + 0x10000400000000100000000, k93, k47, k93, 0x20632044409e0, k549 + 0xf00000003c0000000000000003bff07ff9fdfcf80000001dff8fdfc1ffe7fff1fffffffc80007c7effbfa2ffc80000c004600000, 0x20632044409e0, k47, k47, k420, k47], [k282 + 0x4020000801000800020f8003e0001200], [k282 + 0x201004000100080001ff8fffe4001000, k551, k282 + 0x402004000100080001ff9fffe8001200, k17, k102, k17, k0, k28, k284, k28, k0, k46, k0, k46, k286 - 0x800020000000, k35 - 0x8000, k45, k35 - 0x8000, k1, k28, k299, k28, k1, k45, k1, k45, k299, k545 + 0x40000901e00002407800010ffec00013fd700024000600043fffe011cffffc00107d7fc0f00ffff0080fd7fc0201fd27fa90058003a4005e00ef0100a03bc01e2212a60ff, k541 + 0x1f00000007c00000811000010006ffffc800200001c007fffc400000140eff8003c0ffdffff03ff800200000000000fffe3fbf1fff8ff00780e1fff1005e00001e1472f74ff, k550 + 0xf00000003c0000000000000003c0007001e000fc0000001f000f0001c007800078000000f00078001e00230001e000f004800000, k418 + 0x1e5fffffff0cf86f5b3ffff0cf867f82952680f2e19ffff867bfe0, k418 + 0xf307983cbffff8687980001e60000000000000000000, k418, k35 - 0x8000, k45, k35 - 0x8000, k1, k28, k285, k28, k1, k45, k1, k45, k286, k299 + 0x400010000000, k17, k102, k17, k0, k28, k28, k0, k46, k0, k46, k417 - 0x2504f95acae6f3aa4f95cde664f9fa93d67e6835a32940, k51, k303, k51, k2, k29, k285 + 0x800020000000, k29, k2, k46, k2, k46, k286 + 0x800020000000, k299 + 0xc00030000000, k413 + 0x3c468000000003c63ed00075b43c63ed000071eb96f4892e1b6cb8f5c3d40, k280 + 0x4000100084001f1fffc80001000], [k282 + 0x8040001001000800020f8003e0001400], [k290 + 0xfc800000000107fc420c000300001000, 0x20e620c4089e0, k304 - 0x80000000, 0x20e620c4089e0, 0x100204008040201008000100804000040001069a2, k67, k304, k67, k523 + 0x7f803ffbffffffff070003ffe000011ffc000001fffe7fffefffbffffbffffffefffffffffffffe7fffffffbffffc00000ffe8000033bfbf800, k303, k304, k303 + 0x1000040000000, k304, k307 + 0xf2fffe93749ba4e0d49867e1a0b638682d90f303cfcc0000f3000016c7fffda0800, k290 + 0xfc800000000207fc820c000300001000, 0x20b52024089e0, 0x20b52024089e0, k65 - 0x10000, k65, k65, k107, k289 + 0x40000ffff0fffc40000000, k107, k108, 0x20e62044809e0, k289 + 0x100000000000000000, 0x20e62044809e0, k108 + 0xe000380000000, k68, k108 + 0xe000380000000, k68, k289 + 0x4000100000000000000000], [k290 + 0xfc7fff200100083c020c000300001000], [k17, k94, k17, k17, k27, 0x20a52024509e0, k27, k4, k44, k4, k44, k66, k99 + 0x107fc4210000000001000, k66, k99 + 0x107fc4210000000001000, 0x206320c4089e0, k549 + 0xf8000000300000000e00000003dffffff007f81dfc07ffffffffff80dfc01fe07ff007fffffc100003ff01bf813fc01fffcfffe00000, 0x206320c4089e0, k102, k6, k7, k6, k5, k5, k7, k7, k17, k94, k17, k17, k27, 0x20a52024509e0, k27, k4, k44, k4, k44, k99 + 0x207fc8200000400001000, k66, k66, k17, k17, k0, k1, k1, k0, k2, k0, k2, k31, k549 + 0xf800f00030003c000e00000003e003bff07ff9fdfcf80000001dff8fdfc1ffe807f0000001fc00007c7effbfa31fc00000c004600000, k31, k3, k8, k3, k8], [k282 + 0x20100004001000800020f8003e0002000], [k280 + 0x10008400200000000001000], [k295 + 0xfc003f0000000], [], [k299 + 0xc00030000fc003f0000000], [], [k77, k91 + 0x40000, k77, k77, k83, k83 + 0x40000, k83, k66, k91, k66, k91, k66, k170 - 0x200007ffef7ffbdefffffffffb000, k66, 0x20e420c4089e0, k577, 0x20e420c4089e0, k274 + 0x7fe017f800000080000000000004000, k67, k67, k316, k316, k77, k91 + 0x40000, k77, k77, k83, k83 + 0x40000, k83, k66, k91, k66, k91, k66, k66, k77, k77, k65 - 0x10000, k65, k65, k84 + 0x60000, k575 - 0x3b9ac988ca7ae6b271196b4d64f88ca7ae6b2788caa02774e1fb7fa329eb9ac9f119c568644f195e07ee051195d1982de3b9c9f62f6c3b9aac3a075d1e2fe7dd738df7addae1b8d719364a473cff11d24fa22c9aaa08fa9733b3e738f3fe330641022e4d3c55b0469001, k84 + 0x60000, k68, k68], []]⟩
private def g1012 : PLift (Goal 1 0 1 2) := ⟨solve0 []⟩
private def g1013 : PLift (Goal 1 0 1 3) := ⟨solve0 []⟩
private def g1100 : PLift (Goal 1 1 0 0) := ⟨solve1 [[0x20682204089e0], [0x20c82204609e0], [0x20682204089e0], [0x20682024089e0, k158 + 0x10000400000000080000000000000000, 0x20682024089e0, k50 - 0x8010000, k50 - 0x4000000, k158 + 0x10000400000000200000000000000000, k50 - 0x4000000, k56, k160, k56, k38, k42, k161, k42, k38, k89, k158, k89, k98, k577 + 0x4eb9ee5ffffff7e40efffffffaa2d9ebffffff53013fffffffe523719a60280000000f3f33ccacfec040df88a796c9d61a4d8acfec081bf1025d7b9faee896159fd800acfebdf903c0acfebfa9809fac349b288bafa2d9ebffffffaa2d9ec0567f5f32917bffffffffffffff7e559c91c1ffea6022980a000a2296cb6febfffffaee896000159fcd3013ffffffaa2d9dc3ce1100, k98, k89, k86, k86, 0x20c02084209e0, k89, k540 + 0x1fc0000007effc0801fc0000001fbff01fe03bffdfffeffc01fe05003ffffffff01fe00fefdff81000f9fe00ff007fe03fffffdffbfc00, k89, k265 - 0x1f0007c001800380000000000000000, k265 - 0x1e00078001800380000000000000000, k158, k454 + 0x1c7a0000b6401b870034ae4342e82867ff867ffc340eb67867c3402d755ce8ae0002f2b6f5f, k161, 0x1005040040084002100201028040280408010a9a2, k158, k158, k529 + 0x7fef8008fffbe0021fff000001ffbe0020077ffff80f00000001e03fdc001dffffdf000fffffc004ffeff00123dbfc003e00237f700000, k158 + 0x8000200000000000000000000000000, k98, k312 + 0xb6400000000000005b20000000b640002d900003cbfffffffffffffffffff9d4800, k98, k89, k86, k86, 0x20c02084209e0, k89, k312 + 0xb63ffffff0d00003ada0000000b640002d900003cbfffffffffffffffffff9d4800, k89, k160 + 0xfff84000000400000000000000000, k160 + 0x400000000000000000, k158 + 0x200008000000400000000000000000, k158 + 0x400000000000000000, k158 + 0x800020000000400000000000000000, k273 + 0x200000000000f083fc1f0fffe40001000, k158 + 0x400000000000000000, k273 + 0x201000040001f083fc1f1fffe80001000], [k50 + 0x18000000], [k50 - 0x5fc0000, k50 + 0x30000, k50 - 0x5fc0000, 0x20c82044609e0, 0x20c82184609e0, 0x20c82044609e0, k540 + 0x801c000020170fc40000c0000000fbff0ffe1fbf1de006ffc3ffe3fff100003bff1ffe1fbf0dff87ffc37fe1fff1fffe20007dfe3ede000, k47, k460 + 0xb640111586835280000f2858c1c116343c45949f79982b7cc1e61cb6468011126ff, k85 + 0x40000, k161 + 0x200000000, k85 + 0x40000, k38 + 0x40000, k47, k158 + 0x200000000, k47, k50 + 0x30000, 0x20c0a1c4609e0, k97, 0x20c0a1c4609e0, k397 + 0x3cbffffffffffe1af30f11dcc071e0683ada79b96d9e5ffffc33cad61a00, k43 + 0x30000, k49, k43 + 0x30000, k39 + 0x40000, k90 + 0x8040000, k97, k90 + 0x8040000, k49, k222 - 0x1819bf0877e1783bffff923ff79019bf, k49, k50 + 0x30000, k348, k399 - 0x79bcc000000003cc0000f30797ffc34000000000003cc0000000000000000a20, k399, 0x20c82104609e0, 0x20c82104609e0], [k50 + 0x18000000], [k56, k94, k56, k56, k41, 0x20452024509e0, k41, k38 + 0x2000000, k87, k94, k87, k49 - 0x6000000, k49 - 0x6000000, k459 + 0xf300003cc0000000088ae1a222be1a798018aeb638e180016c83cb8e91bcc01e6f286f980798a80, k160 + 0x80000000000000000, k523 + 0x8000000020000000b8000001c0000000700000000c000000010000000000000000000000000000000000000000000000000000000000000000000000033c000000, k159, k43, k49, k43, k39, k159, k49, k49, k329 + 0x7980001e600007980000007980001e600003cc000000000000000000000000000, k56, k160, k56, k38, k41 - 0x2000000, k161, k41 - 0x2000000, k38, k89, k158, k89, k458 + 0x7943401e50d007943400000000000000000000000000000000000000000000000, k466 + 0x7943401e50d0079434000000000000000000000007980001e6000000000000000, k56, k160, k56, k38, k42, k161, k42, k38, k89, k158, k89, k56 + 0x6000000, k95, k56 + 0x6000000, k89, k43, k49, k43, k39, k89, k95, k89, k49, k49, 0x1000c4007001200050008080e0400902024109922, 0x100144004002400090008100a0400a0400810a9a2, k158, k43, k49, k43, k39, k158, k49, k529 + 0x7fef8080fffbe0201fff000001ffbe020007800ff00f00000001e03fdc001e003fbf00ffffffc040ffeff01023dbfc04060002ff600000, k49, k56 + 0x6000000, k95, k56 + 0x6000000, k89, k43, k49, k43, k39, k89, k95, k89, k49, k49, k242 + 0x6fffdfffffff8f83e400f8fdfe3ffef80, k348 + 0xf300001e60000f300003cc00079807980001e600003cc00000000, k348 - 0x1e5fe1a7970d00f2e1af20df3000222bfff86800000f2e1af6cbc340f3083a0, k273 + 0x33fffe0000000f0043c200ffde3fffff80, 0x1e61e23b980001e60f6db11be600001e60000f33c468f300000f4e6007a711a07b660007980003d433844, k399 + 0x1e5ffffffffffffffffffffffffffe1a00003cc00000000], [0x20c82204209e0], [0x20c0a204709e0, k96 + 0x8040000, 0x20c0a204709e0, 0x1e61e23b980001e60f6d3981e600001e67980f31e600f379800f4e6007a711a07b660007980003d433844, k85 + 0x1c040000, 0x20c52024609e0, k97, 0x20c52024609e0, k161, k93 + 0x2020000, k97, k93 + 0x2020000, k161, k92 + 0x40000, k97, k92 + 0x40000, k93 + 0xe020000, k222 - 0x1f98fff85f812430017e143fc79019bf, k93 + 0xe020000, k85 + 0x1c040000, k94, k159, k94, k158, k85 + 0x40000, k85 + 0x40000, 0x20c02004609e0, 0x20c02084609e0, k158, 0x20c02084609e0, k87 + 0x1e040000, k96 + 0x8040000, k87 + 0x1e040000, k91 + 0x1e040000, k91 + 0x1e040000], [0x20c82204209e0], [k329 + 0x1e600007980000f301e600007980001e6000000000000000000000000000000, k433 - 0x6a4ffcad7fff2b5fffcad800000000000001e5e19ffffffffffffff8687980000000, k471 + 0xd4a00071e80000f300003cc0000f30000000000000000, k450 - 0xb640002d900003cc001de6800779a000ef3400788d001e23400000000000000, k458, k329 + 0x3cc0000f300003cc000000000000000f300003cc0000f300000000000000000, k466, k458, k471, k466 + 0x38f4000e3d0003ada000eb68003ada000000000000000, k552 - 0x5fffffc03000000f0dffff103fffffd000007ff1ffffe1fdc0000000080400000e000000018000000020000000f8004000fdffff801f7ffffbffe0000000020000, k552 + 0x3fd7fffff0e00000f0000000efffff801e00001bfe3fffffffffffffffffffffffffffffffffffffffff0fffffff1000007fe20000040000000000000000, k563 - 0x90000000240000001840003ffe4000f00000001dfff7ffea00000003fbffe4031f000000c7e0000031fbfff003c7fffe3ff800000057fffff7f49ffffffffffa1700, k348 + 0x5b200016d63d02dac783860f295acad72b595b35282dac7936c78f46a534860, k563 - 0x90000000240000001840001ffe4000e800000019fff7ffea000000037fffe40300000000c00000002ffffff003a7fffe3ff000000057fffff7f49ffffffffffa1700, k529 + 0x6f880000fbe200001f00000001be20007f8000f0ff0000001fe023dc01fe0003bf0fffffffc400ffeff1003fdbfc40060002ff600000, k433 - 0x6a4ff1497ffc525fff8e1800000000000001e5e19ffffffffffffff8687980000000, k450 - 0x1de6800779a000ef3400779a001de6800000000000000, k458 + 0xb640002d900003cc00000000000000000000000000000000000000000000000, k332, k467, k331, k473, k472, k332 + 0xf3000000000000000000000000000000, k467 + 0x38f4000e3d0003ada000e3d00038f4000000000000000, k331 + 0xf300003cc000075b4003cc0000f300000000000000000, k329 + 0x7980001e600003cc000000000000000000000000000, k458, k467 + 0x79800000000000000000000000000000000000000000000000, k329, k329 + 0x7980001e600007980000000000000000000000000000, k330, k471 + 0x75b4001d6d00038f401c7a00071e8001d6d00003cc0000f30000000000000000], [k50 + 0x18030000], [], [k50 + 0x18030000], []]⟩
private def g1101 : PLift (Goal 1 1 0 1) := ⟨solve1 [[0x20a82024809e0], [0x20c820c4089e0, k73 + 0x8050000, 0x20c820c4089e0, k274 + 0x10000380000000080000000000000000, k73 - 0x8000000, k73 + 0x8030000, k73 - 0x8000000, 0x1e6088b7981e61e6079800097e00025f800088b02046f30079bcc1e607980811f9801e7e60079bdd37b04, k275, k556 - 0xf7ffffffe007fffff48fffffc6ffffffffbffffffe7fffffffe000000007e3ffff01ffffffc07f3ffe801ff007ffffff01ffffffc07ffbfffffffe9ffffca7fdf800, k274 - 0x7ffffffff80000000000000000, 0x20812084109e0, k315 + 0x3527fffe19ffff8680000f300000000000000003528000000000, 0x20812084109e0, k60 + 0x8000000, k313 + 0x352800000000000000001e5ffffffffffffffffc340000000000, k317, k73 + 0x8010000, 0x2080a184509e0, k72 + 0x20000, 0x2080a184509e0, k437 - 0x80f99ffff868003bcd03cbfffffff0934001e9cbfffff0c0d03cc1e5ff8602a20, 0x20812184609e0, k68 + 0xffc0000, 0x20812184609e0, k313 - 0x797ffffffffffffffffe1a00000000000000000000000000000, k64 + 0x8030000, k68 + 0xffc0000, k64 + 0x8030000, k68 + 0xffc0000, k237 - 0x7819ef087e05783fbffe72bfdf9003bf, k68 + 0xffc0000, k73 + 0x8010000, k425 + 0x1e5ffffc340000000f2ffffe1a000000000000000000000000000, 0x1e61c7a7980f31e61116002046000204600102321390f379800f3079879f980079800008118003d433844, 0x1e61c7a7980f31e61c7a00f4e6003cde6003db33bcd0f3e3d00f381187a6f3407a011808873403d433844, 0x1e61c7a7980f31e61c7a0799e601e61e601e6f330690f3b6400f381187a0118079879808191803d433844, 0x1e61c7a7980f31e611160799e600799e603ccf330690f388b00f381187a0118079879808154c03d433844, k73 + 0x8030000, k73 + 0x8030000], [0x20a82024809e0], [0x20a82024089e0, 0x20a82024089e0, k73 - 0x10010000, k73 - 0x10000000, k73 - 0x10000000, k79, k166, k79, k60, 0x20812004109e0, k169, 0x20812004109e0, k60, k63, k164, k63, k80, k72, k80, k61, k85, k69, k85, k61, k63, k69, k63, k69, k173 + 0x8000201000040001000, k69, k166 + 0xfff84000000000000800000000000, k162 + 0x200008000008000200800000001000, k164, k265 + 0xbfe3fff8fffe3ffc10001800060000000, k169, k265 + 0xbfe7fff9fffe7ffc20001800060000000, k164, k164, k548 + 0x7ff7ff88ffefffe21ffe000001ffdffe1fff100f7fffc3fffffff11bfffffc403dff87ffffff0fffffffe20000f7fe2007fdff9f100000, k171, k80, k72, k80, k61, k85, k69, k85, k61, k63, k69, k63, k69, k69, k425, k413 - 0x7980b645b23cbc340f3000ef341e9a9b61a6f24ee2b1316a375dee2ad83cc22560, k437], [0x20c82044809e0], [k74], [0x20c82044809e0], [k79, 0x1004440100014000500211000440a80408010a9a2, k79, k79, k98 - 0x2018000, k98 - 0x2018000, k79, k79 + 0x8018000, k541 + 0xf00000003c0000000f00000000f003c00002002ffc80004c00000003bff1f800fff07e00effc1f800fff080003bff1fffffbf08000000017ffffff0800000001dfe0ebfc00, k79 + 0x8018000, k583 + 0x628e24c24041c7a04f0d9edc36f8b76a623ffc69a2f84884f0b48000070f1a27f56e05527fffe9c81264d9ed0c9ff1300e1d3a6af6419448019ebea8a57161befffff130f94277bf9e8a2b6783662c1a0f1d11f107798818ce0062214794cc62063380188764ab2dfceba00f1514c3191f29244617d33d16db079764f5c242eb21473becab99b8d25883626242074a634460f063fa590d291759cb48032e6ee450f8de4329a934fa3012a6eedae8e5a3782bfe4d96418738b303b1277188c67b1064159ae8dfe3288f1300c433ca51d2cd912f7b38677ab7bb10cedf37c3c647417b5cb2600c6caf31e157d80f7c82420eacd833fe8657d32b4420e3d0278e300000000000000000ecff3bcc40ca2314dac2a7a3ba8116fcd07ea2726c57cfca7a5ced06a0ff2178c58ec03081264636d6eb9df9a0107f0edcea4d21e989ec09172efb7c8d4a975dbd3a621865047b756cde7ba80, 0x1e603cc798003ea603cc00088b0007d4c00088b00079f980001e60079f9800003ea6000fa98003d4ac084, 0x20c320c4089e0, 0x20c320c4089e0, k166, k62, k166 + 0x200000000, k62, k166, k166 + 0x8000000000000, k548, k166 + 0x8000200000000, k79, k311, k79, k79, k98 - 0x2018000, k310, k98 - 0x2018000, k79, k79 + 0x8018000, 0x100144010002400090008100084008040a010a9a2, k79 + 0x8018000, k237 + 0xf000200007ff807c081ff8003e0005000, k79, k79, k60, k60 + 0x10000, k60 + 0x10000, k60, k61, k164, k61, k425 + 0x3527c34d4a079b529a8d5b06c1b6c1a8d5ca97cee73cf91ef6402e846c80, k85 + 0x60000, k169 + 0x10000400000000, k85 + 0x60000, k60 + 0x80000, k62 + 0x70000, k165, k62 + 0x70000], [k73 - 0x7f90000], [0x20c0a1c4809e0, 0x20832184089e0, k71 + 0x20000, 0x20832184089e0, k437 - 0x80f96432f868003c45947a1a6f2c772f860a5389479dbcdeb6f890bccf867c220, k64, k71, k64, k437 - 0x80fd3032f868003c45947a1a6f2c772c338a538941e7c34d4a74c4527c33e2420, k71 - 0x20000, k71, k71 - 0x20000, k71, k237 - 0x7ff900045fe7273c01d874271f9013bf, k71, 0x20c0a1c4809e0, 0x20c7a1c4089e0, 0x20c7a1c4089e0, k164, k69 - 0x10000, k69 - 0x10000, k164, k69, k164, k69, k548 + 0x8037ffff407dfffff00000000200e0006ffff880fc0000001efec00001bfffe1ffffffffffffffffffffffff8800003fdfd82900000, 0x20812184809e0, k70, 0x20812184809e0, k165, k64 + 0x70000, k70, k64 + 0x70000, k70, k70], [k73 - 0x7f90000], [k433, k475 + 0xf300003cc0000000003528000d4a00003cc000000000, k452 - 0x16c80005b200007980003cc0000f30000000000000000000000000000000000, k333 + 0x9048002411c3481170d00b603402da6c803cbffffffffffffc33ffffda0800, k458 + 0x6a4ffcad7fff2b5fffcad800000000000001e50cfffffffffffffff86bcc00000000, k333 + 0x9048002411c3481180000b640002da6c803cc000001e5fffffffffffda0800, k468 - 0x16c80005b20000798001e600007980000000000000000000000000000000000, k434, k475, k475 + 0x2d90000b6400000000007980001e60000b64000000000, k468 + 0x5b200016c800788cfffe19ffff867ffffffffff1497ffc525fff8e180000000, k468 + 0xd4a000352800788cfffc33fffffffffffffffff2b5fffcad7fff95b00000000, k334 + 0x798000000000000000000000000000000000000000000000000, k474 + 0x3c5d480f17520790e171c30b6070c2da6c803cbfc33ffff0cffc37cbffda0800, k474 + 0x791d481e47520790e172b60b60ad82da6c803cc07980001e5ffc3b97ffda0800, k413 - 0x797fc34797ff0d00077a1980f138230289c000000003cf52609451ffffc33e5960, k433 + 0x16c80005b200007980000000000000000000000000000000000000000000000, k336 + 0x3cc00000000000000000f300000798000000000, k452, k336, k458 + 0x6a4ffe19ffff867fffd27000000000000001e50cfffffffffffffff86bcc00000000, k468, k469, k476, k337, k476 + 0x1e6000079800000000007980001e60000b64000000000, k336 + 0xf300003cc00000000003cc0000f300001e60000000000, k433, k452 + 0xf300000000000000000000000000000000000000000000000, k334, k335, k413 - 0x797ed04797c24cffffe2188df1382302bee7fffe198a4ed8e09bcb9fffc33e4f40, k335 + 0xf300003cc00016c800000000, k334 + 0x7980001e600003cc000000000, k541 + 0xf00000001c0000000f00000000f000000000000003fffffd00800000000ff83ffceffe0feffc0181000f02003fbff021dffbf02038003ff81e004f0081e003ffe1e12ff400, k333 + 0xf46c803d1b1c3b9f970d00b603402da6c803d3980001e600003cbffffda0800, k474 + 0x791d481e475203c4e172b60b60ad82da6c803d3906801e41a003cbffffda0800], [k74], [], [k74], []]⟩
private def g1102 : PLift (Goal 1 1 0 2) := ⟨solve1 [[k24 + 0x1e078000], [0x20c32204089e0, k72 + 0x8040000, 0x20c32204089e0, 0x20c32024089e0, k275, 0x20c32024089e0, k62 - 0x8010000, k62 - 0x4000000, k314, k62 - 0x4000000, k274, k575 - 0x3b9ac9c46544e6b271196b4d64fc46544e6b271195139acdf547682329e06dc41c46cb0cc9904663ac533be23390de8140001d562f6b4d2f843a0ec190bd67e4d800852ddb57fffff13738b264ff120dea6c2c9ab8e0c664b3b791fee17e33f3bdbf064d43c909869001, k315, k274 + 0x400000000000000000, k62 + 0x18000000, k71 - 0xdff0000, k72 + 0x20000, k71 - 0xdff0000, k71 - 0xbfe0000, k71, k71 - 0xbfe0000, k313, k71 - 0x8000000, k71, k71 - 0x8000000, k71, k265 - 0x201dbf07cfd9f8a30037ff2400f9057bf, k71, k62 + 0x18000000, k71 - 0xdfe0000, k275, k71 - 0xdfe0000, k274, k71 - 0xbfd0000, k71 - 0xbfd0000, k274, k71 - 0x7fe0000, k71 - 0x7fe0000, k553 - 0x78003c00f00078001e00000001e000ef800fff870003ffffe000fff87e003ffe207f000000ffc000001fefd00001fc00000000900000, k71 + 0xffe0000, k72 + 0x8020000, k71 + 0xffe0000, k456 - 0x6a535296c8b6471eb70e3c49d29e4274a1dea6694f213a53c84e94f2169c600, k72 + 0x8020000, k72 + 0x8020000], [k24 + 0x1e078000], [k433 + 0x7a730000000000007978681e5e1a0797868000000000000000000000000000000000, k444 + 0xf4a94000000000007970d01e23400788cfffffffffff2b5fffcad7fff95b00000000, k24, k112, k24, k0, k42, k112 + 0x180000000000000000, k42, k0, k63, k0, k63, k113, k25, k62, k25, k1, k42, k14, k42, k1, k62, k1, k62, k14, k14, k242 + 0x10ffdfffffff8f7fe3fffffe2ffffef80, k552 + 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, k456 - 0x6a53529a94d4a6a535283ca4f29e595b01e4589e773075b7cc1e243309a3f80, k462 + 0x1c7a00071e8001c5c9249b8a4bffe1dc09b868000, k25, k62, k25, k1, k42, k14, k42, k1, k62, k1, k62, k114, k14, k14, k24, k112, k24, k0, k42, k42, k0, k63, k0, k63, k24 + 0x18000, k72, k24 + 0x18000, k2, k42 + 0x10000, k15, k42 + 0x10000, k2, k63, k2, k63, k114 + 0x800020000000, k15, k15, k25, k112, k25, k0, k42 + 0x10000, k13, k42 + 0x10000, k0, k0, k113, k13, k13, k340, k279 + 0xffffdfc40000df8037ff8ffe37fffef80, k454, 0x1e61c7a7980f31e612fc84e5e61e601e601e6f301e60f301e60f30f307a04e4079879808118003d433844, k454 + 0xf300003cc0000797ffffffffffffffe1a00000000000], [k41 + 0x1e070000], [0x20452024809e0, k71 - 0x4038000, k13 + 0x8060000, k71 - 0x4038000, k116 + 0x80001ffffff0007bff0000000000000, k11 + 0x8010000, k11 + 0x8040000, k11 + 0x8010000, k11 + 0x8040000, k13 + 0x8020000, k11 + 0x8000000, k13 + 0x8020000, k11 + 0x8040000, k265 - 0x2017bc070f81d8ebfc3d8723f1f9053bf, k11 + 0x8040000, k553 - 0x80003fff3fffffffefffe400020000f80000000c0002000100007fffe000200011c900000, 0x20452024809e0, 0x20452024089e0, k456 + 0x1e60f2fc33e19ffffe19f0cf8681e5dfbae3deb6f5b7ada6a5e963a00, 0x20452024089e0, k11, k12, k12, k121, k15, k11, k15, k553, k554, k71 - 0xbfc0000, k13 + 0x80000, k71 - 0xbfc0000, k123, k11 + 0x8080000, k11 + 0x80000, k11 + 0x8080000, k13 + 0x80000, k13 + 0x80000], [k41 + 0x1e070000], [k24, k71 - 0xdfe0000, k24, k24, k41, 0x20452024509e0, k41, k4, k62 - 0x5ff0000, k4, k62 - 0x5ff0000, k11 + 0x2040000, k116, k11 + 0x2040000, k116, 0x20c320c4089e0, 0x20c320c4089e0, k112, k6, k7, k6, k5, k5, k7, k457, k7, k456, k24, k71 - 0xdfe0000, k24, k24, k41, 0x20452024509e0, k41, k4, k62 - 0x5ff0000, k4, k62 - 0x5ff0000, k118, k11 + 0x2040000, k11 + 0x2040000, k24, k456 - 0x1e60f30797e1a20451c21490a4852595a169c600, k24, k0, k1, k1, k0, k2, k0, k2, k465, k464, k42 + 0x70000, k42 + 0x70000, k3, k8, k3, k8], [k62 + 0x18070000], [k0 + 0x20080000], [k62 + 0x18070000], [], [k11 + 0x20080000], [], [k11 + 0x20080000], []]⟩
private def g1103 : PLift (Goal 1 1 0 3) := ⟨solve0 []⟩
private def g1110 : PLift (Goal 1 1 1 0) := ⟨solve1 [[k220 + 0xff003fc200000000000000], [k528], [k215 + 0x2ff003fc00ff003fc200000004000000], [k22, k141 + 0x4000000080801ffbffff0001000, k22, k16 - 0x10000, k34, k141 + 0x4000000082001ffbffff0001000, k34, k17, k119, k17, k0, k28, k121, k28, k0, k46, k0, k46, k53, k577 + 0x4f922ccffffff53013fffffffa98607f5ffffeff35daffffffe50dd1c260280000000f5a3b9aacfec040df88a796c9d61a4d8acfec081bf1025d7b9faee896159fd800acfebdf903c0acfebfa9809fac349b288bafa2d9ebffffffaa2d9ec0567f5f32917bffffffffffffff7e55b23199ffea6022980a000a2296cb6febfffffaee896000159fcd3013ffffffaa2d9dc3ce1100, k53, k46, k57, k57, k40, k46, k252 + 0x200000000000000, k46, k459 + 0x3cbfffe1a00003cbffffffffffffffffffff0d000, k157 + 0x8000200000040001000, k26, k26, k0, k58, k11, k58, k0, k0, k11, k384, k11, k405 - 0x7943401e50cff0d3cc000000000003ca1a00f28e145252b50d00000, k53, k307 + 0x5b20000000b640002d900003cc0000000000000000000904800, k53, k46, k57, k57, k40, k46, k158 + 0x2000080000000080000000, k46, k125, k119 + 0x400000000000000000, k114 + 0x200007ffffffffffff7fffe0000000, k113, k114 + 0x80001fffffffffffff7fffe0000000, k252 - 0x6fdfffffffff7c3fdffffdfffffdf80, k113, k265 + 0x1800060000000, k385, k392], [k23, k50, k23, k16, k34, k73, k34, k36, k45, k36, k1, k28, k122, k28, k1, k45, k1, k45, k276 + 0x7e001f7ffffffdffff83fff90000000, k50, k209 + 0xff07ffc1f0400010001000, k50, k73, k73], [k346 + 0x7978681e5e1a0797867fffffffffffffe1a00000071e8001c7a06ac1e80000000, k407 + 0x7961a01e586807970cffffffffffffffe1a3cc000d4a000352803cb0d00000000, k346 + 0x79800000000000000000000d4a0003527e1ad4a003c46800f11a06e14681032300, k318 + 0x7d4c16c8000000079800000f3b6403cc0000f30003cc05b2f2fffd270000b65440, k407 + 0xf30000797e7cb800000000000000078c9c01e5fe1af30003ad9a4eeb6806e0cd004902c0, k412, k458 + 0x1e5ffff8e1b8dd380e3d006ddf3ffffff49c000000000000038f3a4ee3cfff49c0003d9ec0, k444 + 0x3ccd4a00035280006a4fffd26ffff49bfe1af30002d90000b64003c46800000000, k412, k466 + 0x3cc00000799a7d381d6d00038f3fffd2649bf49bffff0d0003527a4ed49fff49c0004ccec0, 0x1e601e67984459e601eda7307983cc7980f30f3000f33cc03cfcc00f37983cc01e6f301ece1c03e2049c4, k470 + 0x1e600007810a6e93800000016c7ffffd2649bf49bffff0cfffc33fa4d0d000315c0004ccec0, k318 + 0x79816c9e6000079800000000b64000000f30000000005b1fffffd270000b65440, k343 + 0x1d6d00000000000000000003ada000eb67e1be60007906801e41a03cb8680000000, k470, k407 + 0x1a9400000000000000000003528000d49fe1be6000779a001de6803cb0d00000000, k328 - 0xf2ffe1dcbffff867fffc33ffff0d001e41a0071e8001c7a0003cc0000000000, k410 - 0x7799ffe937fffa4dffff868ef3349fbccd277799c33a4dfffe93800000000016c800, k466 - 0xd498a4bffe292ffc37cbffffffffffffffffffffff8e17ffe386003cc0000000000, k447, k449, k466 - 0xd498a4bffe292fffc70bffffffffffffffffffffff8e17ffe386003cc0000000000, 0x1e601e67983cc1e6001e6f31e603cc7980f30f3003ccf300f33cc01e67987980799e601e9cc003e140704, k470 + 0x16c8000000000000000000000000000000000000000000000000, k577 + 0x2b3fafffa980a0acfebff53016b3fafffa980a0acfebfefc81eacfebffe4f832c29e9812ebdd0567f5ff5306aa945b2954958a81c069f2b06a7cac1ab52158aa79823fc2658ff615a12f49850000567eb32c7f5ada9d7d773f480f6d588e09a986094fb1d08b28180f555b53b02b3fb000000002b962cac04a9abdfb0a2296c3545180b9f818353fb0159fca7eccfb081a3fda2f173da301, k322 - 0x1e5fffffffffffffffffc340000000000, k318 + 0x1fcc8007980000f3000000b64000000007980000005b23cbffd270000b65440, k412, k320 + 0x3cbffffffffffffffffe1a000000000000000003cc0000000000, k444 - 0x3cb2b5fffcad7fff95b0003cc0000f3001e2340000f2fffe56bffc3b9800000000, k318, k529 + 0x1001900003fff40001001fffff7bffffffe5fffffff4fffffffe00000008003efff3f07fffff000dc2002201fbf1ffc003fc8000070720fffec1a7ffe0203205e28ff, k530 + 0xf00000003c0000000000000003bff8001fe00c00000001000021bfe0007f800078000000f000ff001e00014001e0000000000000, k529 + 0x100f7000040000000100fdffff7c000000c60000000d0000000000000000003efffff0800000000dc201de01fbf07fc003fd000007077f7ffec1a3ffe0203205e28ff, k383, k517, k386, k405 - 0x788d001e233ff0d3cbffe292fff8a8846800f11a001e23400000000, k400, k383 - 0xf2fe1a7980000f2fffff0df2c33e56b86786800000f30007f320000f307980, k387, k392 + 0x97e0002d90000000003b53800f11a6a5000170464e2e820d00000], [k23, k50, k23, k16, k34, k73, k34, k36, k45, k36, k1, k28, k121 + 0x800020000000, k28, k1, k45, k1, k45, k50, k26, k64, k26, k1, k43, k12, k43, k1, k64, k1, k64, k12, k12, k50, k242 + 0xfffdfffffffff83fffffbfdfffffef80, k265, k239, k114, k205 + 0x1f0400000000000, k260, k114, k264 + 0x200000000000000, k73, k73], [k17, k153 + 0x80000000000000000000000000, k17, k17, k20, k211 + 0x7201fc800007c0420070001c005000, k20, 0x20102024009e0, k55, k153, k55, k423 + 0xf2fffc70c00f2c3497a24d16c7f0d88735ffaf3d06a88f5e23aa48e5531c9bd8b5e219b61ac6ff, k120, k523 + 0x1c0000000700000000c000000010000000000000000000000000000000000000000000000000000000000000000000000033c000000, k112, k43, k320 + 0xf300003cbffffffffffffffffe38600000000000000003cc0000000000, k43, k39, k112, k525 - 0xfffff80017fffe0000000380000001600000000000017ffffffffffffffffffffc00000000000017ffffffffff80000000e0000000000040000, k326 + 0x7961a01e586807970d00007980001e5fe1a3cc000000000000007980000000000, k17, k119, k17, k0, k10, k121, k10, k0, k46, k0, k46, k411 + 0x7943401e50d007943400000000000000000000000000000000000000000000000, k446 + 0x788d001e234007906800000000000000000000000000000000000000000000000, k17, k119, k17, k0, k28, k121, k28, k0, k46, k0, k46, k52, k470 + 0x1e6000000000000000000003cc0000f300005b20000000000000000000000000000, k52, k46, k43, k43, k39, k46, k154 + 0x1008040200000000001000, k46, k37, k37, k0, k43, k121, k43, k0, k0, k516, k388, k405 - 0x779a001de67ff0d3cbffe292fff8a87cd000ef34001de6800000000, k52, k160 + 0x2000080000000000000000, k52, k46, k43, k43, k39, k46, k158 + 0x2000080000000000000000, k46, k215 + 0x400210000000000000, k401 + 0x1a93ffff0d000ef33fffffffffe19ffff95ac3400, k477 + 0x79f961dcc000079f961a003cc000001e6003cbe1a001a93ffff9d48003cbf40, k260 + 0x10c00020000000, k491, k395 + 0x4821325c67fffe56b10cc00166cdffff8680077217175201e2340079800000000, k389, k405 - 0x779a001de670c0d3c833c4328671107cd000ef37cc1de6800000000], [k218, k266 + 0x7f0007bfffffffffffeffffc0000000, k226 + 0xfe003f8000e00038000000, k18, k96, k18, k2, k29, k69, k29, k2, k46, k2, k46, k114 + 0x800020000000, k69, k69, k233 + 0xfc003f0000c00030000000, k279 - 0x1ffff01ffc08007000040000000, k246 + 0xffbe000000f7f83e0000bfe02fffef80, k55, k55, k2, k29, k530 + 0xf800f00030003c000e00000003e003bff08001dffcffffffff20000dbfc2000787fff80001fff0007f001e00231fffe000f004800000, k29, k2, k40, k2, k40, k262, k198, k271 + 0xc00030000000, k78, k91 + 0x16000000, k78, k69, k84, k69, k84, k92, k69, k92, k69, k69, 0x100544000300402a100011000440100404010a9a2, k173 + 0x8008080201000040001000, 0x100544000500402a100021000840100404010a9a2, k147, 0x1005040009004028100041001040100404010a9a2, k148, 0x1005040011004028100081002040100404010a9a2, k273 + 0xf0001c0000f0803c1f0fffe40001000, k369 - 0x3528000000000350b85fff8ddb47924dff42283c48619d0e5f63c3588600, k273 + 0x20f0001c0001f0807c1f0fffe40001000, k369 - 0x3528000000000351ab5fffca9b478ab5ff51583c4861bb6f5263c3954600, 0x1002040081004010100401010040100404010e9a2, k173 + 0x8008200201000040001000, k279 + 0xff3fdfe0000fdf83f7ff8ffdfbfffef80, k252 - 0x1d7fe0000000ef803bdffffdfffffdf80, k252 - 0x1b7fe0000000df8037dffffdfffffdf80, k147, k231 + 0x8000200c00030001000, k148, k240 + 0x8000200800020001000, k157 + 0x8000201000040001000, k359 - 0x3528000000000350b85fff8ddb47924dff6fb83c4861f8313863c40ec600, k359 - 0x3528000000000351ab5fffca9b478ab5ff6fb83c4861f8313863c40ec600], [k35, k307 + 0x797f0d1e5ffe219800000b638682d90f303cc07980001e5fff868000904800, k35, k9, k26, k125 - 0x1fffff800000000000, k26, k37, k59, k26, k59, k125 + 0x800000000000, 0x1e601e67984459e601e600081180025f800088b03cc03ccf303cc3cc079807981e61e61ee92983d1d26c4, k475 + 0xe3d00038f3ffe937ffff8e17ffe38600b274000000000, k491 + 0xb6400000000001e600000000079800000000004befffe9380000000000000000, k35, k460 + 0x88b0086ca0111586835280000f287721c15b7f3c47730779a75b7cc1e61c822fe011126ff, k35, k9, k26, k114 + 0x200007ffffffdfffffffffe0000000, k26, k37, k59, k26, k59, k239, 0x1e601e67984459e601e6000811800811800102303cc03ccf303cc3cc079803cc1e63cc1ee92983d1d26c4, k476 + 0xd4a0003527ffe937ffff95afffe56c00b274000000000, k491 + 0x7980000000000798000000000000000000000000000000000000, k410 + 0x79800016c80005b20000798f300b67cc02da6c803cc1e60000798003cfcbffe93800, k250 - 0x1fdffffe7ffffffffffffd7fffe0000000, k116 + 0x80001ffffff0007bff0000000000000, 0x10015400040840201000210008402a040a810aba2, k11, k121 + 0x200000000000000000, k121, k154 + 0x8000200001008040200000000001000, k11, k158 + 0x8000200002000080000000000000000, k167 + 0x8008200200000000001000, k444 + 0xf2c34d4a00035280006a501e23400788d00000000006a50001a940079f9800000000, k153, k112, k142 + 0x300000000002080081feffffc0001000, k0, k30, k30, k0, k40, k0, k40, k197, k21, k126 + 0x20000800008040200000000005000, k21, k11, 0x20242044109e0, k126 + 0x200008000081c0200000000005000, 0x20242044109e0, k11, 0x1e601e67983cc1e600f30f31e603cc7980f30f301e60f307983cc0f307987980799e601ee8b003e103b04, k195 + 0x8000200000008000200000000001000], [k218 + 0x40000000, k276 + 0x7e00077fffffffffffa000000000000, k215 + 0x2000000400ff003fc200f0007c000000, k175 + 0x400010000400201000080000000, k233 + 0xfc003f0001c00070000000, 0x20b52024209e0, k96, 0x20b52024209e0, k69, 0x20e62044209e0, k69, 0x20e62044209e0, k121 + 0x2000080000000, k92, k69, k92, k69, k69, k246 + 0xf8003e0001c00070000000, k55, k55, k2, k29, k320 + 0x1e60000797fffffffffffffffff0d000007980001e600003cc000000000, k29, k2, k40, k2, k40, k262 + 0x40000000, k197 + 0x2000080000000, k255 + 0x200f0007c000000000200000040000000, k78, k91 + 0x16000000, k78, k69, k84, k69, k84, k92, k69, k92, k69, k69, k276 + 0x7e001f7fffffffffffa000000000000], [k338 + 0x1e60000797fc34f301e600007980001e6000000000000000007980000000000, k410 + 0xf3000016c80005b200007980000b67cc02d8a4e03cc5b200016c8003cbffffe93800, k383 + 0x3cb0d00001e62baa00071d8d02e7f3314a63cc4eae938a4bfff95b6a4e472fa74342ea6db9f, k411, k446 - 0xb640002d900003cc000000000000000000000007980001e6000000000000000, k411, k410 - 0x75b3ffe937fffa4dffff868eb6749fad9d2771e7c33ffffffffffffc34000016c800, k410 - 0x6a4fffe937fffa4dffff868d49f49f527d276a4fc33e19ffff867ffc34000016c800, k529 + 0x100000000400000001000e0006fc00000fc6000001ed0001e03bfffffff8803efff0f07ffffe200dbfffe401fbf0004003fc01000707001ffec1c003e0203205e28ff, k544 + 0xff0000107f800003fff0000000be01dfd00000eff7f4001dfcfe017fc01f7f802000ffdf4ff07ff7e1fc0ffff840020000ffbfe0007ff00007dfffff01fe000020420ff6eff, k383 + 0x6a500016ddd502dc8f32b60f2d26e937a4d95b35282dac79ae618f46a535280, k407 + 0xd4a00035280006a4ffffffffffffffe1a3cc000000000000007970d00000000, k411 + 0x2d900003cc00000000000000000000000000000000000000000000000, k325, k446, k324, k433 - 0x75b3f1497ffc525fff8e17ff8865ffe21981de67fffe2197ff8865f8687980000000, k451, k450, k325 + 0xf3000000000000000000000000000000, k326 - 0x1e600007980000f2ffff867fffe1a01e5c33ffffffffffffff8680000000000, k411, k448, k319, k318 + 0x3cc0016c800000000000000798b641e6000079800000005b2000000f30000b65440, k330, k466 + 0xe3d075b4001d6d00038f401e23400788d001e41a00071e8001c7a000000000000000], [], [], [], []]⟩
private def g1111 : PLift (Goal 1 1 1 1) := ⟨solve1 [[k221, k272 + 0x8000000000000, k226 + 0xfe003f7fffeffffc000000000000000, k221, k232 + 0xfe003f7fffcffff4000000008000000, k279 - 0x1000040077ffe80000000, k249 + 0xfffdfffffffef7ffbfffbfdfffffef80, k17, k94, k17, k17, k27, 0x20a52024509e0, k27, k4, k44, k4, k44, k66, k66, k263 + 0x200000000000000, k209 + 0x8000200000000001000, k272, k75, k93, k75, k81, 0x20a52024409e0, k81, k66, k88, k66, k88, k66, k66, 0x100544000201400050001100044100042a010a9a2, k419 - 0x38f400000000038c489ff4a31c206d7d7f45f3ffc432f0c57fcffc20e5a00, 0x100544000402400090001100044100042a010a9a2, k417 + 0x7980000000f307980001e60000797ffff0d0000798000, 0x1005040008044001100011000441000428010a9a2, 0x1005040010084020100011000441000428010a9a2, 0x1005040010084002100011000441000428010a9a2, k116, k273 + 0x8000200000000001000, k116, k273 + 0x201000040000008000200000000001000, 0x1002040080404010100011000441000410010e9a2, k170 + 0x108004210000000001000, k279 + 0xffffdfffffffef7ffbffbffe17fffef80, k153 + 0x100004000000000010000000000000, k419 - 0x38f400000000038cfedff4a31d8cf8e17f47d9ffc4ac70c5709ffc2c49a00, k417, k211 + 0x6032000c800007c0420ff00000005000, k211 + 0xe07201fc800007c0420ff00000005000, k211 + 0xe072001c800007c0420ff00000005000, k116, k252 - 0x6fe0000000ef803bdf0ffdfffffdf80, k116, k265 - 0x1f003fbff07fffa0000000], [k433 + 0x7987978681e5e1a0797868001c7a00071e7e38600000000000000000000000000000, k527, k444 + 0xf2cad61a01e586807970cffffffffffffffe385fffff2b5fffcad7fff95b00000000, k341, k19 - 0x70000, k45, k19 - 0x70000, k45, k32, k67, k32, k6, k45, k6, k45, k67, k67, k342, k19 - 0x70000, k45, k19 - 0x70000, k45, k32, k67, k32, k6, k45, k6, k45, k67, k67, k423 + 0xf2fffc70bfff186497a24d16c7f0d88735ffaf3d06a88f5e23aa48e5531c9bd8b5e219b61ac6ff, k120, k523 + 0x1fffffff8c00001c0000000700000000c000000010000000000000000000000000000000000000000000000000000000000000000000000033c000000, k112, k32, k309, k32, k5, k5, k317, k211 + 0x33000000008197ffcc02006fe660003f80, k120 + 0x8000000000000, 0x1e61e5f868000d4a00cfe1204600020460010233cbe293029c4f316c87a72f86f980f30798904bd905804, k112, k308, k5, k261 + 0x8fffcc0207000600000000, k5, k317, k413 + 0x7983cc3cbf8687890d3796527de58eed79d4eb127d59ab69527d26e5360, k426 - 0xf2fe1a3d379a07b5e76e42e63bc9f1df78aee2ad43b7d6b2e35ad87983cc00, k491 + 0x2d9000797fffe2197ffffffffe1a00007980000000000, 0x10020c0002014000500011008040400410010e9a2, k47, 0x1002140004024000900021008040400410010eba2, k58 + 0x10000, 0x3b9acd60447fe6b2f73597b9aca00000ee6b2800003b9aca1dcd800223c39aca000001dcd65ee6b639aca3b9ad173597b9aca773600f6f94f73594000003b9acbdcd6c735a2e6b28ee6b2f73594ee729b59400ee6d04d650077acc99400ee729b59401dcddc359401dd196d7f57e88, k58 + 0x10000, k7, k47, k7, k47, k47, k58 + 0x10000, k308 + 0x3cc0000f300001e60000000000, k58 + 0x10000, k7, k47, k7, k47], [k220 + 0x4200000000000000, k279, k215 + 0x2ff003fc000000004200000004000000, k209 + 0x1080041f0000008001000, k232 + 0xfe003f7fffdffff8000000008000000, k249 + 0x1e0000000, k249, k207 + 0x1000081ffc003f0000000, k263 + 0x4200000000000000, k35, k94, k35, k237 - 0xbffdffff8005f83f7dffffffffffb000, k57 - 0x6000000, 0x20e52024709e0, k57 - 0x6000000, k4, k87 + 0x40000, k4, k87 + 0x40000, k66, k66, k255 + 0x20ff003fbff00ffc08200000040000000, k549, k199 + 0x600dff880000f8007fffffe3ffffef80, k222 + 0x40220008800007c082000003f8005000, k407 + 0x1a94d4a000352803cb0cffffffffffffffe1a3cc00000001e586807970d00000000, k215 + 0x1a030001c000000004200000404000000, k118, k257 + 0x400000000, k118, k264 - 0xf00477dff3ffba0000000, k75, k93, k75, k81, 0x20a52024409e0, k81, k66, k88, k66, k88, k66, k66, k279 + 0x180000000], [k221, k226 + 0xfe003f8000000000000000000000000, k208 - 0x400010000000, k208, k208 + 0x10000000, k17, k119, k17, k0, k27 - 0x2000000, k121, k27 - 0x2000000, k0, k46, k0, k46, k51, k274 + 0x8000000002000080001000040000000, k51, k2, k29, k29, k2, k46, k2, k46, k37, k37, k0, k30, k121, k30, k0, k0, k171, k51, k51, k2, k29, k121 + 0x2000080000000, k29, k2, k46, k2, k46, k413 + 0x3cc1e5f867ff10d3796434de590d379d4eb127d59ab69527d26e5360, k439, k435], [k232 + 0xfe003f800000000000fc003f8000000], [k341 + 0xd4a0007980001e600007980000000000], [k249 + 0x60001800f8003e0000000], [k17, 0x10018c006201200050031080c440c8020c410f922, k17, k17, k36, k36, k17, k54, k37, k54, k395 - 0x797fffe56be1a07911e41e586801df53c35cbe21a6b608df85ae15a03bccf867c2b57ae1, k153 + 0x100003ffff00000010000000000000, 0x206320c4089e0, 0x206320c4089e0, k119, k45, k47, k45, k119, k119 + 0x8000000000000, k47, k426 - 0x4bf00016c8d465262d793f9db1f298197ca624c6d1a497ff868000, k47, k440, k17, k306, k17, k17, k36, k305, k36, k17, k54, k37, k54, k142 + 0x302000080000080081ff0003c0001000, k17, k17, k0, k1, k1, k0, k2, k0, k2, k427, k428, k31, k123, k31, k3, k48, k3, k48], [k19, k272 - 0x37ffff0fffc3ff1fffc80000000, k19, k255 - 0x1f00dffc400eff83bfdf0ffdc3fffdf80, k33, k68, k33, k8, k48, k8, k48, k68, k68], [k237 - 0xe00e00037ffff83dfdf07ffc1fffb000, k552 - 0x5fffff807000000f0dffff103fffffd000007ff1fffffe1dbfffffe01003fff80fffff8601ffffc01c40000000f8004000fe0000001f80001bffe0000000020000, 0x1e61e23b980001e612fcf11be607981e601e6f33c468f31e600f300007a711a079f9800799e603d433844, k552 + 0x7b7ffffff00e0000f0000000efffff801e000001be4000000ff000000ff0000071fe00003ddbbfffffff0fffffff0fffffffe1ffffe40040000000000000, k575 + 0x737be76000764728d800059682f0000764728d8000737be72be00299400cce4166000764e9c313ffffffffffffff190831134a0bab8ce17d05df97b891d93ffffffff79e3c866b27fffffe232c040bdc6edb1a090891ca4c5a0f7239648d64111da439efabef79a5dbf00, k426, 0x1e61c3db980001e61c3d8825e607981e63ea6f33c468f3e1ea0f300007987980799e600799e603d433844, 0x1e61e23b980001e60f30f11be600001e601e6f33c468f31e600f300007a711a079f98007980003d433844, k419, k426 + 0x3ada001611c000001de680075b7342eb76b6f98000, 0x1e610d9b980001e60f3086cbe600001e67b66f33c468f397e00f3000079bcc0079bcc007b66003d433844, k440 + 0x5b200016c8b640002d8f8e1db1e385fff8e18077a9301de6800000, k237 - 0xbffdffff7ffff83dfdf07ffc1fffb000, 0x80002108200018421800061086000000010000880000002800000009000108402000001000800004008004210010030842020000008008000020080000080100000200204210a6426, k552 + 0xee6e00007b837ffff000dfffffffffffffffff800000003ddc00000000f0000000f00000f77500003ddd7fffffff0fffffff0fffffffe1ffffe40040000000000000, k0, k1, k1, k0, k2, k0, k2, k429, k430, k58 + 0x50000, k123, k58 + 0x50000, k3, k3, k171 + 0x10000400000000], [k19, 0x20632084089e0, k95, 0x20632084089e0, k315, k45, k47, k45, k95, k95 - 0x40000, k95, k95 - 0x40000, k47, k47, k19, 0x2052a084089e0, k525 + 0x2000000003fffffffe980000000400000001000000001fffffffec000000000000000000000003ffffffff18000000000000000, 0x2052a084089e0, k46, k45, k45, k46, k46, 0x1e610d9b980001e60f6d46cbe600001e67b66f301e60f301e60f30f307a711a07bdf8007980003d433844, k46, k33, k68, k33, k8, k48, k8, k48, k68, k68], [k346, k343 + 0x1e41a0079068000000044d1800f2e1a00790680000000, k407 + 0xf300000f2e7cb7ffa4dffff867fffc289bff0d00003cbfffe9324e0000000000004902c0, k318 + 0xf309048001e6000079800000b64000001e60000000005b1fffff95b0000b65440, k433 + 0x3cbff87822fe938000000000000001c6e9c071e8001e6000035224e3ada00071e7f49abc0, k347, k346 + 0x779a001de6800779a001de6800779a001de680000000, k346 + 0xf11a003c46800f11a001de6801e41a003c4680000000, k433 - 0x788cf8e17ffe385ff86f97ffe385fff8e18000000000000000000000000000000000, k328 + 0x71e80000000000f2fffffffff869e5fe1a797f868f300000000, k322, k458 - 0x797c70bfff1c2fff8a4bfff1c2fffc70bfe1af30000000000000007943400000000, k466 + 0x75b4001d6d00075b4001a940006a5001e41a00007980001e5ff86f9800000000, k426 + 0xf300001e600000003cc00007980000000000000f20d00000000000, k323, k426 + 0xf300001e60003ada3cd611c798001de680075b7333bb76b6f98000, k440 + 0xd4a0003529a940006a4f8e2549e385fff8e18077b8601de6800000, k343 + 0x2d916c80005b200007980000000000000000000000000000000000000000000000, k525 - 0xfff3fffbffffffff000003ffe000017ffbfffffffffffffffffffffbfffffffe17fffffffffffffffffffffffc00000000e8000000000000000, k407, k326, k444, k383 + 0x3cb0d00001e60d49ffff858d000ef33868e3ce164eb1e6800016c86a55a26f2fa942ea6db9f, k445, k407 + 0x1de6800779a000000000779a001de68003bcd00000000, k327, k343, k407 + 0xf300000000000000000000000000000000000000000000000, k320, k321, k441, k321 + 0xf300003cc00016c800000000, k320 + 0x7980001e600003cc000000000, k429 + 0xf300001e600000003cc0079f97fe19ffff867fffe1a00000000000, k441 + 0x779a001de68000003bcd000ef3a86bde85e7730000, k328, k466 + 0x75b4001d6d00038f4001a940006a5001e41a007906801e41a000000000000000], [], [], [], []]⟩
private def g1112 : PLift (Goal 1 1 1 2) := ⟨solve1 [[k218 - 0xf0003c000000, k266 + 0x8000000000000, k226 - 0x100003ff01ffc08000000000000000, k216, k199 + 0xfff84000000080000000000000000, k226 - 0x100004000000000000200000000000, k191 + 0xe0003fffff7dfffff7fdfdfffef80, k232 - 0x100003fffffffffffffffff8000000, k199 + 0xfff84000000200000000000000000, k242, k216, k255 - 0xf0003bfe00f00000000000, k242, k266 - 0xe00037fffff00000000000, k199 + 0xfff84000000400000000000000000, k276 - 0x1000040080001ffff7fffe80000000, k232 - 0x100003ff03ffc0fffffffff8000000, k276 - 0x100003fffffffffff7fffe80000000, k242 + 0xfffe000000f7f83dffffbfdfffffef80, k215 - 0x1ffdffffff00f7c03df00fdfffffef80, k255 + 0x200000000000000, k199 + 0xfff84010000400000800000000000, k266, k276 + 0xfffedfffbfffff7fffffbffe17fffef80], [k250, k246 + 0x6000000005ffffcffff4000000, k251 + 0xffffc000000, k250, 0x1000640200084008100041001040010400410ada2, 0x1005440200084008100a81020040010400410a9a2, k246 + 0x5fffffffffffffcffff4000000, k246 + 0x5ffff7ffffffffcffff4000000, 0x1000c40200084008100101004040010400410b9a2, 0x1005440200084008100a0102a040010400410a9a2, 0x1001440200084008100201008040010400410a9a2, k246 + 0x600000003dffffcffff4000000, 0x1004440200084008100801020040010400410a9a2, 0x1e61e23b9800f4e60f30f11be607981e601e6f31e600f379800f4e6007a711a079f9800799e603d433844, k250 + 0x100004000000, k246 + 0x6000000005ffffdffff8000000, k251 + 0x200000000000, k251 + 0x200000000000, 0x1000640200084008100041001040020400810ada2, 0x1005440200084008100a81020040020400810a9a2, k246 + 0x5fffffffffffffdffff8000000, k246 + 0x5ffff7ffffffffdffff8000000, 0x1000c40200084008100101004040020400810b9a2, 0x1005440200084008100a0102a040020400810a9a2, 0x1001440200084008100201008040020400810a9a2, k246 + 0x600000003dffffdffff8000000, 0x1004440200084008100801020040020400810a9a2, k250, k200, k251, k199, k267 + 0x30000bfffbffe10000000, k199 + 0x200000000000000000, k267 + 0x70001bffffffe20000000, k199, k524 + 0xffffffff7fffffff040005fff8000017fe000001ff80c0010000000020000c0003fe00ff7fffffffe0000003f80000000018000000318000800, k199 + 0x400000000000000000, k271, k267, k200 + 0x8000200000000, k267 + 0x100004000000000000000, k199 + 0x200000000200000000, k199 + 0x200000000, k200 + 0xffffc0008000200000000, k199 + 0x8000000000000200000000, k202 + 0x8000200000000, k199 + 0x8000200000000200000000, k271 + 0x400010000000, k200 + 0xfff84000000000000000, k200, k199 + 0x200008000000000000000, k199, k555 + 0x6000000000000000000000013fff80000000200010000ffffe0002004f8005c01300080804e0025c003e0077000f8028000f1009f000e4025c003e009f005013000, k544 + 0xff000010bf8000002ff00000fffe01dfd00000eff7f40e5dfcfe0017c01f7f802000ffdf4ff07ff7e1fc0ffff84001ffff1fbfdfff8fefffffe1ffff0396000020420ff6eff, k199, k455, k202, k201 + 0xe008380207ffff80001000, k455 + 0x1d6d06ac1e81ab1e686a53524433d490a2a5244311a000, k201 + 0xe008380208000180001000], [k215 + 0x400ff003fc200000000000000, k276, k215 + 0x2000000400ff003fc200000004000000, k215 + 0x4000000000200000000000000, k204 + 0x78000000000000000, k203 + 0x207fc8200000008001000, k191 + 0xe0007fffff7dfffff7fdfdfffef80, k232 + 0x8000000, k204 + 0x1f8000000000000000, k245, k204, k226 + 0xe00038000000038000000, k245, k226 + 0x1e00078000000078000000, k204 + 0x3f8000000000000000, k232 + 0xfc003f0000000008000000, k238 + 0x37fff000007ff8f7c03fffffe300002f80, k276 - 0x800037fffffffe80000000, k243 + 0x1e0000000, k266 + 0x100003ff03ffc10000000180000000, k204 + 0x1f8000000200000000, k253 + 0x39f80dffc7fff3fffe01ffffe33fffff80, k310 + 0x79800000000000000000000000000000000000000000000000000000000000000000, k273 + 0x35ff0dffc8000f0003c1f7ffe0ffffff80, 0x1005040200024000900081028040a00420010a9a2, k276 - 0xe00037fffffffe80000000, k199 + 0x18000dff88003ff81fffffffe6ffffef80, k243 + 0xfe003f8000000000000000, k226 - 0x100004000000000000000, k523 + 0x200000ff8000001c0000000700000000c000000010000000000000000000000000000000000000000000000000000000000000000000000033c000000, k199 + 0x600dff880000f8007fffffe00bffef80, k204 - 0x7ffffffff8000000, k232, k338 + 0x1e60000797fc34f3000000000000000f300000000001e60000001e600000000, k244, k204 + 0x8000000, k226 + 0xe00038000000000000000, k244, k215 + 0x40000004000f0007c200000008000000, k255 + 0x4000000000200000000000000, k243 + 0xfe003f8000000000000000, k255 + 0x200000004000000000200000040000000, k191 + 0xe000800fff81fffff7fe3dfffef80, k276 + 0x180000000], [k344 - 0x71e8001c79fc33fffe1a1e5f868797e1a1e6000000000000000000000000000, k408 - 0xd4a0003527fc33fffe1a797f869e5fe1a3cc07961a01e586807970d00000000, k216, k188, k187 + 0x8000200007fffbffff8000000, k177, k233, k190, k247, k177, k259, k186, k202 + 0x80000000, k192, k232 - 0x10000400030000bffffffff8000000, k269, k232 - 0x200007ffffffff8000000, k178, k233, k246, k178, k258, k187, k269, 0x8000042020001000080000800200012000800004000000280008002040000008200000020040000020800000200400000202000010000404000008000100004021000020109096126, k552, k520, k455 - 0x7983cc3cbf868788cff0cffffc33ffff0cf82b3ffe2a27bf3cc00003960, k242 + 0xfffdfffffff8f7fe3fffbfdfffffef80, k270, k243, k179, k233 + 0x400010000000, k191, k247, k179, k258 + 0x10000000, k186 + 0x800020000000, k270, k193, k216, k188, k187 + 0x8000200007fffbffff0000000, k177, k233, k247, k177, k259, k186, k202, k255 - 0xff003fbe00000000000000, k255 + 0x200007ff00ffc08200000000000000, k180, k233 + 0xc00030000000, k191 + 0x800020000000, k246 + 0xc00030000000, k180, k259, k187 + 0xc00030000000, k269 + 0xc00030000000, k193 + 0x800020000000, k199 + 0xfff84000100004000800000000000, k188, k243, k186, k234, k190, k248, k186, k186, k192, k340, k521, k255 - 0x1f00fffc400f0003bfdfffffc40000000, k456 + 0x3cbf997833e93768195ad27ee485b7b1c62d77a15996b0ded4dc39976b0de963ac0, 0x1e6109cf9800f4e60f3084e5e61e601e601e6f301e60f301e60f30f307a04e4079879808118003d433844, k460 + 0x3cc012fb8683cc3cc00007a721c11dd00846800f1211ab128c8931e9527d26e5e40], [k219 + 0xff003fc000000, k266 + 0x30000bffffffc8000e000380000000, k227 + 0xfe003f8000000, k219, k555 + 0x7fff00009fffc0002000100001fffc000200007fffbfff3ffffffff3fffc0001ffff0000000000000fffffffffffec00000000000000000, k227, k205 - 0x100000003ffe10000020000000, k205 - 0x100000003ffe0fc00010000000, k205 - 0x100000003ffe0fc00000000000, k205 - 0x100000003ffe10000010000000, k233 + 0xc00030000000, k234, k234 + 0x70000000, k235, k276 + 0x200007ff7fffe00008000380000000, k246 + 0xffbdffeffffbf800000fbfe3efffef80, k235, k256 - 0xffffffffffdf03ffc10000000, k205 + 0x1fff0002007c002000023e0001080, k266 + 0x30000bff1fffc8000e000380000000, k277 + 0xfffbdffefffc0001c020effe1ffffff80], [k345, k544 + 0xff0000103f8000040ff0000103fe01dfc400006ff7f4079dfcfe01e7c01f7f8010003fdf43f07ff7e0fc1000164001ffff003fd3ff800fffffe007fefffe020020420fb6eff, k526, k544 + 0xff0000107f800003fff00000fffe01dfd00000eff7f405fdfcfe017fc01f7f802000ffdf4ff07ff7e1fc1000100001ffff01bfdfff80efffffe01ffefffe040020420ff6eff, k456 + 0x3cc003c833fffffffc33fffff0ce19f49bc33fffdfbae3deb6f5b993ae3de963ac0, k525, k408, k344, k455 + 0x6a56a53529a94352ea410cb2ae772cad0a4b2b5957432e928a268ddc311a000, k409, k338, k339, k338 + 0xf300003cc000079800000000, k338, k338 + 0xf300003cc0000f3000001e600007980001e6000000000, k338 + 0x7980001e600003cc000000000, k458 + 0xe3d038f4000e3d003c8340000000000000000000007943401e50d000000000000000, k338 + 0xf300007980001e600007980000000000, k466 + 0xe3d075b4001d6d003c8340000000000000000000007906801e41a000000000000000, k338 + 0x7980001e600007980000000000], [k219 + 0x1000000000000ff003fc000000, k242 + 0x7002e001bfffff80bffff8fdfe3ffef80, k278 + 0x6000000000000, k246 + 0x5ffffdffff8000000, k206, k266 + 0x70001bff1fffc7fffe3fff90000000, k206 + 0x8000200000000, k264 - 0xc000600000003bfe00000000000000, k266 + 0x70001bff1fffc7fffe7fffa0000000, k273 + 0x33ff3dffe0007f002bc1f0ffde3fffff80, k278 + 0x180000000, k278, k199 + 0x6003dff9ffffff84c0003ffe1ffffef80, k215 + 0x2030001c00000000420ff003fc000000, k219 + 0x10000000000000000000000000, k524 + 0x20000010000003f9000000f04000001f80000003dffffffff81c0200000000004000c0200fe00ff8000000fe0000003fc0000000018000000318020800, k215 + 0x4030001c000000008200000004000000, k205 - 0x3ffe10000020000000, k205 - 0x3ffe0fc00010000000, k205 - 0x3ffe0fc00000000000, k205 - 0x3ffe0ffffff0000000, k246 + 0xffbdfffffffff8000000bfe02fffef80, k248, k248 + 0x60000000, k232 + 0x60001800000000000fc003f8000000, k206 + 0x180010000400000000, k246 + 0xfc003f0000000, k206 - 0x5ffeffffc00000000, k256 + 0x20fc003f0000000, k264 - 0xc0005ffffffffbfdf03ffc20000000, k255 + 0x20030001bff0fffc8020f0003c0000000, k205 + 0x2000003e0000000, k278 + 0x18000e000380000000], [k216, k267 + 0x97ffe80000000, k215 + 0x100004000000000200000004000000, k216, k219 + 0x30000c000000, k215 + 0x70001c00000000020030001c000000, k175 + 0x100004200000000000000, k257 - 0x4000000000000000, k188 + 0xfff84000000000000000, k267 + 0x17ffe80000000, k246 + 0xfffdfffffffff80bffffcfdff3ffef80, k246 + 0x5ffffdffff8000000, k188, k175 + 0x20000c0200400010000000, k189, k175 + 0x10000c0200400020000000, k175 + 0xc0200000000000000, k188, k189, k215 + 0x4200000000000000, k525 - 0x7ffffffffffbfffffffeffffffffe0000017fbfffffffffffffffffffffc00000000e8000000000000000, k226, k194 + 0x8000000, k227 + 0x200008000000, k226 + 0x6000180000000000006001f8000000, k226 + 0x600018000000000000600018000000, k175 + 0x100008200000000000000, k257, k194, k267 + 0x1000040017ffe80000000, k194 + 0x400000000, k216, k455 + 0x6a52d916c8b6471ead810cb2ae772cad0a4b2b5957432e928a268ddc311a000, k226, k177, k178, k179, k177, k180, k186, k180 + 0x40000000, k235, k246 + 0xfc003f0000000, k178 + 0xfc003f0000000, k175 + 0x1000040210000400000000, k187 + 0xfc003f0000000, k175 + 0x1000080210000400000000], [k262 + 0xf0003c0000000], [k198 + 0xf0003c0000000], [k255 + 0x200f0007c00000000020f0003c0000000], [], [], [], [], []]⟩
private def g1113 : PLift (Goal 1 1 1 3) := ⟨solve0 []⟩

end OMA.BB4HoleS3

open Turing Turing.BusyBeaver in
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro a b c q u v N h107
  have h11 : N 3 1 = none := rfl
  have hAlive : ∀ r s, ¬ (r = 3 ∧ s = 1) →
      ∃ r' w d, N r s = some (some r', Stmt.write w d) := by
    intro r s hne
    fin_cases s
    · cases hs : (v r).2 with
      | write w d => exact ⟨(v r).1, w, d, by simp [N, hs]⟩
    · have hr : r ≠ 3 := fun h => hne ⟨h, rfl⟩
      cases hs : (u r).2 with
      | write w d => exact ⟨(u r).1, w, d, by simp [N, hr, hs]⟩
  have hm : OMA.BB4HoleS3.Matches N (OMA.BB4HoleS3.baseTable a b c q) := by
    intro r s m hget
    fin_cases a <;> fin_cases r <;> fin_cases s <;>
      simp [OMA.BB4HoleS3.baseTable, OMA.BB4HoleS3.Table.get] at hget <;> subst hget <;> rfl
  have hgoal : OMA.BB4HoleS3.Goal a b c q := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases q
    exacts [OMA.BB4HoleS3.g0000.1, OMA.BB4HoleS3.g0001.1, OMA.BB4HoleS3.g0002.1, OMA.BB4HoleS3.g0003.1, OMA.BB4HoleS3.g0010.1, OMA.BB4HoleS3.g0011.1, OMA.BB4HoleS3.g0012.1, OMA.BB4HoleS3.g0013.1, OMA.BB4HoleS3.g0100.1, OMA.BB4HoleS3.g0101.1, OMA.BB4HoleS3.g0102.1, OMA.BB4HoleS3.g0103.1, OMA.BB4HoleS3.g0110.1, OMA.BB4HoleS3.g0111.1, OMA.BB4HoleS3.g0112.1, OMA.BB4HoleS3.g0113.1, OMA.BB4HoleS3.g1000.1, OMA.BB4HoleS3.g1001.1, OMA.BB4HoleS3.g1002.1, OMA.BB4HoleS3.g1003.1, OMA.BB4HoleS3.g1010.1, OMA.BB4HoleS3.g1011.1, OMA.BB4HoleS3.g1012.1, OMA.BB4HoleS3.g1013.1, OMA.BB4HoleS3.g1100.1, OMA.BB4HoleS3.g1101.1, OMA.BB4HoleS3.g1102.1, OMA.BB4HoleS3.g1103.1, OMA.BB4HoleS3.g1110.1, OMA.BB4HoleS3.g1111.1, OMA.BB4HoleS3.g1112.1, OMA.BB4HoleS3.g1113.1]
  exact hgoal N h11 hAlive h107 hm
