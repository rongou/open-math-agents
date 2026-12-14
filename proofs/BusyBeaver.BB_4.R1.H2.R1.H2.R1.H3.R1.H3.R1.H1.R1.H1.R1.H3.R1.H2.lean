import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1

/-!
FAR nonhalting certificates for write-1 transition at state 1 blank, hole at (2, 1).
Every machine in this branch either halts at the missing (1, 1) entry within
107 steps or hits a leaf certified by a finite automaton invariant.
-/

namespace OMA.BB4HoleS2A1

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

def baseTable (b c : Symbol) (q : State) : Table :=
  ⟨some ⟨1, 1, false⟩, none,
   some ⟨2, 1, false⟩, none,
   some ⟨3, b, false⟩, none,
   some ⟨q, c, true⟩, none⟩

theorem branch_one_sound {tb : Table} {q1 : State} {a1 : Symbol} {rem1 : ℕ} {cur1 : Position} {step1 : ℕ}
    (hsl : stepLoop tb 107 startPos 0 = .missing q1 a1 rem1 cur1 step1)
    (hbranches : ∀ m ∈ moves16, ∀ (N : Machine4),
      N 2 1 = none →
      (∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d)) →
      (∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩) →
      Matches N (tb.set q1 a1 m) →
      step1 + rem1 = 107 →
      N.multiStep (Machine.init []) step1 = some cur1.view →
      CertProp N)
    (N : Machine4)
    (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N tb) : CertProp N := by
  have hstep := stepLoop_sound hm h11 h107 (rem := 107) (cur := startPos) (step := 0) (Nat.zero_add 107) rfl
  rw [hsl] at hstep
  obtain ⟨_, _, _, hne, hsum1, hrun1⟩ := hstep
  obtain ⟨q', w, d, hNqa⟩ := hAlive q1 a1 hne
  let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
  have hm_cmd : N q1 a1 = m.command := by cases d <;> simpa [m, Move.command] using hNqa
  exact hbranches m (mem_moves16 m) N h11 hAlive h107 (matches_set hm hm_cmd) hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_0_0_0 : checkTree 4 (baseTable 0 0 0) 107 startPos 0 [0x100804004100204008100104004100044001069a2] = some [] := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem tv_0_0_1 : checkTree 4 (baseTable 0 0 1) 107 startPos 0 [0x100804008100204008100104004100044001069a2] = some [] := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem tv_0_0_2 : checkTree 4 (baseTable 0 0 2) 107 startPos 0 [0x100804000100204008100104004100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_0 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨0, 0, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [51136422218208] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_1 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨0, 0, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [224859258915296, 431567445297632, 224859258915296, 224858755598816, 0x200800100204008000100804000040001069a2, 224858755598816, 150091931322848, 150091998497248, 0x200800100204008000101004000040001069a2, 150091998497248, 0x811800204600020467985b38ae00025f8079ad9e3d44583cc03cc000f3222d6c87980f30f307987945, 0x811800204600020467985b311600025f80799e688b44583cc0001e60f3222cf307981e60f307987945, 0x811800204600020467985b311600025f8079ad988b3cc12fc03cc000f3222cf307980f30f307987945, 0x811800204600020467985b311600025f80798f30f3408c3cc03cc000f3222cf307980f30f307987945, 0x7981e60007980799e601e67980798f300f33cc03cc798079800007980001e9cc003d1d3b04, 150092468259296, 0x2400048100c64008100814000208840100805e3, 150092468259296, 431567445035488, 0x2400048100d84008100814000220900402051e3, 431567445035488, 0x408c0010230002046798408de60445f980799e60f307983cc97e0000fa9bcc01e702303cc1e688e8c5, 431567445166560, 431567445166560, 431567445166560, 0x2400048100c04008100814000280c02010081e3] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_2 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨0, 1, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [51136422218208] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_3 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨0, 1, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [0x1e626fa300b6604693aa2981e61e601e67980799e6003d39803cde60079801e61e601e7e60079bdd36d84, 0x1e6455a302233b66118ff981e61e601e67980799e60079f9803cde60079800f33cc0799e600f33dd377a4, 51135918410208, 0x100204008000100804000040001069a2, 51135918410208, 558349945312, 84121300830688, 282033595353568, 84121300830688, 282033595353568, 558349945312, 282033595353568, 558349945312, 51135918442976, 150092065606112, 51135918442976, 558350010848, 84121300830688, 282033595156960, 84121300830688, 150092065606112, 0x44580011160003ea67981e61e60f3079807981e6f31ed9bcc00798025f862b92fcf3079825f92ff145, 150092065606112, 282033595156960, 558350010848, 282033595156960, 558350010848, 51135918705120, 431567310948832, 51135918705120, 558350207456, 0x80004180200600600001809800006126008000040020000200080000800200001000000802000004008000010010000020020003000020008000080190000100600000201310e6ca6, 282033595353568, 150092065802720, 150092065802720, 282033595353568, 558350207456, 282033595353568, 558350207456, 51135918442976, 150092065606112, 51135918442976, 558350010848, 84121300830688, 282033595156960, 84121300830688, 150092065606112, 150092065606112, 282033595156960, 558350010848, 282033595156960, 558350010848, 0x408c0011160003ea67980f31e617bb7980799e60f325f83cc97e0001e9d008c1e702301e63cd8b0de5, 0x81180011160003ea67985efd160000798079af7e9a6cc03cc0000001ed9c09b3f300003cc1e60f6b65, 0x408c001f530003ea679803cde61468f980798004bf00012fcf301e61e9cc3cc1e709c83cc3cc1e8ea5, 0x7d4c001f530003ea679803cde613ef79807980088b000222cf303cc1ed983cc1e702303cc3cc1e98c5, 0x81180011160003ea67985efd160000798079af7e9a6cc03cc0000001ed9c09b3f300003cc1e60f6b65, 0x3ea60011160003ea67980799e60008118079800f30798f6cc000f301e9cfcc00f30079bcc204708a45, 0xc00040003000000002000000004000000080002000200004000800008002000010004000020008000080010000100020000200c0000020300000080a00000100400000202210ff4a6, 0x408c001f530003ea6798001116137bab80798798f301e642816cc001e9cc00f4e6faf35cc3cc1f0825, 0x7d4c001f530003ea679800111613f34580798f30f303cc409ba98001ed9800f4e7026cfcc3cc1f1245, 51135918639584, 431567310948832, 51135918639584, 558350207456, 84121301027296, 282033595353568, 84121301027296, 150092065802720, 150092065802720, 282033595353568, 558350207456, 282033595353568, 558350207456, 0x2400088100c04008100814000480c01010081e3, 0x1e600000003cc1e60f307981e61e601e67980799e6003d39803cde600798f3001f53001e7e6003dd36d84, 0x2400088100c04008100814000480c02010081e3] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_4 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨1, 0, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [84121771051488] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_5 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨1, 0, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [365596244445664, 0x8400108100c7c008002858040900814000201e3, 365596244445664, 365596243954144, 365596243954144, 282033326655968, 282033326721504, 282033595353568, 282033326721504, 0x3d39800f4e6000f4e67981e61e6104b5780798004d034612fc0003cc79f9c093b660f301e6008a9ce05, 0x3ba23d59400ee88f56500077447ab28077447ab280077447ac166b2fa08c3c080a7735de817c83b9b059aca0003c8935283b9aca003d77a050000f60bb4006d4773597b9ad1ea8ed400007735cf9e83acbdcd65ee6d0c4b861dc3d075940773597b9aca7735a2e7b0491ed1d889, 282033595353568, 282033326655968, 282033595353568, 282033595353568, 431566975666656, 282033595615712, 431566975666656, 282033461397984, 0x8400108100de40080209c0400900904002051e3, 282033461397984, 0x1e9cc007a73000f4e679842b0a603d411807981e6f30079c2aecf30081183cc1e6102379801e689dbc5, 282033595615712, 282033327180256, 282033595615712, 282033595615712] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_6 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨1, 1, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [84121771051488] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_7 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨1, 1, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [0x1e626fa300b6604693aa2981e61e601e679807980079bcc007d4c001ed9801e61e601e7e60079bdd36d84, 0x306a6c8111bb230691e67981e61e607987980798007a73001e6f3001eda41a4079bcc007a91603d067844, 0x3d398007b66001e7e67985b9b660f307980799e60f4e6003cc000000fa983cc00000000000000003b65, 0x1e6a07a3029c7ea617caa981e61e601e679807980079f98007d4c001ed98025fbcc097fe6025fbdd377a4, 0x1e7ee8b007d6a7e70ca17981e61e601e679807980079bcc007d4c001ed9803cc1e63cc1e607983dd36d84, 0x20476c801ebb220461e67981e61e607987980798007a73001e6f3001ed987980799e600799e603d067844, 0x1ed98007b66001e7e67981e61e60f30798079b15cf3f7bf3cc12fc00f379e2b81e6f3f31e85f92ff145, 0x2d90f300f33cc2d900007981e61e607987980798007a73001e6f3001ed9bcc007a730007a73003d067844, 0x1e60f300003cc1e600007981e61e607987980798007a73001e6f3001ed9f98007b660007980003d067844, 0x1e60f300003cc1e600007981e61e607987980798007a73001e6f3001ed9f98007b660007980003d067844, 0x1e6821a300b67ea63891c181e61e601e67980798001e9cc01e9cc003d39801e61e601e7e60079bdd36d84, 0x306a6c80f34459ed98007981e61e607987980798007a730007a73003d3a41a4079bcc00799e603d067844, 0x1e6455a302233b66118ff981e61e601e67980798003d39801e9cc003d39800f33cc0799e600f33dd377a4, 0x1e6821a30222fea617caa981e61e601e67980798003d39801e9cc003d39801e63cc0799e602d93dd377a4, 0x3d39800f4e6001e7e67985b9b660f307980799e60f4e6003cc000000f30f6cc003cc00003cc00003c85, 0x3d398007b66001e7e67985b9b660f307980799e60f4e6003cc000000fa983cc00000000000000003b65, 0x1e600000003cc1e60f307981e61e601e67980798001e9cc01e9cc003d39f98001e60001ed98003dd36d84, 0x1ed9f98079c459f541167981e61e601e67980798001e9cc01e9cc003d3981e601e7e601e63cc03dd36d84, 0x222c0003cc3cc25f8f307981e61e601e67980798001e9cc01e9cc003d398f3001f53001e7e6003dd36d84, 0x1e6a07a3029c7ea617caa981e61e601e67980798009859802634c009859801e63cc01e7e60079bdd377a4, 0x3d398007b66001e7e67985baa960f3079807980088d22c12fc0003ccfa983ccf3000000000007987825, 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc000079800001e60001e600003dd36d84, 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc00007980f301e60f31e603cc3dd36d84, 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc000079803cc1e63cc1e607983dd36d84, 0x1ed98007b66001e7e67981e61e60f307980798004bff3012fc0003ccf379bcc7b660f301e6008a9ce05, 0x1e9cc00f3f3001e7e67983cc1e6131cbf80798004bf00023271183ccf4e60f3079931c553000faa2825, 0x3cfcc00f3f3001e7e67983cc1e6131ea5807980088b00022348b03ccf301e60f3454d22c7980f30b245, 0x1e9cc00f3f3001e7e67983cc1e61ac7bb80798004bf0002511d083ccf4e60f30f31ac7606000faa2825, 0x3d398007b66001e7e67985b9b660f307980799e60f4e6003cc000000fa983cc1e600007980000003b65, 0x1e9cc007b66001e7e67980f31e616d7a9807980f4032379bcfcc7980fa98408de6102379803cd8b0de5, 0x8400208100c44008080c41001100c44010081e3, 0x1e600000003cc1e60f307981e61e601e679807983cc03cfcc03cc798079f98002046001ed98003dd36d84, 0x8400208100c44008080c42001100c44010081e3] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_8 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨2, 0, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [150092468718048] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_9 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨2, 0, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_10 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨2, 1, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [150092468718048] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_11 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨2, 1, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_12 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨3, 0, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [282033864051168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_13 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨3, 0, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_14 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨3, 1, false⟩) 102 ⟨3, [1], 1, []⟩ 5 [282033864051168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0_3_15 : checkTree 3 ((baseTable 0 0 3).set 3 1 ⟨3, 1, true⟩) 102 ⟨3, [1], 1, []⟩ 5 [558887340512] = some [] := by
  decide +kernel

private theorem solve_0_0_3 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 0 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 0 3) (q1 := 3) (a1 := 1) (rem1 := 102) (cur1 := ⟨3, [1], 1, []⟩) (step1 := 5) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_0_3_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_0_3_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_0 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 0, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x100804000300204008001100044100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_1 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 0, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [571205086120416, 0x100804008100204008040100804040040801069a2, 571205086120416, 0x100004000100204008000100804000040001069a2, 567906484160992, 0x100804000100204008000100804040041001069a2, 567906484160992, 0x100804008100204008040100804010040401069a2, 0x100804008100204008040100804020040801069a2, 0x100804000100204008000100804040041001069a2, 41240448272864, 145694019291616, 41240448272864, 145694019291616, 0x2d97983cc0000f3000025f85b31160000798079800904bcc222c0001e603cc5b302301e60f30000003c85, 0x40001000100204008000100804000040001069a2, 0x2d90003db3000f3000025f85b38ae0000798079800904800222c0001e603cc5b20f301e60f30000003c85, 145694019291616, 145694019291616, 0x40001000100204008000100804000040001069a2, 0x100204008000100804000040001069a2, 0x80002000100204008000100804000040001069a2, 0x100204008000100804000040001069a2, 41240448207328, 145694019291616, 41240448207328, 145694019291616, 77524365478368, 435965357459936, 77524365478368, 145694019291616, 145694019291616, 295227869104608, 435965357459936, 295227869104608, 0x100204008000100804080042001069a2, 0x1000040100204008000100804000040001069a2, 0x7981e61e607981e625f80f31e612fc7980f300088b3cc222c0001e63ea64bf07983cc1e60f3079ee05, 0x2000080100204008000100804000040001069a2, 0x100204008000100804000040001069a2, 0x2d97983cc0000f3000025f85b311600007980f3000904bcc222c0001e603cc5b302303cc1e60000003c85, 0x40201000100204008000100804040041001069a2, 0x8000200100204008000100804000040001069a2, 0x40201000100204008000100804040041001069a2, 0x100204008000100804000040001069a2, 0x804020101002040080801008040800420010e9a2, 0x100204008000100804000040001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_2 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 1, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x10080400050020400800210008410004400106ba2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_3 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨0, 1, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [564607848581600, 0x80000000a0000000280000000a00000002800000012000000048000400020000000400010002000050000000140000000400080000c000000110000000200010000200010000a3b27, 564607848581600, 563508303366624, 563508303432160, 36842267544032, 145694019291616, 36842267544032, 558350207456, 290829688375776, 145694019291616, 0x100000000100204008000100004000041001069a2, 145694019291616, 0x100000000100204008000100004000041001069a2, 290829688375776, 558350207456, 290829688375776, 558350207456, 563508303432160, 36842267478496, 145694019291616, 36842267478496, 558350207456, 73126184749536, 290829688375776, 73126184749536, 145694019291616, 0x100000000100204008000100004040041001069a2, 145694019291616, 0x100000000100204008000100004040041001069a2, 290829688375776, 558350207456, 290829688375776, 558350207456, 35742722099680, 145694019291616, 35742722099680, 558349945312, 282033326655968, 0x1e601e67980799e6025f81e61e60f307981e60004bff3012fc0003ccf6cc3cc88b07980f300088b6e05, 145694019291616, 145694019291616, 282033326655968, 558349945312, 282033326655968, 558349945312, 36842267478496, 145694019291616, 36842267478496, 558350207456, 73126184749536, 290829688375776, 73126184749536, 0x4000100204008000100004080042001069a2, 145694019291616, 145694019291616, 290829688375776, 558350207456, 290829688375776, 558350207456, 35742722034144, 0x7981e61e607981e625f80f31e612fc7980f30004bf3cc12fc0003cc3ea64bf07983cc1e60f3079ee05, 35742722034144, 558349945312, 70927094122976, 290829688375776, 70927094122976, 0x1e601e67980799e6025f80f31e60f307980f30004bff3012fc0003ccf4e63cc81183cc1e6000811ee05, 290829688375776, 558349945312, 290829688375776, 558349945312] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_4 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 0, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x10080400090020400800410010410004400106da2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_5 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 0, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x100804000100204008000101004100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_6 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 1, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x100804001100204008008100204100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_7 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨1, 1, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_8 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 0, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x100804002100204008010100404100044001079a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_9 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 0, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_10 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 1, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x100804004100204008020100804100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_11 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨2, 1, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_12 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 0, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x100804008100204008040101004100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_13 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 0, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [0x1800041100204008008104804100044001069a2, 228157760244192, 0x40900808100204008040105004040040801069a2, 228157760244192, 150092199823840, 0x40100808100204008040101004040041001069a2, 150092199823840, 0xee6b2bb9acaee6b36e6b45cd66dcd653b9acaee6b2bb9acea817d061e62aac6a00002cb417800046c7d00187128e6b28000438558f1cd65077359401ddc4bb498797da13ec735941dcd6500773597b9aca077368483a17bc6454d8594000ee6b290c38c8a9b0b2f7399a88b09, 0x40800808100204008040105004010040401069a2, 0x40800808100204008040105004020040801069a2, 435965357459936, 0x40100808100204008040101004040041001069a2, 435965357459936, 0x2800081100204008008104804100044001069a2, 544817109043680, 0x1e60f307983cc00000007981e61e607987980799e600f300000f4e6007a41a4079bcc00799e603d067844, 544817109043680, 558349945312, 558350010848, 558350207456, 558350010848, 0x3cc1e60f307983cc25f800097e00025f80007d4c00f6cc3cc03cc00f307d4c001e601e67b660f36745, 558350207456, 558349945312, 558350207456, 558349945312, 0x4800104100204008020105004100044001069a2, 0xf301e6f300798f3025f800204601ee118001e9cc1edd4c3cc03cc1e67983cc1e6000811807b69e1a45, 0x8800204100204008020105004100044001069a2, 0x10800408100204008040105004100044001069a2, 0x20800808100204008040105004100044001069a2, 0x40801000100204008000104004100044001069a2, 0xf3000222c0007d4c0025f825f9e600025f825f8f318ae3cc3cc03cc97e79862b9e6097e79825f9302e05, 298526504421856, 0x2000080008000200048000800080002800000012000000048000400060000000408000002100010001200040000200000080000c000400110000000200010000200010000a3b27, 298526504421856, 282033326655968, 282033326721504, 290829688375776, 282033326721504, 290829688375776, 282033326655968, 290829688375776, 290829688375776, 0x79800204600081180025f80f31e600025f80f30f312fc3cc3cc03cc3cc7984bf1e603cc7980f3079ee05] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_14 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 1, false⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [573404176484832, 0x2b3fb00000000acfec0567f602b3fb00acfec0acfec0567f602b3fb0159fd80acfec01b07ce2b3fb002b3fb0acfec00acfec2b3fb000567f6acfec00acfec2b3fb000567f6acfec00159fd959fd8002b3fb567f6000acfec159fd8002b3fdb3fb000567f62b3fb000567f6567f6000acfec00000000acfec00000002b3fb567f60000ad553f6000015a02e7f60000159fe583e70002b5ac2b3dfd841a2a, 573404176484832, 45638595414496, 0x8101002040080801020040000420010e9a2, 45638595414496, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x40101002040080801020040000420010e9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 572304664889824, 45638595414496, 45638595414496, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x1000000101002040080801020040000410010e9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 572304664889824, 0x7983cc222c00044587980799e601e67980798f300f33cc03cc798079801e67980799ed98003e148084, 0x3d39800f6cc001ed987980799e601e67980798f300f33cc03cc79807980f307983cc1ed98003e103b04, 0x3cc1e607987980799e601e67980798f300f33cc03cc798079800007980001ed98003e103b04, 0x3cc1e60f33cc03cc7987980799e601e67980798f300f33cc03cc7980798f30079bcc01ed98003e103b04, 0x38f5c7a0f344583cc1e67981e61e607987980798f300f30f300f379807a63d0079bcc00820b003d067844, 0xf307983cc3cc07987987980799e601e67980798f300f33cc03cc798079bcc007a73001ed98003e103b04, 0x1e61a940003cc00001e67981e61e607987980798f300f30f300f3798079f980079800008118003d067844, 45638595381728, 435965223242208, 45638595381728, 290829688375776, 81922479098336, 290829688375776, 81922479098336, 154490246531552, 0x1004020101002040080801020040400410010e9a2, 154490246531552, 0x1000000101002040080801020040400410010e9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 0x25f800097e3cc25f87980799e601e67980798f300f33cc03cc798079807987981e61e9d3983e103b04, 0x8000800100002000200008000200028000000260000000980004000600000009200004000800110004800400008000100008004000500010000200000024200000010000a3b27, 0x8118002046f3044587980799e601e67980798f300f33cc03cc79807980f307983cc1e9db303e103b04, 290829688375776, 290829688375776, 0x1e601e67980799e6025f8003ea60f30798003db30f300003cc0f300003cc3cc0f3000f3f30000003145, 0x7983cc1e9db3079f987980799e601e67980798f300f33cc03cc7980798f30079bcc01eea9603e17d304, 0x1e6079879bea60f37987980799e601e67980798f300f33cc03cc7980798f30079bcc01eec7c03e1f6b04, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 45638595381728, 435965223242208, 45638595381728, 290829688375776, 81922479098336, 290829688375776, 81922479098336, 0x40101002040080801020040800420010e9a2, 154490246531552, 154490246531552, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 45638595152352, 45638595152352, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x1e601e67980799e6025f8003ea60f30798003d398f300003cc07980001e63cc079800f4e60000003145, 290829688375776, 290829688375776, 290829688375776, 9354711402976] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_0_15 : checkTree 3 ((baseTable 0 1 0).set 1 1 ⟨3, 1, true⟩) 102 ⟨1, [1, 1, 1], 1, []⟩ 5 [36842267249120, 0x1808044100204008020104804060040801069a2, 36842267249120, 35742722034144, 37941812464096, 0x1208048100204008040101044048041001069a2, 37941812464096, 0x1800042100204008010104004010040401079a2, 0x1800040100204008000104004100040001069a2, 0x1800044100204008020104004020040801069a2, 0x1808040300204008001104044100040041069a2, 45638628936160, 0x1000040100204008000100004008040001069a2, 45638628936160, 35742722034144, 0x800080010000200020000800020002800000012000000048000400060000000410000002040010001100040000400000080000c000400110000000200010000200010000a3b27, 0x200001001000008022000010180100048000040020000200080000400200001000000001002000008008002010020010020000020010000100080000200100000400201252c6c26, 0x2000100020010000080040000080104008000040020000800080000400200001000800000800080004008000010020000020000800008010000040008000100020000204210a5c26, 0x2000100100010000080040000080104008000040020000800080000400200001000800000800080004008000010020000020001000008008000040020000100040000204210a5c26, 0x8000800100002000200008000200028000000120000000480004000600000004100020000400110001000400004000800008004000500010000200000010200000010000a3b27, 0x7981e61e607981e625f80011160f30798000fa98f301e63cc07980000003cc0000003cc00000003145, 36842267249120, 0x2810088100204008040105084040040801069a2, 36842267249120, 35742722034144, 37941812464096, 0x2010080100204008000100004000041001069a2, 37941812464096, 0x25f800204600081180025f80f31e60f325f80f3079930b4e63cc07983cc007e3f001e9cc007a73079ee05, 0x2800082100204008010104004010040401079a2, 0x2800084100204008020104004020040801069a2, 45638628936160, 0x2840081100204008008104204008044801069a2, 45638628936160, 35742722034144, 36842267249120, 0x1e60f307983cc00000007981e61e607987980799e600f300000f4e6007a41a4079bcc00799e603d067844, 36842267249120, 558349945312, 558350010848, 558350207456, 558350010848, 0x3cc1e60f307983cc25f800097e00025f8000811800f4e63cc079800f307d4c001e601e67a73079e745, 558350207456, 558349945312, 558350207456, 558349945312, 72026639337952, 0x8000400081004000204000000200000800004002000040008000100020000100080000080200000400000002000000002000000000828c800040080000200100000200c10a5726, 72026639337952, 70927094122976, 70927094188512, 73126117640672, 70927094188512, 0x1e60001e60f3097e00025f800097e0f325f80008118f3f4e63cc079800f307e3f001e601e67a73079ee05, 73126117640672, 73126117640672, 70927094122976, 0xf301e6f300798f3025f8007b6603ead980079f983ea7e63cc07983cc7983cc1e6001ed980fa9fdb345, 0x8800200100204008000104004100044001069a2, 0x40801008100204008040105004100044001069a2, 0xf3000222c0007d4c0025f81e61e600025f81e607996c81e63cc07987987985b21e607987981e60f36e05, 291929233328608, 0x2000080008000200048000800080002800000026000000098000400060000000910000000440010001100040000400000010000c000400110000000200024000200010000a3b27, 291929233328608, 290829688375776, 290829688179168, 290829688375776, 290829688179168, 0x1e602046000799e6025f80f31e60f325f80f3079930b4e63cc07983cc007e3f001e9cc007a73079ee05, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 0x79800204600081180025f80f31e600025f80f307992fc1e63cc07983cc7984bf1e603cc7980f3079ee05] = some [] := by
  decide +kernel

private theorem solve_0_1_0 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 1 0)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 1 0) (q1 := 1) (a1 := 1) (rem1 := 102) (cur1 := ⟨1, [1, 1, 1], 1, []⟩) (step1 := 5) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_1_0_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_0_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_0_1_1 : checkTree 4 (baseTable 0 1 1) 107 startPos 0 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_2 : checkTree 4 (baseTable 0 1 2) 107 startPos 0 [0x1800040300204008100104004100044001069a2, 0x100800804100204008100104004100044001069a2, 0x280008050020400810010400410004400106ba2, 0x100800040300204008001100044100044001069a2, 0x1800201100204008008100804001040041069a2, 0x140801008100204008040100804040040801069a2, 0x2800201100204008008100804002040081069a2, 0x800000100204008000100804000040001069a2, 0x20800804100204008020100804004040101069a2, 0x800000100204008000100804040041001069a2, 0x20800804100204008020100804008040201069a2, 0x100801008100204008040100804010040401069a2, 0x100801008100204008040100804020040801069a2, 0x800000100204008000100804040041001069a2, 0x3d39800f4e6003d39f980799e601e67980798001e61e6222c0001e61f533cc0f301e60f31e613f1a85, 0x3d39800f4e6003d39f980f31e603cc7980f30001e61e6222c0001e620463cc07983cc1e60f3088da85, 0x10080008050020400800210008410004400106ba2, 0x1800040300204008001100044001040041069a2, 0x3d39800f4e6003d39f980011160004458000f303cc0f312fc0003cc0f30b640007983cc07983cc2a85, 0x280008050020400800210008400204008106ba2, 0x800000100204008000100004000040001069a2, 0x800000100204008000100004004040101069a2, 0x800000100204008000100004000041001069a2, 0x800000100204008000100004008040201069a2, 0x800000100204008000100004040041001069a2, 0x3d39800f4e6003d39f981e61e607987981e60003cc1e612fc0003cc1f533cc0f307980f31e61025a85, 0x800000100204008000100004080042001069a2, 0x3d39800f4e6003d39f980f31e603cc7980f30003cc1e612fc0003cc20463cc07983cc1e60f3088da85, 0x10080010090020400800410010410004400106da2, 0x100800000100204008000101004100044001069a2, 0x100800201100204008008100204100044001069a2, 0x100800402100204008010100404100044001079a2, 0x100800804100204008020100804100044001069a2, 0x100801008100204008040101004100044001069a2, 0x1801a0d100204008068105a04001040041069a2, 0x3d39800f4e6003d39f9800097e00025f80007d4c00408c3cc03cc003cc0b640007981e607983cc2a85, 0x2801a0d100204008068105a04002040081069a2, 0x800000100204008000104004000040001069a2, 0x3d39800f4e6003d39f9800097e00025f80007d4c01e9cc3cc03cc01e60408c003cc01e63d3984c5745, 0x800000100204008000104004008040201069a2, 0x3d39800f4e6003d39f9800097e00025f80007d4c00f6cc3cc03cc00f307d4c001e601e67b661029745, 0x800000100204008000104004040041001069a2, 0x3d39800f4e6003d39f9800097e00025f80007d4c7983cc3cc03cc7980f33cc0f30001f530007986745, 0x800000100204008000104004080042001069a2, 0x3d39800f4e6003d39f9800097e00025f80007d4c3cc3cc3cc03cc3cc1e63cc07980020460007986745, 0x1800040300204008001104044001040041069a2, 0x3d39800f4e6003d39f9800097e00025f80008118003ea63cc0798003cc0b640007981e607983cc2a85, 0x280008050020400800210408400204008106ba2, 0x800000100204008000104004000040001069a2, 0x3d39800f4e6003d39f9800097e00025f8000811801e7e63cc079801e60408c003cc01e63db30891745, 0x800000100204008000104004008040201069a2, 0x3d39800f4e6003d39f9800097e00025f8000811800f4e63cc079800f307d4c001e601e67a730891745, 0x800000100204008000104004040041001069a2, 0x3d39800f4e6003d39f9800097e00025f800081187981e63cc07987980f33cc0f30001f530007986745, 0x800000100204008000104004080042001069a2, 0x3d39800f4e6003d39f9800097e00025f800081183cc1e63cc07983cc1e63cc07980020460007986745, 0x480010090020400810010400410004400106da2, 0x100801008100204008100104004100044001069a2, 0x8800201100204008100104004100044001069a2, 0x10800402100204008100104004100044001079a2, 0x100800000100204008100104004100044001069a2, 0x20800804100204008100104004100044001069a2, 0x100800000100204008100104004100044001069a2, 0x40801008100204008100104004100044001069a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_0 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 0, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [36842770565600, 36842770565600, 36842267249120, 0x1000040100204008000100804000040001069a2, 36842267249120, 35742722034144, 37941812464096, 0x1000040100204008000101004000040001069a2, 37941812464096, 45638595414496, 0x1040041100204008008100804008040201069a2, 45638595414496, 35742722034144, 39041290537440, 0x1ed9801e61e602e119180799e6079879807980f303cc5b21e60f3079803cc1e63cc0f303cc3dc43664, 39041290537440, 37941745355232, 37941812464096, 0x1020048b0020400806d10100400404010106da2, 37941812464096, 0x1020040100204008100100004004040101069a2, 0x1ed9801e61e602e119180799e60798798079807983cc3cc1e60f3079803cc1e63cc0f303cc3dc43664, 0x1020040b0020400810010004400404010106da2, 47837618440672, 0x1e60001e61e601e607980799e6079879807980f307980799e6000079803cc3cc3cc0f303cc3dc44084, 47837618440672, 37941812464096, 0x1200048300204008100104004100041001069a2, 39041290537440, 0x3ced9007d88c02e837980f31e601e679807981e60f307983cc1e607980f307983cc1e607983d59fe64, 39041290537440, 37941745355232, 37941812464096, 0x1040040100204008000101004008040201069a2, 37941812464096, 0x3ccf3007d88c02ede9980f31e601e6798079807983cc7983cc0f3079803cc1e63cc1e607983d59ea24, 47837618440672, 0x104004110020400800808060400402020105922, 47837618440672, 37941812464096, 0x1000040100204008100104004100040001069a2, 0x1008040300204008100104004100040041069a2, 45638863817184, 0x1000040100204008100104004008040001069a2, 45638863817184, 35743258905056] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_1 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 0, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [0x111600f37d4c3f2fa316c81e61e601e679807980079bcc007d4c001ed9801e61e601e7e60079bdd36d84, 0x11160f307d99d86fb770181e61e601e6798079811163cc079bcc26eb79801e61e601e7e60079bdd36d84, 0x204603cc7d4cf5d9f344581e61e601e67980798003d39801e9cc003d39801e63cc01e7e60079bdd3f124, 0x111600f37d4d322fa353881e61e601e6798079800981cc007d4c009859801e61e601e7e60079bdd36d84, 0x20000080004000400010401000c0100608000040020000800080000400200001000001000800004002000020010000040020000008008000100020000080100000200204210a3c26, 0x2000100000401000001040000080100008000040020000800080000400200001000080000801000004000800010002000020000008008000100040000080100000200204210a5c26, 0x2000100000408000001040000080100008000040020000800080000400200001000020000800080004004000010030000020000008008000100040000080100000200204210a5c26, 0x10000080004040000010580000e614020800004002000080008000040020000100008000040020000100200001000400002000000800400010001000008010000020020421081c26, 0x10000004002000080020400040e410007800004002000080008000040020000100000008040000100100000081000000202000000800400002001000020010000040020421081c26, 0x20000100008000400020401000c4100408000040020000800080000400200001000020000400008004000020010000c4002000000800400008004000020010000040020423085c26, 0x20000010004000020020400100c410006800004002000080008000040020000100000008040000040200000201000000402000000800400004002000020010000040020421283c26, 0x20000010004000020020400100c410006800004002000080008000040020000100000020040000040200000201000000c02000000800400004002000020010000040020421283c26, 0x10000080002000100020401000e410070800004002000080008000040020000100000080040000200100002001000004002000000800400002001000020010000040020421081c26, 0x20001000004080000020440000c411620800004002000080008000040020000100008000040100000200080001000200002000000800400004002000020010000040020421083c26, 0x20000100008040000020500000c414040800004002000080008000040020000100008000040080000400200001000400002000000800400008004000020010000040020423085c26, 0x10230000f6cc027ed307981e61e601e6798079800003d39803cde60079800799e60799e600f33dd36d84, 0x204604bf7d4c3f99f353881e61e601e679807980079f98007d4c001ed98025fbcc097fe6025fbdd3f124, 0x408c001116000222c7983cd8ae1a9a2b81e60004bf00012fd6c81e61e60f30f3088b5b20f30f30a825, 0x344436a57d4c3d57e016c81e61e607987980798007a730007a73003d3980352f9801e6798079bd067844, 0xf30000003cc02607307981e61e601e6798079800003cc0003cc000079800001e60001e600003dd36d84, 0xa20000002880144000000400001000000080002000200004000800010002000010000000010028800040040000200000000200a2000010288000040a20000201000000204410dd726, 0x4458001116000222c7983cd116079c4581e600088b00012fd6c83cc1e61e60f3088b3cc0f30f30b245, 0x4458001116000222c7983ea7e60811f981e61e60f307983cc97e0001e9cfcc00f3fa981e61e70268c5, 0x4458001116000222c7985b21e607987981e61e60f307983cc97e00029c43cc0f316c83cc1e60f338c5, 0x2400050100c04010100814000480c01010081e3, 0x2400050100c04010100814000480c02010081e3] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_2 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 1, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [36842770565600, 0x10000000080000000220000000480028000040020000800080000400200001000800000802000004008000010020000020002000008000000040400000100080000204210a5c26, 36842770565600, 36842267249120, 0x2000080100204008000100804000040001069a2, 36842267249120, 35742722034144, 37941812464096, 0x2000080100204008000101004000040001069a2, 37941812464096, 45638595414496, 0x2040081100204008008100804008040201069a2, 45638595414496, 35742722034144, 39041290537440, 0x1ed9800f379804c719180799e6079879807980f303cc5b21e60f3079803cc1e63cc0f303cc3dc43664, 39041290537440, 37941745355232, 37941812464096, 0x2020088d0020400806e10100400404010106fa2, 37941812464096, 0x2020080100204008100100004004040101069a2, 0x3d39800f379804bf07980799e6079879807980f307983cc1e60f3079803cc3cc3cc0f303cc3dc44084, 0x2020080d0020400810010008400404010106fa2, 47837618440672, 0x3d39800f379804bf07980799e6079879807980f307980799e8d90079803cc3cc3cc0f303cc3dc44084, 47837618440672, 37941812464096, 47837383821792, 0x3d3b661119cc054130f80799e6079879807980f307983db4e60f3079bcc003db4e60f6cc003dc47d44, 47837383821792, 47837383821792, 0x2000080100204008000101004000041001069a2, 45638461164000, 45638461164000, 45638595414496, 45638595414496, 0x2000080100204008000100004000041001069a2, 39041290537440, 0x799e601ea45804ce37980f31e601e679807981e60f307983cc1e607980f307983cc1e607983d5dca64, 39041290537440, 37941745355232, 37941812464096, 0x2040080100204008000101004008040201069a2, 37941812464096, 0x799e601ea45804ce37980f31e601e679807981e60f307983cc0f307980f307983cc1e607983d5dca64, 47837618440672, 0x2040081100204008008100804008040201069a2, 47837618440672, 37941812464096, 0x2000080100204008002100084000044001069a2, 0x202008090020400800410010400404400106da2, 0x1bd5484ce602b6ea1e8dea7893661a4feff8c14f008951c32918e28a78e2eeefe629e0112a317000000000037a918e28a78044a8c5c000000001bd48c71453c0225462e0000000006f5231c514f008b0ed4471453c0233307438a29e0181f548c514f00896d600c71453c024152638a27c67be6d9817053c02257dd718e28a780451817f1c514f00b3105e29e7da0337f72f4638a29e0112a317000000001bd48c71453c1fb71b66598fc2479e0b718e28a780c1e53dbdb78e09a846f5be365a2c0ac8492c38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e0113126931c514f00c0faa4628a78045876a238a29e01208d5d38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e01161da88e28a7804823574e28a78045876a238a29e01208d5d38a29e011381bb638a29e014a4c2fe28a78044aa8308c71453c100f8c66a29e0112a4d448c71453c39ce5f108a78044a8ccb5231c515078409318e989b0bfd5cfcb2fb0dfb1732313fa78044a8c93a918e28a7804823574e28a780451817f1c514f38326a6e0a78044a8c77d48c71453c0225462e000000000dea4638a29e0112a31700000000037a918e28a78044a8c5c0000000006f5231c5155f5ac6ddccf0089518c5ea4638a29e0112a31700e061ad2fe2975b76661bb34a528a78044a8c93a918e28a780607d5231453c02254d23231c514f00897b4a52a9e7da11222f7da29e0112a31714df6954f5aa4a63092ec7df9a7781e45bb68da7a918e4022f45d7f5e5b0bfd4f12a46b843c2606044a8c5c06f5231c5f3946c2d2cde49cccf7112a317001bd48c74bfcd904dedae44a8c5c0006f5231c514f0089518b80000000037a918e28a78044a8c93a918e28a85ee90c4fe9e0112a3f5a4638a29e1ce72fbfee54e4afbe324a8c5c00037a918e28a78044a8ccb5231c5186a9a2379089927333dc44a8c5c0000dea4638a29e0112a31700000000001bd48c71453c0228f868a70b31f8809c6afe8a78044a9c038effb6f1c82a1e10c2dd2930d1d028c5c00000dea48e27bd697b8b0c0dd6d3eddc137e60b9953c4cc3a, 0x2040081100204008008100204008044001069a2, 0x201008050020400804010100400204400106ba2, 0x801000008004000024010000050040800004002000080008000040020000100002000040000800400002001002084002008000000400080004080200010200000020423085c26, 0x201008050020400808010200400204400106ba2, 0x2000080100204008000100004000044001069a2, 45638863817184, 0x799e601ea4d184d03bf80f31e601e67980798003db30007d4c001ed980f3079a22c1f006b03d5e0724, 0x799e601f9758050d1a580f31e601e6798079897e0f3a06b3cc1e607980f3079a22c1f006b03d5dca64, 0x2040081500204008002100084008040a0106ba2, 0x799e601e679803cc07980799e601e679807980000f379803cde6007980f307983cc1e679803d1d3b04, 0x204008090020400800410010400804080106da2, 0x2040080100204008000101004008040801069a2, 0x2040081100204008008100204008040801069a2, 0x799e601ea45804ce37980f31e601e679807981e60f307983cc0f307980f3079a22c1eff7803d5dca64, 0x2040089500204008040101004008041a8106ba2, 0x2040081100204008008100804008040801069a2, 0x2040091500204008080102004008040a010eba2, 0x2040081100204008008100204008040801069a2, 45638863817184, 35743258905056] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_3 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨0, 1, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [0x1e61e60f30b6511688b53881e61e601e67980799e6003d39803cde60079801e61e601e7e60079bdd36d84, 0x8118001023000408c7986a51e60f307980f31e60f362b83cc1e600025f83cc0000f300000000003b65, 36842267249120, 0x100204008000100804000040001069a2, 36842267249120, 558349945312, 73126184552928, 290829688375776, 73126184552928, 290829688375776, 558349945312, 290829688375776, 558349945312, 39041290537440, 39041290537440, 558350010848, 73126184552928, 290829688179168, 73126184552928, 0x408c001023000408c7980f31e60f307980f301e6f31ed9bcc00798025f84bf0798f307980f3079b145, 290829688179168, 558350010848, 290829688179168, 558350010848, 47837383821792, 0x100204008000100804040041001069a2, 47837383821792, 558350207456, 0x8000400c2006000300018000c0006100308000040020000200080000800200001000000802000004008000010010000020020003000020008000080190000100600000201318e6ca6, 290829688375776, 290829688375776, 558350207456, 290829688375776, 558350207456, 39041290537440, 39041290537440, 558350010848, 73126184552928, 290829688179168, 73126184552928, 290829688179168, 558350010848, 290829688179168, 558350010848, 0x408c001023000408c7980f31e613ef7980f31e60f325f83cc97e0001e9d008c1e702301e63cc980de5, 0x8118001023000408c798701aae00007980f3380d6e23203cc0000001ed9c288d7300003cc1e60f6b65, 0x408c002046000408c79803cde61c00f981e60004bf00012fd6c81e61e9cc3cc1e709c83cc3cc1e8ea5, 0x8118002046000408c79803cde617bb7981e600088b000222cf303cc3d3983cc1e702303cc3cc1e98c5, 0x8118001023000408c798701aae00007980f3380d6e23203cc0000001ed9c288d7300003cc1e60f6b65, 0x408c001023000408c7980f31e600081180f3000f30798f6cc000f301e9cfcc00f30079bcc204708a45, 0x408c002046000408c7980011161c06ab81e60798f301e6428904c001e9cc00f4e70a235cc3cc1f0825, 0x8118002046000408c79800111617bf4581e60f30f303cc409ba98003d39800f4e7026cfcc3cc1f1245, 45638360500704, 0x100204008000100804040041001069a2, 45638360500704, 558350207456, 73126184749536, 290829688375776, 73126184749536, 290829688375776, 558350207456, 290829688375776, 558350207456, 0x2400090100c04010100814000480c01010081e3, 0x1e600000003cc1e60f307981e61e601e67980799e6003d39803cde600798f3001f53001e7e6003dd36d84, 0x2400090100c04010100814000480c02010081e3] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_4 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 0, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [72026639337952, 0x1e600f33cfcfcd03237980f31e601e67980798003db30007d4c001ed9a6791fa17e01e679803d59fe64, 72026639337952, 72026639337952, 74225662626272, 83021755910624, 74225662626272, 0x4008100100204008001100044100040001069a2, 0xf37980f3003cd02aaec80799e607987980798001e9cc01e7e6001ed981e601e6f300f33cc03dc43664, 0x4008100b0020400800110004410004010106da2, 83021755845088, 0xf30000f3003ccf3007980799e607987980798001ed9801e7e6001ed9807983ccf300f300003dc44084, 83021755845088, 72026639337952, 72026639337952, 0xf301e63cc0798f4eff780799e601e67980798007a73001e9cc003d399bd2f79bcc01e679803d3166c4, 72026639337952, 72026639337952, 74225662626272, 83021755910624, 74225662626272, 0x401010050020400800108008400002400107f22, 0x1e605b23cfd39903237980f31e601e67980798007a73001e9cc003d3987980799e601e63cc03d5e0724, 83021755845088, 0xf37980f30079902307980799e607987980798003d39800f4e6003d39807983ccf300fe64003dc44084, 83021755845088, 72026639337952, 72026639337952, 72026639337952, 70927094122976, 70927094188512, 70927094188512, 73126184749536, 73126184749536, 70927094122976, 73126185011680, 0x420010890020400806410100410004400106da2, 73126185011680, 0x4000100100204008100100004100044001069a2, 0x402010090020400810010010410004400106da2, 81922479360480, 0x4000100100204008020100004100044001069a2, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_5 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 0, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [364496732326368, 0xf30811807b6702316c87980799e607987980798001ed9801e7e6001ed983cc03dc2300f33cc03dc44084, 364496732326368, 364496732326368, 364496732359136, 364496732621280, 364496732359136, 0x4000000480000000000020000000010080000000480c00000000080012000000000004800020001082400000012000000200004800480000002400000092008000400000000080000010000000000800000400000000020000010000000040000000400000000400000010000000001000000400000000080000010000000000800000000000010000400000000000100040000000000004000400000000008000200000000000080001000000000000200080000000000010001000000000000100010000000100000000004000001000000000400000040000000004000080000000002000000800000000010000002000000000800000100000000010000001000000000100098380804a608ddd85a2e, 0x8209008100204008001100044100041001069a2, 0xf30811807b6702316c87980799e607987980798001ed9801e7e6001ed983cc03ccf300f33cc03dc44084, 0x8209008100204008001100044100041001069a2, 364496732555744, 0xf307a7307b6702307ab7580799e607987980798001ed9801e7e6001ed9bd3983dc4160f710583dc44084, 364496732555744, 364496732654048, 290829822724576, 0x40201008100204008000100804000040001069a2, 290829553961440, 290829822593504, 290829553961440, 290829822462432, 290829822462432, 290829822593504, 290829822593504, 290829822593504, 290829822593504, 364496732326368, 0x8211008100204008002100084040040801069a2, 364496732326368, 364496732326368, 364496732359136, 364496732621280, 364496732359136, 0x8211008100204008002100084000044001069a2, 0xf30811807b6688b16c87980799e607987980798003d39800f4e6003d3983cc03ccf300f33cc03dc44084, 364496732555744, 0xf30811807b6688b16c87980799e607987980798003d39800f4e6003d39c10583dc2300fea0c03dc44084, 364496732555744, 364496732654048, 364496732326368, 364496732326368, 290829419678176, 290829419743712, 290829688375776, 290829419743712, 0x3cfcc00f3f3000f6cc7980f31e61043bf80f30004d034612fc0003cde679c093b660f301e6008304e05, 0x2d1ec66a15c73805a3c3a72a4f8e70168f63350ae39cb47b19a8571ce0168f0e9ca93e39c168f63350ae39c0168f63350b981447ccdc76b6aea549f2827847d27f847c7923c2410ba11f1ce00003865966e6e9e11f49fe11f1ce0168fbd712ec7923c23e39c00b5e13856c6700001c337faf68873805a3c3a72a4f8e9d784e15b19c00005a3c23e66de11f7cbfe621d5c00005a3c3a72a5ad5f47ccdbc23e3b28f1f87eff8e705a3c7e2b07681b45611f336f08f8eca3c7e1fbfe39c5a3c23e66de11f2283c23e39c0b47deb94a3a27ec88d, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 290829688637920, 290829554420192, 0x3cfcc00f3f3000f6cc7980f31e61041d980f301e7041679bcc007981ed98408de60f3079803cc981145, 290829554420192, 290829688637920, 290829688637920, 290829688637920, 290829688637920] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_6 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 1, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [72026639337952, 0x3cc01e6f42ffcdfa0fbf80f31e601e67980798003db30007d4c001ed9a6791fa17e01e679803d59fe64, 72026639337952, 72026639337952, 74225662626272, 83021755910624, 74225662626272, 0x8008200100204008001100044100040001069a2, 0xf301e6f33cfcdf5aaec80f31e601e67980798003cfcc007d4c001ed981e601e7e601e63cc03d59ea24, 0x8008201300204008001100044100040201069a2, 83021755845088, 0x3cc01e6f34494dfa1fe280f31e601e67980798003db30007d4c001ed98798079a22c1f00ec1bd5dca64, 83021755845088, 72026639337952, 0x8040201100204008008100804001040041069a2, 0x100000000800000002020000004080208000040020000800080000400200001000020000800000004004000010000800020002000008000000040400000100080000204210a5c26, 0x8040201100204008008100804002040081069a2, 0x8000200100204008000100804000040001069a2, 0x8000200100204008000100804040041001069a2, 0x8200209100204008040100804010040401069a2, 0x8200209100204008040100804020040801069a2, 0x8000200100204008000100804040041001069a2, 0x10000800020800000206548000419520800004002000080008000040020000100001000080100000100ca90010002a000200001000080020000100200001032e4000204210a1c26, 0x8000200100204008000100804080042001069a2, 0x8000200100204008000100804000040001069a2, 72026639337952, 0x3cc03ccf300f31e6007980799e601e67980798007a73001e9cc003d398000079bcc01e679803d1d3b04, 72026639337952, 72026639337952, 74225662626272, 83021755910624, 74225662626272, 0x8010200100204008002100084000044001069a2, 0x1e601e6f33db31f5a9f980f31e601e67980798003d39801e9cc003d3983cc03cde601e63cc03d5a6dc4, 83021755845088, 0x3cc03ccf33db31f6237980f31e601e67980798007a73001e9cc003d398798079a22c1ef8d303d5e43e4, 83021755845088, 72026639337952, 72026639337952, 72026639337952, 70927094122976, 70927094188512, 70927094188512, 73126184749536, 73126184749536, 70927094122976, 73126185011680, 0x8000200100204008000101004100044001069a2, 73126185011680, 81922479360480, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_7 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨1, 1, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [0x1e61e60f30b6511688b53881e61e601e679807980079bcc007d4c001ed9801e61e601e7e60079bdd36d84, 0x3d398007a73001e9cc7986b08260f307980f31e60f5d9003cc000000fa983cc00000000000000003b65, 0x1e697e4bf29c54e20f353881e61e601e679807980079f98007d4c001ed98025fbcc097fe6025fbdd3f124, 0x1e7e610237d4c5b302409c81e61e601e679807980079bcc007d4c001ed9803cc1e63cc1e607983dd36d84, 0x1e9cc007a73001e9cc7980f31e60f307980f325f8f3f4e63cc079800f379cbf01e6f3f31e6f3079b145, 0x3d39800f4e6001e9cc7983cc1e616e6d981e60f30f30d4a5b9a73001e7e63d39f996e66f31e60f338c5, 0x3d39800f4e6001e9cc7983cc1e616e6d981e60f30f30b645b9a73001e9cc3d3a7316e67e61e60f338c5, 0x1e67980f30b645b22d953881e61e601e67980798001e9cc01e9cc003d39801e61e601e7e60079bdd36d84, 0x3d398007a73001e9cc7986b08260f307980f31e60f5d9003cc000000fa983cc00000000000000003b65, 0x1e67983cc222d1160f344581e61e601e67980798003d39801e9cc003d39801e63cc0799e602d93dd3f124, 0x8000001000080000400206409320419064800004002000080008000040020000100000008040000080400000201000000402004000000400080004000200010120400020423085c26, 0x3d398007a73001e9cc7986b08260f307980f31e60f5d9003cc000000fa983cc00000000000000003b65, 0x1e600000003cc1e60f307981e61e601e67980798001e9cc01e9cc003d39f98001e60001ed98003dd36d84, 0x1e9cc007a73001e9cc7980f31e60f307980f31e60f3f3003cc000000f307d4c0000f300079800003145, 0x1e697e4bf29c54e20f353881e61e601e67980798009859802634c009859801e63cc01e7e60079bdd3f124, 0x3d398007a73001e9cc7986b1eee0f307980f300088e34212fc0003ccfa983cd6c800000000007987825, 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc000079800001e60001e600003dd36d84, 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc00007980f301e60f31e603cc3dd36d84, 0x1e600000003cc1e60f307981e61e601e6798079800003cc0003cc000079803cc1e63cc1e607983dd36d84, 0x1e9cc007a73001e9cc7980f31e60f307980f30004bff3012fc0003ccf379bcc7b660f301e6008304e05, 0x1e9cc00f4e6001e9cc7983cc1e61ac7bb81e60004bf000232bd083ccf4e60f3079932021300109d2825, 0x3d39800f4e6001e9cc7983cc1e616eaa581e600088b00022348b03cde601e60f3454d22cf300f30b245, 0x1e9cc00f4e6001e9cc7983cc1e61ac7bb81e60004bf0002511d083ccf4e60f30f31ac760600109d2825, 0x3d398007a73001e9cc7986b08260f307980f31e60f5d9003cc000000fa983cc1e600007980000003b65, 0x1e9cc007a73001e9cc7980f31e6130ba980f300f4032379bcfcc7980fa98408de6102379803cc980de5, 0x8400210100c44010080c41001100c44010081e3, 0x1e600000003cc1e60f307981e61e601e679807983cc03cfcc03cc798079f98002046001ed98003dd36d84, 0x8400210100c44010080c42001100c44010081e3] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_8 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 0, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_9 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 0, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_10 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 1, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_11 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨2, 1, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_12 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 0, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_13 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 0, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_14 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 1, false⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1_3_15 : checkTree 3 ((baseTable 0 1 3).set 3 1 ⟨3, 1, true⟩) 102 ⟨3, [1], 1, [1, 1]⟩ 5 [558887340512] = some [] := by
  decide +kernel

private theorem solve_0_1_3 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 0 1 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 0 1 3) (q1 := 3) (a1 := 1) (rem1 := 102) (cur1 := ⟨3, [1], 1, [1, 1]⟩) (step1 := 5) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_0_1_3_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_0_1_3_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_0 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨0, 0, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [570105910036960] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_1 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨0, 0, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [576702980164064] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_2 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨0, 1, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [570105910036960] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_3 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨0, 1, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [570105406720480, 0x1000040041004040100001008040000400010a9a2, 570105406720480, 567906349877728, 567906417052128, 0x1000040041004040100001020040000400010a9a2, 567906417052128, 42340060531168, 42340060531168, 286431641864672, 75325409397216, 75325409397216, 0x2000001008000004020000010020000018000400020000000880004000200000002000440002000500020005400000004000200014000800110002000100008000400020001b7327, 286431641864672, 0x3ccf300f37981e61e607987980f303cc0f30f303cc3cc079800007a73001e6f3003dd37b04, 286431641864672, 0x11000441004040100081020040080402010a9a2, 0x8041004040100801020040000420010a9a2, 0x21000841004040100081020040080402010a9a2, 0x41004040100001020040000400010a9a2, 0x20041004040100001020040000400010a9a2, 0x1e6003d39800f3798016c800097e0f3079800088b0f3222c3cc03cc001e612fc7983defc00f307be6605, 0x20041004040100001020040000400010a9a2, 0x800020041004040100001020040000400010a9a2, 42340060531168, 0x8041004040100801020040000420010a9a2, 42340060531168, 286431641864672, 75325409397216, 0x20041004040100801020040000420010a9a2, 75325409397216, 0x40041004040100801020040000420010a9a2, 286431641864672, 0x20041004040100801020040000420010a9a2, 286431641864672, 0x10000441004040100001040040000400010a9a2, 0x20000841004040100001040040000400010a9a2, 0x41004040100001040040000400010a9a2, 0x3cc03ccf300f30f3016c800097e03cc79800081180206463cc0798001e613ef7983cde600f3079c3a05, 0x80002041004040100001040040000400010a9a2, 0x1e6003d39800f3798016c800097e0f307980008118f320463cc0798001e612fc7983db3000f307b6ce05, 0x401010041004040100401040040400410010a9a2, 0x20041004040100001040040000400010a9a2, 0x800020041004040100801040040800420010a9a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_4 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨1, 0, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [567906886814176] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_5 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨1, 0, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [567906383759840, 567906484357600, 567906383759840, 40140802427360, 145694019291616, 40140802427360, 4956396718560, 0x20041004040100001000040000420010a9a2, 0x40041004040100001000040000420010a9a2, 145694019291616, 145694019291616, 0x20041004040100001000040000420010a9a2, 0x800020041004040100801020040000420010a9a2, 576702510402016, 576702845946336, 576702510402016, 567906484357600, 567906484357600, 576702711728608, 48937331722720, 435965357591008, 48937331722720, 0x41004040100001020040000420010a9a2, 84121636702688, 435965357591008, 84121636702688, 154490380880352, 0x20010400300844000880c01008008980102055e3, 154490380880352, 295227869235680, 435965357591008, 295227869235680, 576702711728608, 0x7981e61e607983cc16c8003ea6000fa98001f530f303cc5b207983cc007980f31f533cc3cc0f30b245, 0x80000401000008002000010002000018000000420000008080000800200000010100008000400000401000400004000200000080800001010000002000100002000400020a3b27, 0x1e60003cc0000f3000016c8007b660f30798001ed992fc1e63cc07983cc00f6cc003cc00003cc00003145, 0x1e60003cc0000f3000016c83d3b660000798001f5316c81e63cc07983cc00f6cc003cc00003cc00003b65, 0x3cc0012fc000f6cc0016c800204601e6798001ed981e61e63cc07983cc00408c003d398003f1f92fea85] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_6 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨1, 1, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [567906886814176] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_7 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨1, 1, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [0x1e600007983cc1e600f37981e61e607987980f30007a73001e9cc003d39800007980001ed98003dd37b04, 0x1e60079f983cc1e600f37981e61e607987980f3000f3f3003cfcc00f379803cc7980f31ed98003de2ab04, 0x7983cc01e60f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0xb73643e9ef3e6829a3c29875e3e3a1ba514732a70000b47847c7380000168f09ad5f47c73b2c1d43007c00005a3d8cd4e006b7ca09e11f49fe11f1e48f09042e847c8a0f08fbb8e11f1fb1e11fd15847c7923c2410ba11f1d9478487bb047c74e8f0950a68456e935f50f8e7000000b47847c7380000b478487bb047c74e8f08fa4ff08f9141e11f1d3a3c243dd8254c8c8f8e7b479a6c54ea52559afa87c738000005a3c23e3a74784d6b275c4bb1ce00b47847c7380000168f08f8e868f09261059764a738005a3ef89973ba826fa56c, 0x7983cc00000f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x3cc0f300f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x3cc1e600f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x1e6798079bcc00f30f37981e61e607987980f30f300f33cc03ccf3007987980799e601ed98003dd37b04, 0x3cc0012fc000f6cc0016c8003ea601e6798003cc0f4e600f6cc000f31e607d4c001e6079879fb6a1a985, 0xf300003cc3cc07980f37981e61e607987980f300000f300003ccf30079800007a73001ed98003dd37b04, 0x1e600f37983cc1e600f37981e61e607987980f3003ccf300f33cc01e67980f307983cc1ed98003dd37b04, 0x1e6f300b640001f537981e61e607987980f303cc0f30f303cc3cc07980079f9801e7ed98003dd37b04, 0xf307987983cc01e60f37981e61e607987980f303cc0f30f303cc3cc07987980799e601ed98003dd37b04, 0x799e60222c0003db37981e61e607987980f303cc0f30f303cc3cc079800f379803cded98003dd74704, 0x3cc0f37983cc03cc0f37981e61e607987980f303cc0f30f303cc3cc0798f30079bcc01ed98003dd37b04, 0xf37980408c000f3f37981e61e607987980f303cc0f30f303cc3cc079803cc7980f31ed98003de2ab04, 0x1e6000079bcc0f300f37981e61e607987980f303cc0f30f303cc3cc079bcc007a73001ed98003dd37b04, 0x3ccf300f6cc001e6f37981e61e607987980f303cc0f30f303cc3cc079807987981e61ed98003dd37b04, 0x1e6798079bcc00f30f37981e61e607987980f303cc0f30f303cc3cc07983cc0798f301ed98003dd37b04, 0x3cc0f30f33cc03cc0f37981e61e607987980f303cc0f30f303cc3cc0798f30079bcc01ed98003dd37b04, 0x81000000304200000c100000020f00800004002000080008000100020000200000100040000400800001001003e84002000010000400040008080108010200400020421086426, 0x1e60f31e60f301e616c8003ea6000fa98003cfcc7983cc3cc03cc798007d4c001e600f379803cc2a85, 0x201000001108c000024000000040c008000100020000800080001000200002000002001000010008000020010039800020000200010001000080800600102000000204210c6426, 0x3cc1e61e607983cc16c8003ea6001ed98003d398f301e64bf03cc3cc007980f33db35b27980f30a825, 0xf300f3f300f30f3016c8003ea601e6798003cfcc007d4c3cc03cc798007d4c001e6079879fb790dd85, 0x400200001001800002004000004000c008000200020000800080001000200002000400002001000008002000010030000020004000020010000080840000102000000204210e6426, 0x3cc0012fc000f6cc0016c8003ea601e6798003cfcc1e63cc3cc03cc798007d4c001e7e60079f983cea85, 0x1e6f300b640001f537981e61e607987980f30f300f33cc03cc79807980079f9801e7ed98003dd37b04, 0x799e60222c0003db37981e61e607987980f30f300f33cc03cc798079801e67980799ed98003dd74704, 0xf37980408c000f3f37981e61e607987980f30f300f33cc03cc798079803cc7980f31ed98003de2ab04, 0x3ccf300f6cc001e6f37981e61e607987980f30f300f33cc03cc79807980f307983cc1ed98003dd37b04, 0x3cc1e600f37981e61e607987980f30f300f33cc03cc798079800007980001ed98003dd37b04, 0x1e6798079bcc00f30f37981e61e607987980f30f300f33cc03cc79807987980799e601ed98003dd37b04, 0x3cc0f30f33cc03cc0f37981e61e607987980f30f300f33cc03cc7980798f30079bcc01ed98003dd37b04, 0x3cc0012fc000f6cc0016c8003ea601e6798003cc1e7e60f33cc001e7e6007d4c001e7e60079f983cea85, 0xf300003cc3cc07980f37981e61e607987980f30f300f33cc03cc798079bcc007a73001ed98003dd37b04, 0x7981e61e607983cc16c8007b66001ed98003db30f303cc5b2079879800f300f33db33cc7980f30b245, 0x100000801000008001000008002000018000000820000400080001810200000020100000200400100002000582804000400000104000000400080002058280004000800040abca7, 0x25f800079800016c83cc1e6001ed98003d398f303cc4bf0798798007980003db300079800002ea5, 0x1e60003cc0000f3000016c83d3b660000798003db316c81e63cc07983cc00f6cc001e6000079800003b65, 0x3cc0012fc000f6cc0016c8003ea601e6798003d3981e61e63cc07983cc007d4c001ed98007bdf92fea85, 0x800000010001000020004000040000f008000040020000800080001000200002000080000401000008002000010024000020008000004100000080a0000010240000020421086426] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_8 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨2, 0, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [576702979901920] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_9 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨2, 0, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_10 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨2, 1, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [576702979901920] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_11 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨2, 1, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_12 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨3, 0, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [567906887010784] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_13 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨3, 0, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [40141305743840, 145694421944800, 40141305743840, 0x3cc0f30f30f303cc16c80799e607987980799e600025f83cc1e60001f533cc0f30f300f31e60f32a85, 84121770920416, 365596244314592, 435965357591008, 365596244314592, 0x20041004040100001000040000420010a9a2, 435965022046688, 435965357591008, 435965022046688, 295227600800224, 0x8010100300584008020840400880901002051e3, 295227600800224, 0x3cc03ccf300f30f3016c81e61e60079f9807980f3f4e63cfcc00f3007d4c3ea6f30f300f301e60f6145, 435965223373280, 435965357591008, 435965223373280, 84121770920416, 0x3cc03ccf300f31e6016c863832200016c8079b1c22c04f0b640001e6f6cc63822f01e60f30003cc3c85, 0x3cc03cc7980f31e6016c85b21e600007980799e60f4e6003cc000000f6cc3cc0f300000f30000003b65, 0x100000400400008001000010004000018000040020000800080000100200001000008000080100100000200400000200002008004000100010000200040000200004004200a3b27, 0x3cc01e6f300799e6016c803cde604bf79807981e6f30079bd398f300f4e63cc07990230f303cc1e98c5, 0x1e600f37980f31e6016c80799e6079879807983cc00f6cc3cc03cc00f3f33cc0f3000f3f31e60f32a85, 0x1e600f37980f31e6016c80799e6000079807983cc0000003cc03cc00f3f33cc0f3000f3f30000002a85, 145694421944800, 145694421944800, 295228003453408, 435965491808736, 295228003453408] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_14 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨3, 1, false⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [567906887010784] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_0_15 : checkTree 3 ((baseTable 1 0 0).set 0 1 ⟨3, 1, true⟩) 103 ⟨0, [1, 1], 1, []⟩ 4 [0x798000222c0003db37981e61e607987980f31e600f379803cde60079800007980001ed98003dd37b04, 0xf30f30408fcc0f3f37981e61e607987980f30001f530007d4c001ed980079f9801e7ed9879bdd37b04, 0xfa980040aa600f3f37981e61e607987980f30f300f37d4c3cc1e607987980799e601ed9bcc3dd37b04, 0xf31e604093980f3f37981e61e607987980f30007a73001e9cc003d39800f379803cded99e63dd74704, 0xf37980408c000f3f37981e61e607987980f3000f3f3003cfcc00f379803cc7980f31ed98003de2ab04, 0xf30000408c000f3f37981e61e607987980f300000f300003ccf30079bcc007a73001ed98003dd37b04, 0xf3f300408c000f3f37981e61e607987980f3003ccf300f33cc01e679807987981e61ed98003dd37b04, 0xfa980040aa600f3f37981e61e607987980f301e60f307983cc0f307983cc0798f301ed9bcc3dd37b04, 0xf37980408c000f3f37981e61e607987980f31e600f379803cc00f379803cc7980f31ed98003de2ab04, 0xf3f300408c000f3f37981e61e607987980f303cc0f30f303cc3cc0798f30079bcc01ed98003dd37b04, 0x1e702307d4fdb300f37981e61e607987980f30001f530007d4c001ed980079f981e61ed9879bdd37b04, 0x3cd1160f6d3a7300f37981e61e607987980f30007a73001e9cc003d39801e67983cc1ed99e63dd74704, 0x3cc0f300f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0xf300003cc3cc0f300f37981e61e607987980f301e60f307983cc0f3079bcc007a73001ed98003dd37b04, 0x1e601e67980798f3016c803cde60904f980f300f3f30079bcfccf300f4e63cc0f310231e603cc1e8ea5, 0xf300f3f300f30f3016c80f31e601e67980f303cc007d4c3cc03cc01e7e63cc0798007b6607983cea85, 0x3cc0f30f6cfcc1e6f37981e61e607987980f30001f530007d4c001ed980079f9801e7ed9879bdd37b04, 0x3cc1e60f6d3981e6f37981e61e607987980f30007a73001e9cc003d39801e67980799ed99e63dd74704, 0x3cc7980f6cc001e6f37981e61e607987980f3000f3f3003cfcc00f379803cc7980f31ed98003de2ab04, 0x3cc0000f6cc001e6f37981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x3ccf300f6cc001e6f37981e61e607987980f3003ccf300f33cc01e67980f307983cc1ed98003dd37b04, 0xacfeeb3fb00056d5ef97e2000ad553f600002b3fb1037e2005695b7a6ac0005680e53d5b3fb000567f6acfec002b3fb2b3fb000567f6acfec0159fd82b3fb002b3fb0acfec002b3fb000acfec0159fd80acfec0acfec567f600159fd8acfec0567f600acfec0acfec00acfec0acfec00159fd80572c698fec002b40067f60000572c6019fd8159fd8acfec002b4a809e66b602b4072b465b369f2a, 0x3d39800f708c01e6f37981e61e607987980f301e60f307983cc0f307987980799e601eda7303dd37b04, 0x3ccf300f6cc001e6f37981e61e607987980f303cc0f30f303cc3cc0798f30079bcc01ed98003dd37b04, 0x3d39800f708c01e6f37981e61e607987980f301e60f307983ced9007987980799e601eda7303dd37b04, 0x3cc0000f6cc001e6f37981e61e607987980f30f300f33cc03cc798079bcc007a73001ed98003dd37b04, 0x3cc0000f6cc001e6f37981e61e607987980f300000f300003cde60079800007980001ed98003dd37b04, 0x3cc03cc7980f31e6016c85b21e600007980f31e60f4e6003cc000000f6cc3cc07980001e60000003b65, 0x3cc01e6f300799e6016c803cde6088b7980f301e6f30079bd398f301e9cc3cc0f310231e603cc1e98c5, 0x1e600f37980f31e6016c80f31e607987980f303cc00f6cc3cc03cc00f4e63cc079800f4e61e60f32a85, 0x1e601e6f300799e6016c80001e607987980f30000f303cc3cfd39801e7e6003db316e67e60000002ea5, 0x3cc0f30f33cc03cc0f37981e61e607987980f31e600f379803cde600798f30079bcc01ed98003dd37b04, 0x3cc0012fc000f6cc0016c80f31e601e67980f31e601e67983cc1e607981e63cc0798f301e607983cea85, 0xf300003cc3cc07980f37981e61e607987980f31e600f379803cde60079bcc007a73001ed98003dd37b04] = some [] := by
  decide +kernel

private theorem solve_1_0_0 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 0 0)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 0 0) (q1 := 0) (a1 := 1) (rem1 := 103) (cur1 := ⟨0, [1, 1], 1, []⟩) (step1 := 4) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_0_0_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_0_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_0 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 0, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [574503453723104] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_1 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 0, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [576702644259296, 572304799435232, 576702644259296, 0x1004040101004040100001008040000400010a9a2, 572304530672096, 572304799304160, 572304530672096, 572304799173088, 572304799173088, 572304799304160, 44539218037216, 431567310948832, 44539218037216, 431567310948832, 79723590191584, 290829822593504, 79723590191584, 150092334238176, 0x20040400900814000202c00048080f01002011e3, 150092334238176, 290829822593504, 290829822593504, 290829822593504, 9354845882848, 572304799304160, 0xc0440020000800080002000100000000108000602220000000880000000200000001000460220001000000002400000002200040006022100010000400008000400000400020fff27, 0x97a340088b0004e4ff981e61e601e67980f321a35f379bccf3079879f9b52f9800008118f33d433844, 0x4000101004040100001008040000400010a9a2, 79723590257120, 290829822593504, 79723590257120, 290829822593504, 290829822593504, 290829822593504, 9354577185248] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_2 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 1, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [574503453723104] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_3 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨0, 1, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [574503453231584, 0x5968a635940ee6d04d65059682f0000165a298d65055ae834e6b2bb9acdb9acaee6b36e6b29dcd68b9aca3b9ad8e6b287735cf9acdc1200826b281dcd650003bd665b86b28077394dacdba9b1dd7816d58ea6fe64ca3ba9b0ee1ad17624817800ee71acee181ddc8842893a68, 0x1e67981e679801e6811800097e00016c80007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x76f53092adadb73fa7f5bbe779881944800003b3fcefa782c6762065896c9d21eca5dc24000ecff3c42c0680a20652f9fe77d3c1633b1032c7f3cbe24135b190000854f91a2e471b440000ed75bb6a28c487899888fc41de627cd0bde6223f1077989f342f798854844ef3179a82de620db919de63e04f97988281473bccb749c1e62082b1e779a5b92bf9881cf87cef386b226e6206c79f9de7fa63899881a317f3bd3a8c403479da1ddd28096eca2400003b3fcef310328900000767f9de6206513d9fe86687558740680a20652f9fe77988194659fe7b4c7e837903289767fa54e1a6113edcaa819456cff43343aa88606513d9feb2706c8eda239c6142f57988194480000767f9de620651200000ecff3bcc40ca2400001d9feee181f7a6865123b3fcefa782c6762065887f9de627cd0bde6215211596c2843ac19449d9fe77b6217bc188197fc1c70f76572a1fcd7708c2eb0, 0x3cc7980f379803cc811800097e00044580007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0xf30798f307980f30811800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85, 0x20003f1c00000000080000000000000001000001000000000020008000000000000400000400000000008008000000000000100200000000000002000200000040000000100000001000000004000000040000000080000001000000001000000040000000020000001000000000400000040000000008000001000000000100000040003c0000100000000000000004000000000000000080000000008000001000004000000000020000000001000000400004000000000008000100000000000100007e3e00000000100000000000000004000000000000000080000000000000001000100000000000020000020000000000400020000000000008000004000000000100120900807fff7be77d72e, 0x1e607987987981e60811800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85, 0x80040020000020010800000100000800108000400220000000280000000600000002000440020000400010004400000004000400044002000030000000200010000200010000fa727, 0x40020000100100000200600000400c0008000200020000800080001000200002000040002000100008008000010021000020040000020100000080400000100180000204210e6426, 0x80048020000020010800080100000800108000400260000000280000000600000002000440024000400010004400000004000400044002400030000000200010000200010000fa727, 0x3cc79825ff9803cc811800097e00053880007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x798007b660079f9800811800097e03cc798000798408c0012fc0003cc3cc0b640007983cc088b4497685, 574503453231584, 572304396388832, 572304396454368, 46737872194016, 431567310948832, 46737872194016, 9354443229664, 290829688375776, 0x40101004040100001000040000420010a9a2, 150092065802720, 150092065802720, 290829688375776, 290829688375776, 290829688375776, 9354443229664, 572304396454368, 46737872128480, 431567310948832, 46737872128480, 9354443229664, 84121301027296, 290829688375776, 84121301027296, 150092065802720, 0x1000000101004040100001000040400410010a9a2, 150092065802720, 290829688375776, 290829688375776, 290829688375776, 9354443229664, 0x10000501004040100001000040080400010a9a2, 431567310948832, 0x20000901004040100001000040080400010a9a2, 9354443229664, 290829688375776, 150092065802720, 0x8000040100000800200001000200001080000000a0000000280004000200000002000110000000500000001400000004400008004000100010000200010000200008002441a3b27, 150092065802720, 290829688375776, 290829688375776, 290829688375776, 9354443229664, 46737872128480, 431567310948832, 46737872128480, 9354443229664, 84121301027296, 290829688375776, 84121301027296, 0x40101004040100001000040800420010a9a2, 150092065802720, 150092065802720, 290829688375776, 290829688375776, 290829688375776, 9354443229664, 46737871899104, 46737871899104, 9354442967520, 79723187210720, 290829688375776, 79723187210720, 290829688375776, 290829688375776, 290829688375776, 9354442967520] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_4 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 0, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [576702510533088] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_5 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 0, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [572304665348576] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_6 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 1, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [576702510533088] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_7 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨1, 1, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_8 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 0, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [572304531130848] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_9 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 0, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_10 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 1, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [572304531130848] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_11 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨2, 1, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_12 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 0, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [572304665348576] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_13 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 0, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [48937331853792, 220461078186464, 431567176862176, 220461078186464, 0x8101004040100801000040000420010a9a2, 150092199823840, 431567176731104, 150092199823840, 431567176600032, 0x2040040900584008080811000220918402055e3, 431567176600032, 0x799e601e679801e681181e61e60079f980798f30f3408c3cc03cc000f6cfea60f3004c2cc1e60f6145, 431567176731104, 431567176731104, 431567176731104, 48937331853792, 541518540605920, 541518540605920, 290829688375776, 290829688179168, 290829688375776, 290829688179168, 0x10004000040080000100100000400108000040020000800080000100200001000080000009000100002000400002000000200804000010010000020000008020004004209a3b27, 0x798f301e63cc03cc811803cde604bf7980798798f301e63ccf6cc001ed9800f4e7024e9cc3cc1e98c5, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 79723590322656, 290829688637920, 79723590322656, 150092200282592, 150092200282592, 290829688637920, 290829688637920, 290829688637920, 9354711927264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_14 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 1, false⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [572304665348576] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_1_15 : checkTree 3 ((baseTable 1 0 1).set 1 1 ⟨3, 1, true⟩) 103 ⟨1, [1, 1], 1, []⟩ 4 [46737871899104, 0x14400501004040100201008440a80408010a9a2, 46737871899104, 46737871899104, 0x1ed9800b862c025f87981e61e607987980f3000f3f3003cfcde711d9803cc7980f31e603cc3de2ab04, 0x10400501004040100801020440080420010a9a2, 0x1f53000ba48c025f87981e61e607987980f3001e6f30079bcde804d980f307983cc1e607983dd37b04, 46738006215136, 46738006215136, 0x10400501004040100011000441000400410a9a2, 46738140563936, 0x25f8000981cc025f87981e61e607987980f311160f344583cd117ed9807987981e61ea45803dd37b04, 46738140563936, 46737871899104, 0x1e67981e679801e681180f31e600016c80f307980011163cc0798003cc0b640007983cc07983cc2a85, 0x8000000101000000207fc001e40f0008000040020000800080001000200002000000000400000008008000010021fe002000000800400010008000020010000040020421086426, 0x3b9b059acaee6c166b283b9b059aca03b9b059aca03b9b068935287735cf9aca1dcd73e6b287735cf9aca000ef599328773597b9aca0007823ff9f35943b9acbdcd68b9ad1735943b9aca00077360bacc9b58711a0001ddc4bb9f3597b9aca000077360b3d07597bb8dfd0bc9, 0x1e67981e679801e681180f31e600044580f307980001e63cc0798003cc03cc1e60003cc1e600002a85, 0x3ccf300f33cc01e6811803cde60904f980f30798f303cc3cc8118001e9cc007b67024e9cc3cc1e8ea5, 0x1e67981e679801e681180f31e600044580f307980001e63cc0798003cc03cc1e60003cc1e600002a85, 46737871899104, 0x7980001e6798044587981e61e607987980f300000f33cc03cc0079f9800007a73001e679803dd37b04, 46737871899104, 46737871899104, 0x79f9802251f8044587981e61e607987980f3000f3f3003cfcde76cf9803cc7980f31e603cc3de2ab04, 0x95ae1010452c0408c7981e61e603cc7980f3386793322a59e6003d3a617087a0a960f4e6003d4ad164, 0x7a7300227058044587981e61e607987980f3003ccf300f33cdea45f980f307983cc1e607983dd37b04, 0x20400901004040100001000840000440010a9a2, 46738006215136, 46738006215136, 46738140563936, 0x7a7300227058044587981e61e607987980f3003ccf300f33cdea45f980f307983cc1f1dd803dd37b04, 46738140563936, 46737871899104, 46737871899104, 46737871899104, 9354442967520, 9354443033056, 9354443229664, 9354443033056, 0x798f301e63cc03cc811803cde6088b7980f30f30f303cc3ccfa98003d39800f4e7026cfcc3cc1e98c5, 9354443229664, 9354443229664, 9354443229664, 9354442967520, 290829688637920, 0x3cc0000f708c01ed987981e61e607987980f300000f300003cde9cc79f98007b66001ed98003dd37b04, 290829688637920, 290829688637920, 290829688637920, 9354443491808] = some [] := by
  decide +kernel

private theorem solve_1_0_1 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 0 1)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 0 1) (q1 := 1) (a1 := 1) (rem1 := 103) (cur1 := ⟨1, [1, 1], 1, []⟩) (step1 := 4) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_0_1_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_1_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_1_0_2 : checkTree 4 (baseTable 1 0 2) 107 startPos 0 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_0 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 0, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [51136422218208] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_1 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 0, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [224859258915296, 431567445297632, 224859258915296, 224858755598816, 0x4008101004040100001008040000400010a9a2, 224858755598816, 150091931322848, 150091998497248, 0x804008101004040100801020040800420010a9a2, 150091998497248, 0x804008101004040100801020040800420010a9a2, 0x804008101004040100801020040800420010a9a2, 150092468259296, 431566941915616, 431567310948832, 431566941915616, 431567310948832, 431566975535584, 431567176731104, 431566975535584, 431567042513376, 0x24000481000740002209c0400808900102011e3, 431567042513376, 0x8118002046000204679800111600267180003db3097e3cfcc00f300798f6ea603db30003cde6142045, 431567176731104, 431567176731104, 431567176731104, 0x2400048100074000280c42000808c10110081e3, 150092468259296, 0x213ac7a7980f3007a7307981e61e601e67980f30007a730007a73003d39f980079800008118003d433844, 0x8400000108000000210000000210008000000060000000880000008200000001000800080010000400020400000020002000100020000410000001000240004000400020a3b27, 0x81180020460002046798008a96002e0980005b20f4e6003cc000000f30f6cc001e6000079800003b65, 0x408c0010230002046798007b6600118f80006319c501e64cb1e0c00f30f7cb1a7df2c697a73079b8c5, 0x2400048100054000280c41001008c18210081e3, 0x2400048100054000280c42001008c10210081e3, 431567445035488, 431567445035488, 431567445166560, 431567445166560, 431567445166560] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_2 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 1, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [51136422218208] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_3 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨0, 1, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [0x1e6f300b641e617caa981e61e607987980f31e600f379803cde6007980079f9801e7e60079bdd37b04, 0x3ea60011160003ea679800097e000445800097e00016c83cc1e60003cc0b6400088b00007983cc2a85, 0x799e60222c1e617d9d981e61e607987980f31e600f379803cde60079801e67980799e600f33dd74704, 51135918410208, 0x1004040100001008040000400010a9a2, 51135918410208, 558349945312, 84121300830688, 282033595353568, 84121300830688, 282033595353568, 558349945312, 282033595353568, 558349945312, 51135918442976, 150092065606112, 51135918442976, 558350010848, 84121300830688, 282033595156960, 84121300830688, 150092065606112, 150092065606112, 0x3cc1e60f307981e61e607987980f31e600f379803cc000079803cc7980f31e603cc3dd37b04, 282033595156960, 558350010848, 282033595156960, 558350010848, 51135918705120, 431567310948832, 51135918705120, 558350207456, 282033595353568, 150092065802720, 150092065802720, 0x44580011160003ea679800097e001ed980007a73097e3cfcc00f301e60f6ea603db30003cde6132d45, 282033595353568, 558350207456, 282033595353568, 558350207456, 51135918442976, 150092065606112, 51135918442976, 558350010848, 84121300830688, 282033595156960, 84121300830688, 150092065606112, 150092065606112, 282033595156960, 558350010848, 282033595156960, 558350010848, 0x408c001f530003ea6798003ea60022a580007980f307983cfcc0001e607d4c003db300079800002ea5, 0x108000000880000002080000004100080000000a00000040800000112000000020010002000101000000104030000200040001040000008000200020402c0004000800040adca7, 0x81180011160003ea6798008a96000fa9800097e0f4e6003cc000000f30f6cc001e6000079800003b65, 0x2400088100054000480c41001008c10210081e3, 0x2400088100054000480c42001008c10210081e3, 51135918639584, 431567310948832, 51135918639584, 558350207456, 84121301027296, 282033595353568, 84121301027296, 150092065802720, 150092065802720, 282033595353568, 558350207456, 282033595353568, 558350207456, 0x10104007310020401000108004400802660109922, 431567310948832, 0x1e6f2f8680003cc01e607981e61e601e67980f30007a730007a73003d3a72c347981e607980003d433844, 558349945312, 282033595091424, 150092065802720, 150092065802720, 282033595091424, 558349945312, 282033595091424, 558349945312, 0x3cc1e60f307981e61e607987980f31e600f379803cde60079bcc007a73001e7e6003dd37b04, 0x80066aa8000080200000200080000800008000200020000200080000800200002000000402000001002000002008000002020080060020000080020000200080000000201110fbb26, 0x1004040100001008040000400010a9a2, 0x1e6f2f8680003cc01e607981e61e601e67980f30007a730007a73003d39f9b52f9800007980003d433844, 558349945312, 282033595353568, 0x1ecc32340001e600f3007981e61e601e67980f3003ccf3003ccf301e679fb2947981e607980003d8f2844, 282033595353568, 558349945312, 282033595353568, 558349945312] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_4 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 0, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [84121771051488] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_5 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 0, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [365596244445664, 431567109392864, 282033729702368, 431567109392864, 0x800020001004040100001008040000400010a9a2, 282033460939232, 282033461135840, 282033460939232, 282033729440224, 0x840010810005c000802990040220980402015e3, 282033729440224, 0x3d39800f4e6000f4e6798008a9600016c8001e608a204c222c0001e60fa9c08c1e607983cc1e60f6c85, 282033461135840, 282033460873696, 282033461135840, 282033461135840, 365596244445664, 365596243954144, 365596243954144, 282033326655968, 282033326721504, 282033595353568, 282033326721504, 0x3d39800f4e6000f4e6798007b6600025f8001e603db4e612fc0003cc1ed9c08c1e60f301e63cc229a05, 0x1e9cc007a73000f4e679800111600118f8001e6088b0002269b303cc1ed983cc1e702303cc3cc1f1245, 282033595353568, 282033326655968, 282033595353568, 282033595353568, 431566975666656, 282033595615712, 431566975666656, 282033461397984, 282033461397984, 282033595615712, 282033327180256, 282033595615712, 282033595615712] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_6 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 1, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [84121771051488] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_7 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨1, 1, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [0x1e6f300b641e617caa981e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x1e6798079bcc1e616c87981e61e607987980f30001f530007d4c001ed9bcc007a73001e679803dd37b04, 0x3cde6012fc1e617d9d981e61e607987980f30001f530007d4c001ed9801e67980799e600f33dd74704, 0x1e6f300b641e617caa981e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0xf37980408c1e61741f981e61e607987980f30001f530007d4c001ed9803cc7980f31e603cc3de2ab04, 0xf300003cc3cc1e60f307981e61e607987980f30001f530007d4c001ed9807987981e61e9cc003dd37b04, 0x1e6f3007d4c1e617bb7981e61e607987980f30001f530007d4c001ed980f307983cc1e607983dd37b04, 0xf379803cfcc1e616c87981e61e607987980f30001f530007d4c001ed987980799e601e63cc03dd37b04, 0x3cc1e60f307981e61e607987980f30001f530007d4c001ed9f98007b66001e600003dd37b04, 0x100100000410400801041002004184008000040020000800080001000200002000001000400004008000010010001e4002000000800400002008000008010000020020421086426, 0x1e7e6007b66001e7e6798003ea60004458003cc01e60f3222c0001e63cc0b640007980f307983cc2a85, 0x2001000010108008000400020001cc008000100020000800080001000200002000002001000010008000020010001800020000020010000100080000200100000400204210c6426, 0x1e9cc00f3f3001e7e679800097e0020bf8003cc04bf00012fd6c81e61e60f30f3088b5b20f30f30a825, 0x1e7e6007b66001e7e6798003ea60004458003cc01e6000222c0001e63cc03cc1e60003cc1e600002a85, 0x1e9cc007b66001e7e6798003ea60013758003cc0408fcc222cf301e63ea64bf2d9960d0b30f316cade5, 0x8400208100054001002c10040480e41010081e3, 0x8400208100054001002c10040480c42010081e3, 0x1e6f300b641e617caa981e61e607987980f30007a73001e9cc003d3980079f9801e7e60079bdd37b04, 0x3cc3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007a73001e679803dd37b04, 0x799e60222c1e617d9d981e61e607987980f30007a73001e9cc003d39801e67980799e600f33dd74704, 0x3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007980001e601e63dd37b04, 0xf37980408c1e61741f981e61e607987980f30007a73001e9cc003d39803cc7980f31e603cc3de2ab04, 0x3ccf300f6cc1e617bb7981e61e607987980f30007a73001e9cc003d3980f307983cc1e9cc003dd37b04, 0x3ccf300f6cc1e617bb7981e61e607987980f30007a73001e9cc003d3980f307983cc1e607983dd37b04, 0x3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007980001ed98003dd37b04, 0x1e6798079bcc1e616c87981e61e607987980f30007a73001e9cc003d3987980799e601e63cc03dd37b04, 0xf300003cc3cc1e60f307981e61e607987980f30007a73001e9cc003d39bcc007a73001e7e6003dd37b04, 0x1e6f300b641e617caa981e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x799e60222c1e617d9d981e61e607987980f30007a73001e9cc0079f9801e67980799e600f33dd74704, 0x3cc1e60f307981e61e607987980f300000f300003cc000079800007980001e600003dd37b04, 0x3cc1e60f307981e61e607987980f300000f300003cc000079803cc7980f31e603cc3dd37b04, 0x3cc1e60f307981e61e607987980f300000f300003cc000079800007980001e9cc003dd37b04, 0x3cc1e60f307981e61e607987980f300000f300003cc00007980f307983cc1e607983dd37b04, 0x3cfcc00f3f3001e7e67980011160022a58003cc088b0002269b303cc3d3983cc1e702303cc3cc1f1245, 0x8400208100054001002c10080480c41010081e3, 0x3cc1e60f307981e61e607987980f300000f300003cc000079bcc007a73001e7e6003dd37b04, 0x8400208100054001002c10080480c42010081e3, 0xf37980408c1e61741f981e61e607987980f3000f3f3003cfcc00f379f98007b66001ed98003de2ab04, 0x3cc1e60f307981e61e607987980f300000f300003ccf30079f98007b66001ed98003dd37b04, 0x3ccf300f6cc1e617bb7981e61e607987980f3003ccf300f33cc01e679f98007b66001ed98003dd37b04, 0x3cc1e60f307981e61e607987980f30f300f33cc03cc798079f98007b66001ed98003dd37b04] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_8 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 0, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [150092468718048] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_9 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 0, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_10 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 1, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [150092468718048] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_11 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨2, 1, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_12 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 0, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [282033864051168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_13 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 0, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_14 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 1, false⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [282033864051168] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0_3_15 : checkTree 3 ((baseTable 1 0 3).set 3 1 ⟨3, 1, true⟩) 103 ⟨3, [1, 1], 1, []⟩ 4 [558887340512] = some [] := by
  decide +kernel

private theorem solve_1_0_3 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 0 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 0 3) (q1 := 3) (a1 := 1) (rem1 := 103) (cur1 := ⟨3, [1, 1], 1, []⟩) (step1 := 4) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_0_3_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_0_3_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_0 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨0, 0, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x10000c02030020401010008400400102004109922] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_1 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨0, 0, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x80000000200010000800040002000100008000200020000800080001000200002000800002002000008008000010020000020000000020000000080400000100180000204210e6426] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_2 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨0, 1, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x10000c02050020401010008400400102008109922] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_3 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨0, 1, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [564607848581600, 0x1000040001004040100001008040000400010a9a2, 564607848581600, 563508303366624, 565707393796576, 0x1000040001004040100001020040000400010a9a2, 565707393796576, 45638595414496, 45638595414496, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x1000000081004040100401010040000410010a9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 0x10400411004040100081008040080402010a9a2, 0x8101004040100801000040000420010a9a2, 0x20400811004040100081008040080402010a9a2, 558349945312, 282033326655968, 0x1e6001ed980079f98025f800097e0f3079800088b0f3222c3cc03cc001e612fc7983defc00f307be6605, 282033326655968, 558349945312, 282033326655968, 558349945312, 45638595414496, 0x8101004040100801020040000420010a9a2, 45638595414496, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x40101004040100801020040000420010a9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 35742722034144, 35742722034144, 558349945312, 70927094122976, 290829688375776, 70927094122976, 0x1e6001ed980079f98025f800097e0f307980008118f320463cc0798001e612fc7983db3000f307b6ce05, 290829688375776, 558349945312, 290829688375776, 558349945312] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_4 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨1, 0, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [564607848614368, 567906484160992, 564607848614368, 563508303432160, 565707393796576, 572304664889824, 565707393796576, 567906484160992, 0x1000040201004040101001000040040401010a9a2, 567906484160992, 0x10080601004040101001000440040401010a9a2, 0x201008201004040101001008040040401010a9a2, 0x20100a01004040101001000840040401010aba2, 0x40201004040101001000040040401010a9a2, 0x40201201004040101001001040040401010ada2, 0x80402201004040101001002040040401010a9a2, 0x100804201004040101001004040040401010b9a2, 0x201008201004040101001008040040401010a9a2, 0x804020201004040101001020040040401010a9a2, 572304664889824, 51136354650592, 150092199823840, 51136354650592, 558350010848, 84121636375008, 282033326721504, 84121636375008, 150092199823840, 0x1e6001ed980079f98025f800097e0f3079800088b0f3222c3cc03cc0026901cc7983defc97e007be6605, 150092199823840, 282033326721504, 558350010848, 282033326721504, 558350010848, 572304664889824, 37941812464096, 37941812464096, 558350010848, 70927094188512, 290829688179168, 70927094188512, 0x1e6001ed980079f98025f800097e0f307980008118f320463cc0798002671bcc7983db30798007b6ce05, 290829688179168, 558350010848, 290829688179168, 558350010848] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_5 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨1, 0, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x1e600016c83cc5b200016c80799e607987980f30001e9cc007d4c001ed9807981e61e61ecac983d1d26c4, 41240448272864, 145694019291616, 41240448272864, 145694019291616, 0x804020101004040100801008040800420010a9a2, 0x7980001e600007981e61e607987980f300000f300003cc1e6079800007a73001e9cc003dd37b04, 145694019291616, 145694019291616, 0x402010081004040100401008040c00420010e9a2, 0x1004040100001008040800420010a9a2, 0x804020101004040100801008040800420010a9a2, 0x1004040100001008040800420010a9a2, 0x1e600044583cc1e600044581e61e607987980f30007a73001e9cc003d3980f307983cc1e9cc003dd7c084, 36842267544032, 145694019291616, 36842267544032, 558350207456, 290829688375776, 0x40001004040100001000040000420010a9a2, 145694019291616, 145694019291616, 290829688375776, 558350207456, 290829688375776, 558350207456, 0x1e600007983cc1e600007981e61e607987980f300000f300003ccf30079800007980001e9cc003dd37b04, 41240414652896, 145694019291616, 41240414652896, 145694019291616, 77524298369504, 295227600669152, 77524298369504, 145694019291616, 145694019291616, 295227600669152, 435965089024480, 295227600669152, 41240414652896, 145694019291616, 41240414652896, 145694019291616, 77524298369504, 295227600669152, 77524298369504, 145694019291616, 145694019291616, 295227600669152, 435965089024480, 295227600669152, 45638595414496, 0x603008081004040100401010040400420010e9a2, 45638595414496, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x100804081004040100401010040400420010b9a2, 0x1e6001ed980079f98025f8007b660f307980079800f3000f6cc000000000f6cc003cc00003cc00003145, 0x201008081004040100401010040400420010a9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 0x8101004040100801000040000420010a9a2, 558350207456, 0x5a3e9d4ef009f9230b08f8fd8f08fe8ac23e66de11f336f0969b22cdc83b47847c738000168f08f8fd8f08f8fd8f09ad5ffc3f7fca09e11f49fe11f2827847d27f847c8a0f08fbb8e11f1fb1e11fd15847c8a0f08fbb8e11f1d9478487bb047c74e8f0948146a81408a800f9c89659bea9c23e66de11f2827847c7380000168f08fbb8e11f2827847c7923c23e93fc254c8c8f8e7b479847ce204fc91859b0b7c78e702d1e11f1ce000005a3d8cd42b8e700b478a2035be39c5a3c23e39c000002d1e6c2df1e39c05a47798f9d1862bb176c, 290829688375776, 0x100008001010ee000200038000400e00800008002000080008000100020000200001000080010000800020001003dc00020010000008100000080f77000101c00000204210a6426, 0x1e600007983cc0f37987981e61e607987980f30f300f33cc03ccf30079800007980001e9cc003dd37b04, 290829688375776, 558350207456, 290829688375776, 558350207456, 45638595414496, 0x8101004040100801020040000420010a9a2, 45638595414496, 290829688375776, 81922479163872, 290829688375776, 81922479163872, 0x40101004040100801020040000420010a9a2, 290829688375776, 290829688375776, 290829688375776, 9354711665120, 0x14080501004040100801020440890420010a9a2, 0x20100801004040100001000040000420010aba2, 558350207456, 73126117640672, 290829688375776, 73126117640672, 290829688375776, 558350207456, 290829688375776, 558350207456] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_6 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨1, 1, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [564607848614368, 567906484160992, 564607848614368, 563508303432160, 565707393796576, 572304664889824, 565707393796576, 567906484160992, 567906484160992, 572304664889824, 51136354650592, 150092199823840, 51136354650592, 558350010848, 84121636375008, 282033326721504, 84121636375008, 150092199823840, 150092199823840, 282033326721504, 558350010848, 282033326721504, 558350010848, 572304664889824, 37941812464096, 37941812464096, 558350010848, 70927094188512, 290829688179168, 70927094188512, 290829688179168, 558350010848, 290829688179168, 558350010848] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_7 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨1, 1, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x1e600007983cc1e600044581e61e607987980f30007a73001e9cc003d39800007980001ed98003dd37b04, 0x1e600081183ce04600081180799e607987980f3000f33cc03cfcc00f379803cc1e60f31ed9bcc3e2049c4, 0x7983cc01e60007981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x798000222c0003cc07981e61e607987980f300000f300003ccf30079800007980799ed98003dd37b04, 0x7983cc00000007981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0xfa9800408c000fa987981e61e607987980f30f300f33cc03ccf30079803cc7980f31ed98003dd37b04, 0x3cc0f300007981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x3cc0000f6cc001e6007981e61e607987980f300000f300003ccf30079800007983cc1ed98003dd37b04, 0x3cc1e600007981e61e607987980f300000f300003ccf30079800007980001ed98003dd37b04, 0x3cc1e60f33cc03cc1e67981e61e607987980f303cc0f30f303ccf300798f30079bcc01ed98003e103b04, 0x3cc00222c0007d4c0025f8003ea601e6798003cc0f4e600f6cc000f31e607d4c001e6079879fb6a1e645, 0xf307983cc3cc07987987981e61e607987980f30f300f33cc03ccf30079bcc007a73001ed98003dd37b04, 0x79800204600081180025f8003ea603cc798003cc0f6cc00f6cc000f31e607d4c001e607987a74edea645, 0x1e6001ed983cc1e6001ed981e61e607987980f3003ccf300f33cc01e67980f307983cc1ed98003dd74704, 0x7981e6222c0003ea67981e61e607987980f303cc0f30f303cc3cc079800f379803cded98003dd783c4, 0x3cc1e688b44583cc1e67980799e607987980f303cc03ccf303cc3cc0798f3001e9cc01ee8b003d1d26c4, 0xf4e6004105800f4e67980799e607987980f303cc03ccf303cc3cc079803cc1e60f31ed9bcc3d1d26c4, 0x3cc1e60f33cc0f301e67981e61e607987980f303cc0f30f303cc3cc079bcc007a73001ed98003e103b04, 0xf4e600f745801e7e67980799e607987980f303cc03ccf303cc3cc079807981e61e61ed9f983d1d26c4, 0x3cc1e60f344583cc1e67980799e607987980f303cc03ccf303cc3cc0798f3001e9cc01ee8b003d1d26c4, 0x3cc7983cc5b2079897e7980799e607987980f303cc03ccf303cc3cc0799e6001ed9801ef7e003e1026c4, 0x80080000300200000c008000038420800004002000080008000100020000200000100040000400800001001003084002000010000400040008080108010200400020421086426, 0x1e61e61e607981e625f8003ea6000fa98003cfcc7983cc3cc03cc798007d4c001e600f379803cc2a85, 0x10008000110080000240100000400e08000080020000800080001000200002000001000800010008000020010021c00020000100008001000080802000102000000204210a6426, 0x3cc1e61e60f303cc25f8003ea6002e0980079f98f301e64bf03cc3cc007980f33db35b27980f30a825, 0xf301e6f300798f3025f8003ea601e6798003cfcc007d4c3cc03cc798007d4c001e6079879fb7911a45, 0x1e6000079800025f8003ea60000798003cfcc0003cc3cc03cc798007d4c001e6000079800002a85, 0x798002046000f6cc0025f80f31e605e00980079f98f301e653883cc3cc007a73003e0e2007a7307a2825, 0xf3000408c000fa980025f81e61e607b6d980079f98f301e66a503cc3cc00f4e6003e694007b660f3b245, 0x7983cc222c00044587981e61e607987980f30f300f33cc03cc798079801e67980799ed98003dd7c084, 0x3d39800f6cc001ed987981e61e607987980f30f300f33cc03cc79807980f307983cc1ed98003dd37b04, 0x3cc1e607987981e61e607987980f30f300f33cc03cc798079800007980001ed98003dd37b04, 0x3cc1e60f33cc03cc7987981e61e607987980f30f300f33cc03cc7980798f30079bcc01ed98003e103b04, 0x3cc00222c0007d4c0025f8003ea601e6798003cc1e7e60f33cc001e7e6007d4c001e7e60079f983d2745, 0xf307983cc3cc07987987981e61e607987980f30f300f33cc03cc798079bcc007a73001ed98003dd37b04, 0xf3000408c000fa980025f81e61e607b6d98007a730f303db8b2003d39800f4e6003e2c8007b660f3b245, 0xf3000482400102300025f85b21e607b6d98007a730f303cc5b2079879800f4e6003e2c8007b660f3b245, 0x7983cc1e60f303cc25f8007b66001ed98007a730f303cc5b2079879800f300f33db33cc7980f30b245, 0x7984459e60f3079825f83d3b66001ed98007a730f303cc5b2079879800f300f33db33cc7980f30b245, 0xf301e6f300798f3025f8003ea603cc798003d39801e7e63cc07983cc007d4c001e61e607a7a9fdb345, 0x4458000f3000025f83cc1e6001ed98007a730f303cc5b2079879800f300003db3000798000038c5, 0x1e6000079800025f8003ea60000798003d3980001e63cc07983cc007d4c001e6000079800002a85, 0x798002046000f6cc0025f80f31e605e00980079f98f303cc71e87983cc007a73003e0e2007a7307a2825, 0xf3000409b300f33cc025f81e61e607b6d98007a730f303cc5b2079879800f4e6003e2e6607b660f3b245, 0xf3000408c000fa980025f81e61e607b6d98007a730f303cc5b2079879800f4e6003e2c8007b660f3b245] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_8 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨2, 0, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_9 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨2, 0, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_10 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨2, 1, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_11 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨2, 1, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_12 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨3, 0, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x100806030020401010008400404002100109922, 0x1001008201004040101001040040400410010a9a2, 0x20100a01004040101001040040400410010aba2, 36842267478496, 145694019291616, 36842267478496, 558350207456, 73126184749536, 290829688375776, 73126184749536, 145694019291616, 145694019291616, 290829688375776, 558350207456, 290829688375776, 558350207456, 0x40201201004040101001040040400410010ada2, 0x1004020201004040101001040040400410010a9a2, 0x404022110020401010008400404002100109922, 0x1008042210020401010008400404002100109922, 0x1000000201004040101001040040400410010a9a2, 0x201008201004040101001040040400410010a9a2, 291928965122528, 295227869104608, 291928965122528, 290829688375776, 293028510304736, 290829688375776, 293028510304736, 295227600669152, 295227600669152, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 544816639511008, 435965357459936, 544816639511008, 558350207456, 508532789348832, 290829688375776, 508532789348832, 435965089024480, 435965089024480, 290829688375776, 558350207456, 290829688375776, 558350207456, 0x4040203010020401010008400404002100109922, 291928965122528, 0x1004040100001008040400410010a9a2, 291928965122528, 558350207456, 73126184749536, 9354711665120, 73126184749536, 9354711665120, 558350207456, 9354711665120, 558350207456] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_13 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨3, 0, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [36842267281888, 41240448272864, 36842267281888, 35742722099680, 0x1e67980b65e601e681180799e607987980f3000f33cc03cfcc00f379807981e61e61eddc583e2049c4, 0x10000401004040100001020040080400010a9a2, 0x1e7e600b640001e7ed981e61e607987980f3003ccf300f33cc01e679807987981e61ee11803dd74704, 41240414718432, 41240414718432, 0x12080481002040100400810040080212010d922, 0x1e6f300b640001e6fa981e61e607987980f3001e6f30079bce046079807987981e61ee11803dd37b04, 0x25f800097e3cc25f87981e61e607987980f30f300f33cc03cc798079807987981e61e9d3983dd37b04, 0x10000401004040100001000040080400010a9a2, 181977802410464, 145694019291616, 181977802410464, 145694019291616, 0x200020000200080002000200002000280000400200004000800004002000040008801c0002000000010001400002000000120005400420010000200000004200010000801f6727, 0x8001004040100001020040800400010a9a2, 0x20002000020008000200008000200028000040020000400080000400200004000800040002000000010800c00002000000120004000020010000200004004200010000801f6327, 145694019291616, 145694019291616, 0x603008081004040100401010040c00430010e9a2, 0x8101004040100801000040800400010a9a2, 0x8101004040100801020040800400010a9a2, 36842267281888, 41240448272864, 36842267281888, 35742722099680, 0x1e6798222de603cc81180799e607987980f3000f33cc03cfcc00f379803cc1e63cc1eddc583e2049c4, 0x20000801004040100001020040080400010a9a2, 0x799e60222c0003cded981e61e607987980f3003ccf300f33cc01e67980f307983cc1ee11803dd74704, 41240414718432, 41240414718432, 0x12100881002040100400810040040213010ff22, 0x799e60222c0003cded981e61e607987980f3003ccf300f33ce04607980f307983cc1ee11803dd74704, 0x8118002046f3044587981e61e607987980f30f300f33cc03cc79807980f307983cc1e9db303dd37b04, 0x799e60222c0003cded981e61e607987980f3003ccf300f33cde9cc7980f307983cc1ee11803dd74704, 36842267281888, 145694019291616, 36842267281888, 558349945312, 290829688375776, 145694019291616, 145694019291616, 290829688375776, 558349945312, 290829688375776, 558349945312, 0x800020001004040100001008040000400010a9a2, 282033326655968, 290829688375776, 0x2000100010010800020043001800000c08000100020000800080001000200002000002001000010008000020010000040020020000010100000080860000103980000204210c6426, 0x804020021004040100101004040800420010a9a2, 0x804020041004040100201008040800420010a9a2, 0x1e601e67980f30f3025f803cde60538f980f300f3f30079bcfccf300f4e63cc07990230f303cc1e8ea5, 290829688375776, 282033326655968, 290829688375776, 290829688375776, 0x3cc03ccf300f31e6025f800111603d04580f300088b00023269803cde7e60f3079931e3b3000faa3245, 0x3cc03ccf300f31e6025f803cde604bf7980f301e6f30079bd398f301e7e63cc07990230f303cc1e98c5, 0x1e601e6f300f31e6025f80001e603cc7980f30000f301e63d39f9801e7e60079f98f4e6f30000002ea5, 146793430321632, 145694019291616, 146793430321632, 145694019291616, 0x80040002000040002800400020000400028000600020000800080001000200004000004040020004000020020400200020000240006028040018000200010140200040002029faf27, 145694019291616, 145694019291616, 0x100804081004040100401010040800430010b9a2, 0x2b3fb2b3fb0164cd6c0000002df3ab0000000acfec0acfec059335b0000000acfec0acfec00d83e700acfec0acfec081bf102b3fb0159fd80acfec02b3fb02b3fb00acfec0acfec00567f602b3fb159fd95f65760567f60159fd8159fd800acfec567f656aa9fb159fd8002b3fb0000056aa9fb159fd80567f600000057d95d8159fd95aaa7ec81bf1002b3fb0000015a28bfb2b3fb0159fdaff410712b, 0x1e60f3079c08c0f3f307981e61e607987980f31e600f379803cde60079bcc007a73001f164003dd37b04, 0x168f08fb76cd041956973f75c000b5e13856c6700005d0e0502be8f0f66d2addda39c002d23b5b40c39c001694acbb2539c006583a8603c9e11f49fe11f2827847d27f847ca09e11f49fe11f1e48f09042e847c74e8f09260511f1e48f09042e847c74e8f08f8e700b479b0b7c78e702d1e6c2df1e39c0b479b0b7c78e70168f14406b7c7382d1e1d39527c7382d1ec66a15c73802d1ec66b5dadba09d975c82553fb333c3baec11f336f08f99b7847c73da3c243dd823e4507847ccdbc23e3a74784d6afa3e4507847ccdbefb6b54dffa60458c, 0x400010001004040100001008040000400010a9a2, 0x400110005004040100021000840020402010aba2, 282033326655968, 0x3cc007a733cde9cc0081180799e607987980f3000f33cc03cfcc00f379803cc1e60f31edd88c3e2049c4, 290829688375776, 0x3cc01e6f33cc03cc01ed981e61e607987980f3003ccf300f33cc01e67980f307983cc1ee11803dd74704, 290829688375776, 282033326655968, 290829688375776, 290829688375776, 0xd6566b2b0404120280202010100040000480002000200002000800010002000020000004020000010020000020100000020200d6560020040400020020200100004000201212fbd26, 0x1004040100001008040000400010a9a2, 0xf7777bbb8404120220202010100040000480002000200002000800010002000020000004020000004020000020100000040200f7770020040400020020200100004000201212fbd26, 558349945312, 290829688375776, 0x20000002020000008200000008200000028000040020000400080000400200004000800040002000010000800400002000100020004000020010000200004000200010000801f6327, 0x200210020401001008040400002200109922, 0x20041004040100201008040000420010a9a2, 290829688375776, 558349945312, 290829688375776, 558349945312, 0x1dcd684de977c8d0a001fadf4fca001e08ffca0001e08ffca000861c46bb9acdb9aca7735a2e6b287735cf9aca7735a2e6b28773594003ba23d59400ee7a0eb2803b9bb86b2803ba9b0b28003ba9b25974ba08806b28fd51f84d653b9acbdcd650ee6d04d653b9acbddcc3ecd0a368, 0x800020001004040100001008040000400010a9a2, 0x800120005004040100021000840020402010aba2, 282033326655968, 290829688375776, 0x804020021004040100101004040800420010a9a2, 0x804020041004040100201008040800420010a9a2, 290829688375776, 282033326655968, 290829688375776, 290829688375776, 0xd6566b2b0004100080002000100040000480002000200002000800010002000020000004020000010020000020100000020200d6560020000400020020000100004000201212fbd26, 0x1004040100001008040000400010a9a2, 0x100005004040100021000840000402010aba2, 558349945312, 9354711665120, 9354711665120, 558349945312, 9354711665120, 558349945312] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_14 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨3, 1, false⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [0x100806030020401010008400404002200109922, 0x4c2610020401010008400404002200109922, 0x10080a050020401010008400404002200109922, 0x402010020401010008400404002200109922, 0x40201201004040101001040040800420010ada2, 364496732555744, 435965357459936, 364496732555744, 290829688375776, 438164045171168, 290829688375776, 438164045171168, 295227600669152, 295227600669152, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 0x80402201004040101001040040800420010a9a2, 0x8040603030020401000108004404002200109922, 0x804040005004040100021000840800420010a9a2, 0x40001004040100001000040800420010a9a2, 0x40240009004040100041001040800420010ada2, 0x40001004040100001020040800420010a9a2, 0x80440011004040100081002040800420010a9a2, 0x403810020401004008200404002200109922, 0x1008042210020401010008400404002200109922, 0x1008082410020401010008400404002200109922, 291928965122528, 295227869104608, 291928965122528, 290829688375776, 293028510304736, 290829688375776, 293028510304736, 295227600669152, 295227600669152, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 544816639511008, 435965357459936, 544816639511008, 558350207456, 508532789348832, 290829688375776, 508532789348832, 435965089024480, 435965089024480, 290829688375776, 558350207456, 290829688375776, 558350207456, 0x804020201004040101001040040800420010a9a2, 291928965122528, 0x1004040100001008040800420010a9a2, 291928965122528, 558350207456, 73126184749536, 9354711665120, 73126184749536, 9354711665120, 558350207456, 9354711665120, 558350207456] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_0_15 : checkTree 3 ((baseTable 1 1 0).set 0 1 ⟨3, 1, true⟩) 103 ⟨0, [1, 1], 1, [1]⟩ 4 [36842267216352, 0x10000401004040100001008040000400010a9a2, 36842267216352, 35742722034144, 37941812464096, 0x10000401004040100001020040000400010a9a2, 37941812464096, 45638595152352, 0x10400411004040100081008040080402010a9a2, 45638595152352, 35742722034144, 0x1000100004000800010001000020002800010002000040008000380020000400000024000000110000800640008001000022000100010001c000200050000400040002004ceca7, 0x3cc3cc0f30f301e625f81e61e60b647981e60004bf00012fc7981e6222c1e60f31a941e61e60f3b245, 0x10000800040008000100010000200028000100020000400080003800200004000000140000000500008001400080004000210001000100014000200050000400040002004aeca7, 0x3cc3cc0f30f301e625f81e61e60b647981e600088b000222c7983cc222c1e60f316c81e61e60f3b245, 0x1e61e61e607981e625f80f31e603cc7980f303cc00408c3cc03cc003ea63cc07980011160f3079e745, 0x798000222c0004bf07981e61e607987980f31e600f379803cde60079800007980001ed98003dd37b04, 36842267216352, 0x1004040100001008040000400010a9a2, 36842267216352, 558349945312, 73126184552928, 290829688375776, 73126184552928, 290829688375776, 558349945312, 290829688375776, 558349945312, 72026639337952, 72026639337952, 70927094122976, 73126184552928, 0xf307984273e60fb199181e61e607987980f310323f3003cfccf30079bcc007a73001f167cc3de39e04, 73126184552928, 0xf30798408de6102307981e61e607987980f31e600f379803cc00f379803cc7980f31ed9bcc3de39e04, 81922479163872, 81922479163872, 70927094122976, 364496732654048, 0x804020101004040100801008040800420010a9a2, 364496732654048, 290829688375776, 290829688375776, 0xf307983cc5b20f300f37981e61e607987980f301e60f307983cc0f3079bcc007a73001f164003dd37b04, 0x1e601e67980f30f3025f803cde60cd0f981e600f3f30079bcfccf300f4e63cc0f310231e603cc1e8ea5, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 72026639337952, 0x80002001004040100001008040000400010a9a2, 72026639337952, 70927094122976, 73126184552928, 0x80002001004040100001020040000400010a9a2, 73126184552928, 81922479163872, 81922479163872, 70927094122976, 0x40000200100000800200001000400002800000022000000088000600320000400000044000000110000c006602010000008040002000100018080200040220400000084004eeca7, 0x1e601e6f300f31e6025f800097e0b684581e60004bf00025106403ccf4e60f30f316fb606000faa2825, 0x3cc03cc7980799e6025f86a51e600007980f31e60f5d9003cc000000f6cc3cc07980001e60000003b65, 0x3cc03ccf300f31e6025f803cde6088b7981e601e6f30079bd398f301e9cc3cc0f310231e603cc1e98c5, 0x3cc03ccf300f31e6025f80001e607987981e60000f303cc3d3a73001e9cc007a730f4e7e600000038c5, 291928965122528, 0x402010001004040100001008040400410010e9a2, 291928965122528, 290829688375776, 293028510370272, 290829688375776, 293028510370272, 0x3cc1e60f344583cc0f37981e61e607987980f301e60f307983cc0f30798f30079bcc01ee8b003e103b04, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 0x1004040100001008040000400010a9a2, 558349945312, 290829688375776, 0x20000002020000008200000008200000028000040020000a0008000040020000a000800040002000010000800400002000400040004000100010000100004000400010000801f6327, 0x8000000900000004200000010200000028000100020000d00080000400200004000480024002200110008000400010000800010004400080011000200004000400010000801a5d27, 290829688375776, 558349945312, 290829688375776, 558349945312, 0xf307983cc5b20798f307981e61e607987980f31e600f379803cde60079bcc007a73001f164003dd37b04, 1657895127520, 0x1004040100001008040000400010a9a2, 1657895127520, 558349945312, 73126184552928, 9354711402976, 73126184552928, 9354711402976, 558349945312, 9354711402976, 558349945312] = some [] := by
  decide +kernel

private theorem solve_1_1_0 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 1 0)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 1 0) (q1 := 0) (a1 := 1) (rem1 := 103) (cur1 := ⟨0, [1, 1], 1, [1]⟩) (step1 := 4) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_1_0_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_0_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_0 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 0, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x10000c02030020401000108004400102004109922, 0x1001040201004040100011000440a00408010a9a2, 0x1000140201004040100011000440020400810aba2, 0x10000c02030020401000108004400102004109922, 0x1000240201004040100011000440040401010ada2, 0x1004040201004040100011000440080420010a9a2, 0x10004402110020401000108004400402020109922, 0x10008402210020401000108004401002040109922, 0x1000040201004040100011000441000400010a9a2, 0x1001040201004040100011000440200408010a9a2, 0x10080601004040100011000441000400410a9a2, 0x20100a01004040100011000441000400810aba2, 0x40201201004040100011000441000401010ada2, 0x80420201004040100011000441000402010a9a2, 0x80402201004040100011000441000402010a9a2, 0x40201004040100011000441000400010a9a2, 0x100804201004040100011000441000404010b9a2, 0x201008201004040100011000441000408010a9a2, 0x804020201004040100011000441000420010a9a2, 0x10040403010020401000108004404002200109922] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_1 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 0, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x1e6000fa983cc1e60f307981e61e607987980f3001e6f30079bcc1e607980079f9801e7e60079bdd37b04, 0x80000000200010000800040002000100008000200020000800080001000200002000000002000000008004000010001800020000000020000000080400000100180000204210e6426, 0x1e6001ed983cc1e60f307981e61e607987980f3003ccf300f33cc1e6079801e67980799e600f33dd74704, 0x1e600007983cc1e60f307981e61e607987980f300000f300003cc1e6079800007980001e600003dd37b04, 0x1e600007983cc1e60f307981e61e607987980f300000f300003cc1e6079800007a73001e9cc003dd37b04, 0x1e60f30b640002d907981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd37b04, 0x7983cc222c0004bf07981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd7c084, 0xf30798408c00102307981e61e607987980f307980f31e603cc1e607981e607987981e61e603de39e04, 0x1e607983cc3cc0f30f307981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd37b04, 0x3cc1e60f6cc001f5307981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd74704, 0x1e60f3079bcc00f3f307981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd37b04, 0xf307983cc3cc0798f307981e61e607987980f307980f31e603cc1e607981e607987981e61e603dd37b04, 0x1e60f30b640002d907981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, 0xf307983cc3cc01e6f307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, 0x7983cc222c0004bf07981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd7c084, 0xf30798408c00102307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03de39e04, 0x3cc3cc0f30f307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, 0x3cc1e60f6cc001f5307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd74704, 0x7983cc1e60f307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, 0x1e60f3079bcc00f3f307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, 0xf307983cc3cc0798f307981e61e607987980f30f300f33cc03cc1e607987980799e601e63cc03dd37b04, 0x80080001000200002000800002002080000001200000004800024002000000040000a0000001000010002400000002800008000400100010000200024000200000010000a3b27, 0x1000080010100e000204010000410000800008002000080008000100020000200010000080100000800f000010001c000200010000080100000800200001021c0000204210a6426, 0xfa98007980000fa983cc1e600025f80007984bf00014e200025f81e61e60f31a941e60000002ea5, 0x15a203030d5c05684c7f600000acfec0567f6056880c0c357015a203030d5c002b962f602b3fb00acfec0acfec00567f62b3fb000acfecacfec00acfec2b3fb00159fd8acfec002b3fb456061abab3fb002b3fb015a01d6061ab82b3fc59fd8002b3ff56061ab8567f602b3fb00ad0316061ab80acfec2b3fb00056c4c061ab800ae144186ae00acfecacfec0015aaa7ec000002b452388e077961ea] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_2 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 1, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x10000c02030020401000108008400102004109922, 0x1004040201004040100021000840800408010a9a2, 0x10000c02050020401000108008400102008109922, 0x1000040201004040100021000840000400810a9a2, 0x1000240201004040100021000840040401010ada2, 0x1000440201004040100021000840080420010a9a2, 0x1000440201004040100021000840080402010a9a2, 0x10000402010020401000108008400002400109922, 0x10008402210020401000108008401002040109922, 0x10008402410020401000108008401002080109922, 0x104007310020401000108008400802660109922, 0x3bcec7a7980f308127307981e61e601e67980f30007a730007a73003d3a63d0079f98008118003d433844, 0x20400a01004040100021000840080448010a9a2, 0x1e6f2f8e18003cc02d907981e61e601e67980f30007a730007a73003d3a72c347981e608118003d433844, 0x41001201004040100021000840200460010a9a2, 0x81020201004040100021000840200460010a9a2, 0x408023e100204010001080084010027c0109922, 0x1040043010020401000108008408002600109922, 0x204008201004040100021000840800460010a9a2, 0x4000202010020401000108008400002400109922, 0x1004040201004040100021000840800420010a9a2, 0x10000a010020401000108008400002400109922, 0x40101201004040100021000840020440810aba2, 0x805202010040401000210008400a0442810aba2, 0x40082207002040100010800840010240c109922, 0x804020201004040100021000840800460010a9a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_3 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨0, 1, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x10000c02030020401000108004400102004109922, 0x76f285c37ff449a185679fe7798819448000076f285c37ff449a18567aeb76d44dd512240076baddb5137544890001d9ff6497bd6088ca2b6baddb513754489001daeb76d44dd512240000b1bf6cd9327199779888fc41de627cd0bde6223f1077989f342f798854844ef3179a82de620db919de63e04f979888fc41de627cd0bde620a051cef32dd27079881cf87cef386b226e6206c79f9de7fa63899881a317f3bd3a8c402dfedf7b47628272ca2400003b3fcef310328900000767f9de6206513d9fe866875510c0ca2b67facb61423b00b19d88194be7f9de6206512767fa54e1a6113edcaa819456cff43343aa88606513d9feb10c70440f9bd0e044e77988194480000767f9de620651200000ecff3bcc40ca2400001d9fe77b6217bc1881b1e7e9538690dd019448ecff3be9e0b19d8819534ff596c2843ac19449d9fe77b6217bc188197fc1c70f58b742a6456d32510b0, 0x1e6f301e63cc01e6fa9800097e00016c80007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x40000000110000000240000000500008000200020000800080001000200002000000002000001008008000010020010020000000020000000080400000100180000204210e6426, 0x3ccf300f33cc03ccfa9800097e00044580007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x3b9aca000001e449a94003bb897650001e449a9400079126a5ee6b2bb9acdb9aca1dcd73e6b2bb9acdb9aca3b9ad8e6b2877359400000773594000003b9aca3b9b4136826b28077394de83ad8e6b2800000ee6c166b2807735940000ee88f565000ee6fd017c81deb6ef56544e8, 0xf30f30f303cc0f30fa9800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85, 0x400000001010000002040000004100008000200020000800080001000200002000000002000010008008000010020100020000000020000000080400000100180000204210e6426, 0x1e60f307983cc1e60fa9800097e00025f80007983cc3cc12fc0003cc3cc0b640007983cc07983cc2a85, 0x3ccf3025fbcc03ccfa9800097e00053880007983cc0f312fc0003cc3cc0b640007983cc07983cc2a85, 0x1000140201004040100021000840020400810aba2, 0x10000402010020401000008000400002000109922, 0x10000402010020401000008000400402010109922, 0x14000601004040100011000440080420010a9a2, 0x8201004040100001000040000420010a9a2, 0x20400a01004040100021000840080420010a9a2, 0x2010020401000008000400002300109922, 0x20201004040100001000040000420010a9a2, 0x40201004040100001000040000420010a9a2, 0x804020201004040100801020040800420010a9a2, 0x10000402010020401000008000400402020109922, 0x2010020401000008000404002100109922, 0x40201201004040100041001040400410010ada2, 0x20201004040100801020040400410010a9a2, 0x404022110020401000808020404002100109922, 0x1000000201004040100001000040400410010a9a2, 0x804020201004040100801020040400410010a9a2, 0x800000011000000024000000050000800004002000080008000100020000200000000040000000800800001002000002000008000400100008000200010200400020421086426, 0x140007010020401000108004404002200109922, 0x8201004040100001000040800420010a9a2, 0x24000a01004040100021000840800420010a9a2, 0x2010020401000008000404002200109922, 0x40201201004040100041001040800420010ada2, 0x20201004040100001000040800420010a9a2, 0x80402201004040100081002040800420010a9a2, 0x40201004040100001000040800420010a9a2, 0x804020201004040100801020040800420010a9a2, 0x1ed98007980000fa983cc1e60004458000f3088b000241200044583cc1e60f316c81e600000038c5, 0x4000200010001800020006000040010000800020002000080008000100020000200040000200100000800c000010030000020040000020100000080200000103000000204210e6426] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_4 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 0, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x1000240201004040100041001041000440010ada2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_5 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 0, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x1e600007983cc1e60f307981e61e607987980f300000f300003ccf30079f98007b66001ed98003dd37b04] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_6 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 1, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x1000440201004040100081002041000440010a9a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_7 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨1, 1, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_8 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 0, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_9 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 0, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_10 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 1, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_11 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨2, 1, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_12 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 0, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x100806030020401004008100410002400109922, 0x1001008201004040100401010041000440010a9a2, 0x20100a01004040100401010041000440010aba2, 0x40201201004040100401010041000440010ada2, 0x1004020201004040100401010041000440010a9a2, 0x404022110020401004008100410002400109922, 0x1008042210020401004008100410002400109922, 0x1000000201004040100401010041000440010a9a2, 0x201008201004040100401010041000440010a9a2, 0x4040203010020401004008100410002400109922] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_13 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 0, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x1e6f300b640002d907981e61e607987980f3001e6f30079bce046079f98007b66001ed98003dd37b04, 0x3cc3cc01e6f307981e61e607987980f300000f33cc03cde60079800007a73001e679803dd37b04, 0x3cc01e6f307981e61e607987980f300000f33cc03cde60079800007980001e9cc003dd37b04, 0xf307983cfea61e6f307981e61e607987980f30f300f33cc03ced90079803cc7980f31e603cc3de2ab04, 0x1e6f301e63cc01e6fa981e61e600081181e603cc1e63cc3cc03cc000f3408c003cc00f33cc222d1d85, 0x1e60f3079c08c1e6f307981e61e607987980f30f300f33cc03ced9007980f307983cc1e607983dd37b04, 0xf307983cc5b201e6f307981e61e607987980f30f300f33cc03ced9007987980799e601e63cc03dd37b04, 0x3ccf300f379801e6fa9803cde60538f980f30798f301e63cc7d4c001e9cc007b67025dccc3cc1e8ea5, 0x799e60222c0004bf07981e61e607987980f3003ccf300f33ce046079f98007b66001ed98003dd74704, 0xa1080000384210000e1085084100008000080020000800080001000200002000001000800004008004210010030840020000008008000020080000080100000200204210a6426, 0x1000800011eeee00027bbbbdddd0000800008002000080008000100020000200000100080001000800f77701003dddc020000010008000100080000200100000400204210a6426, 0x3cc0000f307981e61e607987980f300000f300003cde60079800007980001e600003dd37b04, 0x3cc0000f307981e61e607987980f300000f300003cde6007980f307983cc1e607983dd37b04, 0x799e601e679803ccfa9803cde604bf7980f30798f301e63ccf6cc003d39800f4e7024e9cc3cc1e98c5, 0x3cc0000f307981e61e607987980f300000f300003cde600798f30079bcc01e6f3003dd37b04, 0x3cc0000f307981e61e607987980f300000f300003cde60079bcc007a73001e7e6003dd37b04, 0x1e60f3079c08c0f3f307981e61e607987980f30f300f33cc03ced90079f98007b66001ed98003dd37b04] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_14 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 1, false⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x100806030020401004008200410002400109922, 0x8040e2710020401004008200400102004109922, 0x804008201004040100801020040800408010a9a2, 0x80408201004040100801020040020400810a9a2, 0x8201004040100801020040000420010a9a2, 0x201008201004040100801020040040401010a9a2, 0x8201004040100801020040000420010a9a2, 0x10080c2610020401004008200400402020109922, 0x80402c3610020401004008200401002040109922, 0x804008201004040100801020040200408010a9a2, 0x4c2610020401004008200404002200109922, 0x10080a050020401004008200410002400109922, 0x100b07830020401004008200400102004109922, 0x7983cc0f30f307981e61e607987980f30f300f33cc03cc798079800007a73001e679803dd37b04, 0x100b0b850020401004008200400102008109922, 0x20201004040100801020040000420010a9a2, 0x8040303810020401004008200400402010109922, 0x20201004040100801020040000420010a9a2, 0x804020201004040100801020040080402010a9a2, 0x804020201004040100801020040400410010a9a2, 0x303810020401004008200404002200109922, 0x40201201004040100801020041000440010ada2, 0x703810020401004008200410002400109922, 0x80402201004040100801020041000440010a9a2, 0x402010020401004008200410002400109922, 0x1008042210020401004008200410002400109922, 0x1008082410020401004008200410002400109922, 0x804020201004040100801020041000440010a9a2] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_1_15 : checkTree 3 ((baseTable 1 1 1).set 1 1 ⟨3, 1, true⟩) 103 ⟨1, [1, 1], 1, [1]⟩ 4 [0x1e60f30b643cc2d907981e61e607987980f30001f530007d4de61ed980079f9801e7e60079bdd37b04, 0x1e63cc0b64f302d907981e61e607987980f30003db3000f6cde679f9801e67980799e600f33dd7c084, 0x1e60000b640002d907981e61e607987980f300000f300003cde60079800007980001e600003dd37b04, 0x1e60f30b643cc2d907981e61e607987980f30f300f33cc03ced9007980079fb661e7e9cc003dd37b04, 0x1e6f300b67cc02d907981e61e607987980f3001e6f30079bcde7e67980f307983cc1e607983dd37b04, 0x1e60f30b643cc2d907981e61e607987980f30001f530007d4de61ed9f98007b66001e60079bdd37b04, 0x1e60f30b643cc2d907981e61e607987980f303cc0f30f303ce22c0798f30079bcc01e6f3003dd37b04, 0x1e60f30b643cc2d907981e61e607987980f307980f31e603ce5f8079bcc007a73001e7e6003dd37b04, 0x1e6f301e63cc01e6fa980f31e600016c80f307980011163cc0798003cc0b640007983cc07983cc2a85, 0x800000010100000020400001e410000800004002000080008000100020000200000000040000000800800001002000002000000800400010008000020010000040020421086426, 0x1e6f301e63cc01e6fa980f31e600044580f307980001e63cc0798003cc03cc1e60003cc1e600002a85, 0x3ccf300f379801e6fa9803cde60cd0f981e60798f303cc3cc8118001e9cc007b67024e9cc3cc1e8ea5, 0x7980f3222c3cc4bf07981e61e607987980f30001f530007d4de61ed980079f9801e7e60079bdd37b04, 0x40000000100008000240000000500008000200020000800080001000200002000000002000000008004000010020000020000000020000000080400000100180000204210e6426, 0x7983cc222cf304bf07981e61e607987980f30007a73001e9cde679f9801e67980799e600f33dd7c084, 0x798000222c0004bf07981e61e607987980f300000f300003cde60079800007980001e600003dd37b04, 0x799e6022339804bf07981e61e607987980f3003ccf300f33cde9cc7980f307983cc1e607983dd74704, 0x7981e6222c7984bf07981e61e607987980f303cc0f30f303ce22c0798f30079bcc01e6f3003dd783c4, 0x799e6022339804bf07981e61e607987980f3003ccf300f33cde9cc7980f307983cc1ee11803dd74704, 0x7983cc222cf304bf07981e61e607987980f30f300f33cc03ced90079bcc007a73001e7e6003dd7c084, 0x798000222c0004bf07981e61e607987980f300000f300003cde60079800007980001ed98003dd37b04, 0x1e60f30b643cc2d907981e61e607987980f30001f530007d4de61ed980079f9801e7e60079bdd37b04, 0x7983cc222cf3088b07981e61e607987980f30007a73001e9cde679f9801e67980799e600f33dd7c084, 0x3cc0000f307981e61e607987980f300000f300003cde60079800007980001e600003dd37b04, 0x3cc0000f307981e61e607987980f300000f300003cde6007980f307983cc1e607983dd37b04, 0x799e601e679803ccfa9803cde6088b7981e60f30f303cc3ccfa98003d39800f4e7026cfcc3cc1e98c5, 0x3cc0000f307981e61e607987980f300000f300003cde600798f30079bcc01e6f3003dd37b04, 0x3cc0000f307981e61e607987980f300000f300003cde60079bcc007a73001e7e6003dd37b04, 0x3cc0000f6cc001f5307981e61e607987980f300000f300003cde60079f98007b66001ed98003dd37b04, 0xf307983cc5b20798f307981e61e607987980f30f300f33cc03ced90079f98007b66001ed98003dd37b04] = some [] := by
  decide +kernel

private theorem solve_1_1_1 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 1 1)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 1 1) (q1 := 1) (a1 := 1) (rem1 := 103) (cur1 := ⟨1, [1, 1], 1, [1]⟩) (step1 := 4) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_1_1_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_1_15 N h11 hAlive h107 hm' hsum1 hrun1

set_option maxHeartbeats 0 in
private theorem tv_1_1_2 : checkTree 4 (baseTable 1 1 2) 107 startPos 0 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_0 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 0, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [36842770565600, 0x11000601004040101001040040a00408010a9a2, 36842770565600, 36842267249120, 0x10000401004040100001008040000400010a9a2, 36842267249120, 35742722034144, 37941812464096, 0x10000401004040100001020040000400010a9a2, 37941812464096, 0x10800601004040100101004041000404010b9a2, 0x11000601004040100201008041000408010a9a2, 45638595414496, 0x10400411004040100081008040080402010a9a2, 45638595414496, 35742722034144, 0x10200601004040101001040040040401010ada2, 0x14000503004040101001040041000420010a9a2, 0x104006110020401010008400400402020109922, 0x108006210020401010008400401002040109922, 0x10000401004040101001040041000400010a9a2, 0x11000601004040101001040040200408010a9a2, 0x10080403004040101001040041000400410a9a2, 45638863817184, 0x10000401004040101001040040080400010a9a2, 45638863817184, 35743258905056] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_1 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 0, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [0x1e600f37d4c01e6f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x1e60f307d4c01e6f3fa981e61e607987980f3001e6f30079bcc1e607980079f9801e7e60079bdd37b04, 0x1e603cc7d4c01e6f316c81e61e607987980f30007a73001e9cc003d3980079f9801e7e60079bdd7c084, 0x1e600f37d4c01e6f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x1e607987d4c01e6f381181e61e607987980f3000f3f3003cfcc00f37980079f9801e7e60079bde39e04, 0x1e600007d4c01e6f307981e61e607987980f300000f300003ccf3007980079f9801e7e60079bdd37b04, 0x1e61e607d4c01e6f4ed981e61e607987980f3003ccf300f33cc01e67980079f9801e7e60079bdd74704, 0x1e6f3007d4c01e6f307981e61e607987980f301e60f307983cc0f307980079f9801e7e60079bdd37b04, 0x1ed98007d4c01e76d7a981e61e607987980f301e60f33cc03cef7607980079f9801e7e60079bdd37b04, 0x1ed98007d4c01e76d7a981e61e607987980f30f300f33cc03cc79807980079f9801e7e60079bdd37b04, 0x3cc3cc01e6f307981e61e607987980f31e600f379803cde60079800007a73001e679803dd37b04, 0x3cc00f3f6cc01e6f362b81e61e607987980f30001f530007d4c001ed9801e67980799e600f33dd37b04, 0x3cc1e60f6cc01e6f4ed981e61e607987980f3003ccf300f33cc1e6079801e67980799e600f33dd74704, 0x3cc03ccf6cc01e6f344581e61e607987980f30007a73001e9cc003d39801e67980799e600f33dd7c084, 0x3cc03ccf6cc01e6f344581e61e607987980f30007a73001e9cc0079f9801e67980799e600f33dd7c084, 0x3cc0798f6cc01e6f381181e61e607987980f3000f3f3003cfcc00f379801e67980799e600f33de39e04, 0x3cc0000f6cc01e6f307981e61e607987980f300000f300003ccf30079801e67980799e600f33dd37b04, 0x3cc1e60f6cc01e6f4ed981e61e607987980f3003ccf300f33cc01e679801e67980799e600f33dd74704, 0x3ccf300f6cc01e6f307981e61e607987980f301e60f307983cc0f3079801e67980799e600f33dd37b04, 0x20001000008080000020440000c411620800004002000040008000100020000200008000040100000400080001000200002000000800400008004000020010000040020621085c26, 0x3ccf300f6cc01e6f307981e61e607987980f301e60f33cc03ced90079801e67980799e600f33dd37b04, 0x3d39800f6cc01e76e6d981e61e607987980f30f300f33cc03cc798079801e67980799e600f33dd37b04, 0x3cc0000f6cc01e6f307981e61e607987980f300000f379803cde60079801e67980799e600f33dd37b04, 0x1e600f37d4c01e6f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x3cc01e6f307981e61e607987980f300000f300003cc1e6079800007980001e600003dd37b04, 0x3ccf6cc01e6f307981e61e607987980f30007a73001e9cc003d39800007980001e601e63dd7c084, 0x3cc01e6f307981e61e607987980f300000f300003cc000079800007980001e600003dd37b04, 0x3cc01e6f307981e61e607987980f300000f300003ccf30079800007980001e600003dd37b04, 0x3cc01e6f307981e61e607987980f300000f33cc03cde60079800007980001e9cc003dd37b04, 0x3cc01e6f307981e61e607987980f30f300f33cc03cc798079800007980001e9cc003dd37b04, 0x3cc01e6f307981e61e607987980f300000f300003cc1e6079800007a73001e9cc003dd37b04, 0x3cc01e6f307981e61e607987980f300000f300003cc000079800007980001e9cc003dd37b04, 0xf307983cc3cc01e76c87981e61e607987980f3000f3f3003cfcc00f37983cc0798f301e9cc003dd37b04, 0x3cc01e6f307981e61e607987980f300000f300003ccf30079800007980001e9cc003dd37b04, 0xf307983cc3cc01e76c87981e61e607987980f3003ccf300f33cc01e67987980799e601e9cc003dd37b04, 0x3cc01e6f307981e61e607987980f301e60f307983cc0f3079bcc007a73001e9cc003dd37b04, 0x7d4c001f53000222c7980011160026718000f3f3097e3cfcc00f301e60f6ea603db30003cde6142045, 0x4458001116000222c798003ea60009f78000a714bf03cc5b5db3000f307d50459fcc9e63ea60f338c5, 0x2400050100074000480e41001008c18110081e3, 0x2400050100074000480c42001008c10110081e3, 0x408c001116000222c798007b66002fef80007980f307983d3980001e607d4c003db300079800002ea5, 0x108000001020000001100000002200080000000a000000408000001aa000000020010002000101000000104038000200040001040000004000200020402c0004000800040abca7, 0x40002000100010000800040000180180008000200020000800080001000200002000080002000200008000800010002000020006000020018000080060000102000000204210e6426, 0x2400050100054000480c41001008c18210081e3, 0x2400050100054000480c42001008c10210081e3, 0xf307983cc3cc01e76c87981e61e607987980f31e600f379803cde6007987980799e601e63cc03dd37b04, 0x222c001f53000222c79800111601e679800111600016c83cc1e601e60f33cc0f30f300f3079c826a85] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_2 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 1, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [36842770565600, 0x24000905004040101001040040800408010a9a2, 36842770565600, 36842267249120, 0x20000801004040100001008040000400010a9a2, 36842267249120, 35742722034144, 37941812464096, 0x20000801004040100001020040000400010a9a2, 37941812464096, 45638595414496, 0x20400811004040100081008040080402010a9a2, 45638595414496, 35742722034144, 0x20200a01004040101001040040040401010ada2, 47837383821792, 0x24000905004040100801008040800420010a9a2, 47837383821792, 47837383821792, 0x21000a01004040100041001040200420010a9a2, 0x20000801004040100001020040000420010a9a2, 0x10800be70020401000408020401002380109922, 45638461164000, 45638461164000, 45638595414496, 0x7a73002268c004bf07981e61e607987980f3003ccf300f33ced90079879807b84601e9cc003dd37b04, 45638595414496, 0x20000801004040100001000040000420010a9a2, 0x20400a01004040101001040040080402010a9a2, 0x10000a010020401000108008400002400109922, 0x20200809004040100041001040040440010ada2, 0x7980001e60f303cc07981e61e607987980f300000f300003ccf30079800007980799ed98003dd37b04, 0x20400811004040100081002040080440010a9a2, 0x20100805004040100401010040020440010aba2, 0x799e60222c0004c0ed981e61e607987980f3003ccf300f33ce04607980f307b66001ed98003dd74704, 0x10080a070020401004008200400102408109922, 0x20000801004040100001000040000440010a9a2, 0x10800a210020401010008400401002040109922, 0x10800a410020401010008400401002080109922, 45638863817184, 0x20400a01004040101001040040080448010a9a2, 45638863817184, 35743258905056] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_3 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨0, 1, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [0x1e60f30b641e60f316c81e61e607987980f31e600f379803cde6007980079f9801e7e60079bdd37b04, 0x408c001023000408c79800097e000445800097e00016c83cc1e60003cc0b6400088b00007983cc2a85, 0x7983cc222c1e60f344581e61e607987980f31e600f379803cde60079801e67980799e600f33dd7c084, 36842267249120, 0x1004040100001008040000400010a9a2, 36842267249120, 558349945312, 73126184552928, 290829688375776, 73126184552928, 290829688375776, 558349945312, 290829688375776, 558349945312, 39041290537440, 39041290537440, 558350010848, 73126184552928, 290829688179168, 73126184552928, 0x3cc1e60f307981e61e607987980f31e600f379803cc000079803cc7980f31e603cc3dd37b04, 290829688179168, 558350010848, 290829688179168, 558350010848, 47837383821792, 0x1004040100001008040800420010a9a2, 47837383821792, 558350207456, 290829688375776, 0x3cc007a7307981e61e607987980f300798f301e63cc0798799e60079f9801e9cc003dd37b04, 0x3cc01e6f307981e61e607987980f301e60f307983cc0f3079bcc007a73001e9cc003dd37b04, 0x408c001023000408c79800097e001ed980007a73097e3cfcc00f301e60f6ea603db30003cde6132d45, 290829688375776, 558350207456, 290829688375776, 558350207456, 39041290537440, 39041290537440, 558350010848, 73126184552928, 290829688179168, 73126184552928, 290829688179168, 558350010848, 290829688179168, 558350010848, 0xf30798000000c5707980f31e607987980f30003d39801e9cc003d39800003cc0001ed98003d59f0e4, 0x108000000840000002100000004200080000001200000040800000112000000040010002000101000000104030000200040001040000008000200020402c0004000800040adca7, 0x8118001023000408c79800922e000fa9800097e0f5d9003cc000000f30f6cc001e6000079800003b65, 0x3c893528000f224d4a000079126a500079126a5000079126b3e6b2800eea6c2ca003ba9b0b280007aef40a001ddc4bb280003b9aca1dcd65001dd4d8595dcd65003b9aca0f5de814ee6b2803b9acbdcd6500000773597b9aca3c11ff94003b9aca1dcd68b9aca000000722d309, 0x2400090100054000480c41001008c10210081e3, 0x2400090100054000480c42001008c10210081e3, 45638360500704, 0x1004040100001008040400410010a9a2, 45638360500704, 558350207456, 73126184749536, 290829688375776, 73126184749536, 290829688375776, 558350207456, 290829688375776, 558350207456, 0x4010020401000108004400802000109922, 0x1004040100001008040000400010a9a2, 0x3cbffff0d00000001e607981e61e601e67980f30007a730007a73003d3a72f86f981e607980003d433844, 558349945312, 290829688375776, 0x10800000108000000108000000420008000080020000000280001000a00000002800040000801040088001400088000400010000802020014000200050020200020081004ae327, 290829688375776, 558349945312, 290829688375776, 558349945312, 0x3cc1e60f307981e61e607987980f31e600f379803cde60079bcc007a73001e7e6003dd37b04, 35742755588576, 0x1004040100001008040000400010a9a2, 35742755588576, 558349945312, 73126184552928, 290829688375776, 73126184552928, 290829688375776, 558349945312, 290829688375776, 558349945312] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_4 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 0, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [0x400812030020401000108004410002400109922, 0x41001201004040101001008041000440010a9a2, 0x40101201004040100021000841000440010aba2, 72026639337952, 0x8000880020000200000020800200022000800000012000000048000400260000000400010002000050001000140000000400080000c000400110000000200010000200010000a3b27, 72026639337952, 70927094122976, 70927094188512, 70927094188512, 73126184749536, 73126184749536, 70927094122976, 73126185011680, 0x44001109004040100801020041000440010a9a2, 73126185011680, 0x408012210020401001008040410002400109922, 0x40001001004040101001000041000440010a9a2, 0x41001201004040100201008041000440010a9a2, 0x40201009004040101001001041000440010ada2, 81922479360480, 0x40001001004040100201000041000440010a9a2, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_5 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 0, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [0x804a0203004040100011000441000440010a9a2, 290829822724576, 0x804020101004040100001008040000400010a9a2, 290829553961440, 290829822593504, 290829553961440, 290829822462432, 0x101000001004000001010000002020008000002020000000280000020600000020000100800001100000001404080002000201004000010000200010040c00020002000140cdca7, 290829822462432, 0x77536165007753616500773770d65007753616500077536173e6b28003bd664ca0001ebbd028003bd664ca00002cb4178003b9aca03b9ae7cd65430e2340003b9bb86b280430e23400003b9ae7cddc3d075940773594ee6b2f73d075940773594ee6b2f73597b9acbdd1f7f0c9, 290829822593504, 290829822593504, 290829822593504, 290829822593504, 0x80520205004040100021000841000440010aba2, 364496732326368, 364496732326368, 290829419678176, 290829419743712, 290829688375776, 290829419743712, 0x3cfcc00f3f3000f6cc798007b6600025f80079803db4e612fc0003cc1ed9c08c1e60f301e63cc229a05, 0x1ed98007b66000f6cc79800111600118f8003cc088b0002269b303cc3d3983cc1e702303cc3cc1f1245, 290829688375776, 290829688375776, 290829688375776, 290829688375776, 290829688637920, 290829554420192, 290829554420192, 290829688637920, 290829688637920, 290829688637920, 290829688637920] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_6 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 1, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [0x400822030020401000108004410002400109922, 0x4040227100204010008080e0400102004109922, 0x84002111004040100801008040800408010a9a2, 0x80402011004040100081008040020400810a9a2, 0x80002001004040100001008040000400010a9a2, 0x81002201004040100201008040040401010a9a2, 0x80002001004040100001008040800420010a9a2, 0x4080226100204010010080c0400402020109922, 0x4400236900204010080082c0401002040109922, 0x84002111004040100801008040200408010a9a2, 0x80002001004040100001008040400410010a9a2, 0x84002111004040100801008040200428010a9a2, 0x4000226100204010000084c0404002200109922, 0x80002001004040100001008040000400010a9a2, 0x400822050020401000108008410002400109922, 72026639337952, 0x400000001000080002040000004100008000200020000800080001000200002000000002000010008008000010020100020000000020000000080400000100180000204210e6426, 72026639337952, 70927094122976, 70927094188512, 70927094188512, 73126184749536, 73126184749536, 70927094122976, 73126185011680, 0x80002001004040100001020041000440010a9a2, 73126185011680, 0x408022210020401001008040410002400109922, 0x408022410020401001008080410002400109922, 81922479360480, 0x408023f900204010010087f0410002400109922, 81922479360480, 70927094647264] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_7 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨1, 1, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [0x1e60f30b641e60f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x3cc3cc12fc1e60f344581e61e607987980f30001f530007d4c001ed9801e67980799e600f33dd7c084, 0x1e60f30b641e60f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0xf300f3408c1e60f390481e61e607987980f30001f530007d4c001ed9803cc7980f31e603cc3dd37b04, 0xf307983cc3cc1e616c87981e61e607987980f30001f530007d4c001ed9807987981e61e9cc003dd37b04, 0x1e600f37d4c1e60f409c81e61e607987980f30001f530007d4c001ed980f307983cc1e607983dd37b04, 0x3cc1e60f307981e61e607987980f30001f530007d4c001ed9f98007b66001e600003dd37b04, 0x100008000410020801040082004100208000040020000800080001000200002000001000400004008000010010001e4002000000800400002008000008010000020020421086426, 0x1e9cc007a73001e9cc798003ea60004458003cc01e60f3222c0001e63cc0b640007980f307983cc2a85, 0x100008001010080802040102000100e08000080020000800080001000200002000001000800010008000020010001c00020000010008000100080000200100000400204210a6426, 0x1e9cc00f4e6001e9cc79800097e002fef80079804bf00012fd6c81e61e60f30f3088b5b20f30f30a825, 0x1e9cc007a73001e9cc798003ea60004458003cc01e6000222c0001e63cc03cc1e60003cc1e600002a85, 0x1e9cc007a73001e9cc798003ea60013758003cc0408fcc222cf301e63ea64bf2600c8f1a60f3079ade5, 0x8400210100054001002c10040480e41010081e3, 0x8400210100054001002c10040480c42010081e3, 0x1e60f30b641e60f316c81e61e607987980f30007a73001e9cc003d3980079f9801e7e60079bdd37b04, 0x3cc3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007a73001e679803dd37b04, 0x7983cc222c1e60f344581e61e607987980f30007a73001e9cc003d39801e67980799e600f33dd7c084, 0x3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007980001e601e63dd37b04, 0xf301e6408c1e60f39f781e61e607987980f30007a73001e9cc003d39803cc7980f31e603cc3dd783c4, 0x3cc03ccf6cc1e60f52a581e61e607987980f30007a73001e9cc003d3980f307983cc1e9cc003dd7c084, 0x3cc03ccf6cc1e60f52a581e61e607987980f30007a73001e9cc003d3980f307983cc1e607983dd7c084, 0x3cc1e60f307981e61e607987980f30007a73001e9cc003d39800007980001ed98003dd37b04, 0xf307983cc3cc1e616c87981e61e607987980f30007a73001e9cc003d39bcc007a73001e7e6003dd37b04, 0x1e60f30b641e60f316c81e61e607987980f30001f530007d4c001ed980079f9801e7e60079bdd37b04, 0x7983cc222c1e60f344581e61e607987980f30007a73001e9cc0079f9801e67980799e600f33dd7c084, 0x3cc1e60f307981e61e607987980f300000f300003cc000079800007980001e600003dd37b04, 0x3cc1e60f307981e61e607987980f300000f300003cc000079803cc7980f31e603cc3dd37b04, 0x3cc1e60f307981e61e607987980f300000f300003cc000079800007980001e9cc003dd37b04, 0x3cc1e60f307981e61e607987980f300000f300003cc00007980f307983cc1e607983dd37b04, 0x3d39800f4e6001e9cc7980011160022a5800798088b0002269b303cc3d3983cc1e702303cc3cc1f1245, 0x8400210100054001002c10080480c41010081e3, 0x3cc1e60f307981e61e607987980f300000f300003cc000079bcc007a73001e7e6003dd37b04, 0x8400210100054001002c10080480c42010081e3, 0xf30798408c1e60f381181e61e607987980f3000f3f3003cfcc00f379f98007b66001ed98003de39e04, 0x3cc1e60f307981e61e607987980f300000f300003ccf30079f98007b66001ed98003dd37b04, 0x3cc1e60f6cc1e60f4ed981e61e607987980f3003ccf300f33cc01e679f98007b66001ed98003dd74704, 0x3cc1e60f307981e61e607987980f30f300f33cc03cc798079f98007b66001ed98003dd37b04] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_8 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 0, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_9 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 0, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_10 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 1, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_11 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨2, 1, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_12 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 0, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_13 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 0, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [558887340512] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_14 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 1, false⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [290829957073376] = some [] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1_3_15 : checkTree 3 ((baseTable 1 1 3).set 3 1 ⟨3, 1, true⟩) 103 ⟨3, [1, 1], 1, [1]⟩ 4 [558887340512] = some [] := by
  decide +kernel

private theorem solve_1_1_3 (N : Machine4) (h11 : N 2 1 = none)
    (hAlive : ∀ q a, ¬ (q = 2 ∧ a = 1) → ∃ q' w d, N q a = some (some q', Stmt.write w d))
    (h107 : ∃ r T, N.multiStep (Machine.init []) 107 = some ⟨some r, T⟩)
    (hm : Matches N (baseTable 1 1 3)) : CertProp N := by
  refine branch_one_sound (tb := baseTable 1 1 3) (q1 := 3) (a1 := 1) (rem1 := 103) (cur1 := ⟨3, [1, 1], 1, [1]⟩) (step1 := 4) rfl ?_ N h11 hAlive h107 hm
  intro m hmem N h11 hAlive h107 hm' hsum1 hrun1
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTree_sound tv_1_1_3_0 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_1 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_2 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_3 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_4 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_5 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_6 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_7 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_8 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_9 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_10 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_11 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_12 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_13 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_14 N h11 hAlive h107 hm' hsum1 hrun1
  · exact checkTree_sound tv_1_1_3_15 N h11 hAlive h107 hm' hsum1 hrun1

end OMA.BB4HoleS2A1

open Turing Turing.BusyBeaver OMA.BB4HoleS2A1 in
theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro b c q u v N h107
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
  have hm : Matches N (baseTable b c q) := by
    intro r s m hget
    fin_cases r <;> fin_cases s <;> simp [baseTable, Table.get] at hget <;> subst hget <;> rfl
  fin_cases b <;> fin_cases c <;> fin_cases q
  · exact checkTree_sound tv_0_0_0 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact checkTree_sound tv_0_0_1 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact checkTree_sound tv_0_0_2 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_0_0_3 N h11 hAlive h107 hm
  · exact solve_0_1_0 N h11 hAlive h107 hm
  · exact checkTree_sound tv_0_1_1 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact checkTree_sound tv_0_1_2 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_0_1_3 N h11 hAlive h107 hm
  · exact solve_1_0_0 N h11 hAlive h107 hm
  · exact solve_1_0_1 N h11 hAlive h107 hm
  · exact checkTree_sound tv_1_0_2 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_1_0_3 N h11 hAlive h107 hm
  · exact solve_1_1_0 N h11 hAlive h107 hm
  · exact solve_1_1_1 N h11 hAlive h107 hm
  · exact checkTree_sound tv_1_1_2 N h11 hAlive h107 hm (Nat.zero_add 107) rfl
  · exact solve_1_1_3 N h11 hAlive h107 hm
