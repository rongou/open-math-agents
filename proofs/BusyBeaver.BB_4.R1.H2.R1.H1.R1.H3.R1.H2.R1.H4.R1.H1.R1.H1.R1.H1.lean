import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Case `M 2 0 = ?A` of the four-state tree enumeration. Every machine of the class is in one of
four situations: all eight transitions are defined (the one-state reader pair works); a guarded
segment repeats within 107 steps (excluded by hypothesis); it is one of the 28 listed tables;
or it has a FAR reader pair, given explicitly and checked by the kernel.

The table, position, guarded-segment and repetition machinery (everything up to
`findRepAux_sound`) and the shape of the tree walk come from the merged proof
`BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1` by @pageman, with certificates by
@hyprspacecoyote. The case split is the reduction by @zacb03. New here: the hypotheses are
joined with the negated FAR conclusion, so every leaf ends in `False`; leaf certificates are
reader pairs in the statement's own form; the advice is one packed number per root.
-/
-- Credit: @lorenzopi
namespace OMA.BB4C0A

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Key := State × Symbol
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
  deriving DecidableEq

def Table.empty : Table := ⟨none, none, none, none, none, none, none, none⟩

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

def listEq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listEq xs ys
  | _, _ => false

theorem listEq_eq_true {xs ys : List Symbol} (h : listEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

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

theorem multi_succ_front (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

-- ============================================================
-- Guarded repeatable-segment checker
-- ============================================================

def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | k + 1, [] => 0 :: takePad k []
  | k + 1, x :: xs => x :: takePad k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def runGuardedLeft (tb : Table) : ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail

def checkGuardedLeft (tb : Table) (p : ℕ) (q : State) (a : Symbol)
    (near rs : List Symbol) : Bool :=
  match runGuardedLeft tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near rs : List Symbol)
    {q' : State} {a' : Symbol} {near' rs' : List Symbol}
    (h : runGuardedLeft tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near ls : List Symbol)
    {q' : State} {a' : Symbol} {near' ls' : List Symbol}
    (h : runGuardedLeft tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List Symbol) (tail : ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near rs : List Symbol}
    (h : checkGuardedLeft tb p q a near rs = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := listEq_eq_true hrs
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem checkGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near ls : List Symbol}
    (h : checkGuardedLeft tb.flip p q a near ls = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := listEq_eq_true hls
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure HistItem where
  step : ℕ
  pos : ℕ
  c : Position

def findRepAux (tb : Table) (cur : HistItem) (minp maxp : ℕ) : List HistItem → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : Table) (cur : HistItem) (prev : List HistItem) : Bool :=
  findRepAux tb cur 1000 0 prev

def HistValid (M : Machine4) (hist : List HistItem) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool)
      (near : List Symbol) (fixed : ListBlank Symbol), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank Symbol =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg Symbol State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hLoop : NoRepeatHyp M) {cur : HistItem} {prev : List HistItem}
    (hcur : cur.step ≤ 107) (hvalid : HistValid M prev)
    {minp maxp : ℕ} (h : findRepAux tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h


-- ============================================================
-- The step's hypotheses, with the FAR conclusion negated
-- ============================================================

/-- The encoding used by the step statement for its excluded machines. -/
def entry (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

def listed : List ℕ :=
  [394870650, 515740378, 1336417724, 1408830431, 1627390098, 2446657396, 2452336858, 2460855813, 2460855983, 3133858477, 3267241361, 3267325035, 3267408318, 3267408386, 3672067699, 3673413691, 3673413861, 4079576433, 4093775003, 4100731862, 4498257380, 5439716071, 5439804454, 5453953928, 6745900956, 6775658997, 6778655859, 6852444036]

/-- The second disjunct of the step's conclusion: a FAR reader pair. -/
def FarConclusion (M : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
      (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

def UsedHyp (M : Machine4) : Prop :=
  ∀ q a, (∃ i < 107, ∃ t : Tape Symbol,
      M.multiStep (Machine.init []) i = some ⟨some q, t⟩ ∧ t.head = a) ↔
      ∃ q' z, M q a = some (some q', z)

def GoodMachine (M : Machine4) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  UsedHyp M ∧
  NoRepeatHyp M ∧
  (∀ z ∈ listed, M ≠ entry z) ∧
  ¬ FarConclusion M

-- ============================================================
-- Leaf certificates
-- ============================================================

/-- Every transition is defined: the one-state reader pair accepting everything works. -/
def fullOK (tb : Table) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a => (tb.get q a).isSome

theorem far_of_full {M : Machine4} {tb : Table} (hm : Matches M tb) (h : fullOK tb = true) :
    FarConclusion M := by
  refine ⟨1, 1, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => true, rfl, rfl, rfl, ?_⟩
  intro q a s t i j _
  have hq : (tb.get q a).isSome = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  obtain ⟨⟨st, wr, lf⟩, hmv⟩ := Option.isSome_iff_exists.mp hq
  refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hmv, ?_⟩
  cases lf <;> rfl

/-- A FAR reader pair, packed in one number. -/
structure FarData where
  n : ℕ
  m : ℕ
  lc : ℕ
  rc : ℕ
  sb : ℕ

def decodeFar (v : ℕ) : FarData :=
  let n := v % 16 + 1
  let v1 := v / 16
  let m := v1 % 64 + 1
  let v2 := v1 / 64
  let v3 := v2 / n ^ (2 * n)
  ⟨n, m, v2 % n ^ (2 * n), v3 % m ^ (2 * m), v3 / m ^ (2 * m)⟩

def FarData.L (d : FarData) (s i : ℕ) : ℕ := d.lc / d.n ^ (2 * i + s) % d.n
def FarData.R (d : FarData) (t j : ℕ) : ℕ := d.rc / d.m ^ (2 * j + t) % d.m
def FarData.S (d : FarData) (q a i j : ℕ) : Bool := d.sb.testBit (((q * 2 + a) * d.n + i) * d.m + j)

def FarData.stepOK (d : FarData) (tb : Table) (q : State) (a : Symbol) (s t i j : ℕ) : Bool :=
  !(d.S q.val a.val (d.L s i) (d.R t j)) ||
    match tb.get q a with
    | none => false
    | some mv =>
      if mv.left then d.S mv.state.val s i (d.R mv.write.val (d.R t j))
      else d.S mv.state.val t (d.L mv.write.val (d.L s i)) j

def FarData.ok (d : FarData) (tb : Table) : Bool :=
  Nat.beq (d.L 0 0) 0 && Nat.beq (d.R 0 0) 0 && d.S 0 0 0 0 &&
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.range 2).all fun s => (List.range 2).all fun t =>
      (List.range d.n).all fun i => (List.range d.m).all fun j => d.stepOK tb q a s t i j

theorem far_of_ok {M : Machine4} {tb : Table} (hm : Matches M tb) {d : FarData}
    (hn : 0 < d.n) (hmpos : 0 < d.m) (h : d.ok tb = true) : FarConclusion M := by
  simp only [FarData.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hL0, hR0⟩, hS0⟩, hall⟩ := h
  refine ⟨d.n, d.m, ⟨0, hn⟩, ⟨0, hmpos⟩, fun s i => ⟨d.L s.val i.val, Nat.mod_lt _ hn⟩,
    fun t j => ⟨d.R t.val j.val, Nat.mod_lt _ hmpos⟩, fun q a i j => d.S q.val a.val i.val j.val,
    Fin.ext (Nat.eq_of_beq_eq_true hL0), Fin.ext (Nat.eq_of_beq_eq_true hR0), hS0, ?_⟩
  intro q a s t i j hS
  have hstep : d.stepOK tb q a s.val t.val i.val j.val = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall q (List.mem_finRange q)) a (List.mem_finRange a))
      s.val (List.mem_range.mpr s.isLt)) t.val (List.mem_range.mpr t.isLt))
      i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  have hS' : d.S q.val a.val (d.L s.val i.val) (d.R t.val j.val) = true := hS
  simp only [FarData.stepOK, hS', Bool.not_true, Bool.false_or] at hstep
  cases hget : tb.get q a with
  | none => simp [hget] at hstep
  | some mv =>
    rw [hget] at hstep
    obtain ⟨st, wr, lf⟩ := mv
    refine ⟨st, wr, if lf then Dir.left else Dir.right, hm q a _ hget, ?_⟩
    cases lf <;> simpa using hstep

def farOK (tb : Table) (v : ℕ) : Bool := (decodeFar v).ok tb

theorem far_of_farOK {M : Machine4} {tb : Table} (hm : Matches M tb) {v : ℕ}
    (h : farOK tb v = true) : FarConclusion M :=
  far_of_ok hm (Nat.succ_pos _) (Nat.succ_pos _) h

/-- Slot code used by `entry`: 16 for an undefined transition. -/
def slotCode : Option Move → ℕ
  | none => 16
  | some m => 4 * m.state.val + 2 * m.write.val + (if m.left then 0 else 1)

/-- The machine value of a table slot. -/
def slotCmd : Option Move → Option (Option State × Stmt Symbol)
  | none => none
  | some m => m.command

theorem entry_slot (z : ℕ) (q : State) (a : Symbol) (o : Option Move)
    (h : z / 17 ^ (2 * q.val + a.val) % 17 = slotCode o) :
    entry z q a = slotCmd o := by
  unfold entry
  dsimp only
  rw [h]
  rcases o with _ | ⟨st, wr, lf⟩
  · rfl
  · fin_cases st <;> fin_cases wr <;> cases lf <;> rfl

def slotsMatch (tb : Table) (z : ℕ) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    Nat.beq (z / 17 ^ (2 * q.val + a.val) % 17) (slotCode (tb.get q a))

/-- The history lists every step below 107. -/
def covers (hist : List HistItem) : Bool :=
  (List.range 107).all fun i => hist.any fun h => Nat.beq h.step i

/-- Every slot read before step 107 is defined in the table. -/
def visitedDefined (tb : Table) (hist : List HistItem) : Bool :=
  hist.all fun h => !(Nat.blt h.step 107) || (tb.get h.c.state h.c.head).isSome

def listedOK (tb : Table) (hist : List HistItem) : Bool :=
  covers hist && visitedDefined tb hist && listed.any (slotsMatch tb)

theorem listed_contra {M : Machine4} {tb : Table} {hist : List HistItem} (hm : Matches M tb)
    (hG : GoodMachine M) (hv : HistValid M hist) (h : listedOK tb hist = true) : False := by
  simp only [listedOK, Bool.and_eq_true] at h
  obtain ⟨⟨hcov, hvis⟩, hz⟩ := h
  obtain ⟨z, hzmem, hzm⟩ := List.any_eq_true.mp hz
  apply hG.2.2.2.2.1 z hzmem
  funext q a
  have hslot := List.all_eq_true.mp (List.all_eq_true.mp hzm q (List.mem_finRange q)) a
    (List.mem_finRange a)
  rw [entry_slot z q a (tb.get q a) (Nat.eq_of_beq_eq_true hslot)]
  cases hget : tb.get q a with
  | some mv => exact hm q a mv hget
  | none =>
    show M q a = none
    rcases hG.2.1 q a with hnone | hsome
    · exact hnone
    · exfalso
      obtain ⟨i, hi, t, hrun, hhead⟩ := (hG.2.2.1 q a).mpr hsome
      obtain ⟨h, hmem, hstep⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi))
      have hstep' : h.step = i := Nat.eq_of_beq_eq_true hstep
      have hrun' := (hv h hmem).2
      rw [hstep', hrun] at hrun'
      have hvd := List.all_eq_true.mp hvis h hmem
      have hlt : Nat.blt h.step 107 = true := by rw [hstep']; exact Nat.blt_eq.mpr hi
      rw [hlt] at hvd
      simp only [Position.view, Option.some.injEq, Cfg.mk.injEq] at hrun'
      obtain ⟨hq, ht⟩ := hrun'
      have ha : h.c.head = a := by rw [← hhead, ht]
      rw [← hq, ha, hget] at hvd
      simp at hvd

def leafOK (tb : Table) (hist : List HistItem) (v : ℕ) : Bool :=
  if Nat.beq v 0 then listedOK tb hist else farOK tb (v - 1)

theorem leaf_contra {M : Machine4} {tb : Table} {hist : List HistItem} {v : ℕ}
    (hm : Matches M tb) (hG : GoodMachine M) (hv : HistValid M hist)
    (h : leafOK tb hist v = true) : False := by
  unfold leafOK at h
  split at h
  · exact listed_contra hm hG hv h
  · exact hG.2.2.2.2.2 (far_of_farOK hm h)

-- ============================================================
-- Advice-guided tree walk (adapted from the merged walk, without state symmetry)
-- ============================================================

def holes (tb : Table) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem holes_set (tb : Table) (q : State) (a : Symbol) (m : Move) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e, e]

theorem fullOK_of_card {tb : Table} (h : (holes tb).card = 0) : fullOK tb = true := by
  rw [Finset.card_eq_zero] at h
  refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => ?_
  have hn : (q, a) ∉ holes tb := by rw [h]; exact Finset.notMem_empty _
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  exact Option.ne_none_iff_isSome.mp hn

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepResult where
  | rep
  | done (cur : HistItem) (prev : List HistItem)
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

/-- `f n`, written so that kernel evaluation computes `n` once, before `f` uses it. Without it
the step and position of every history item stay unevaluated chains back to the start. -/
def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

def limitedStep (stop : ℕ) (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, cur, prev => .done cur prev
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      forceNat (cur.step + 1) fun nstep =>
      forceNat (if m.left then cur.pos - 1 else cur.pos + 1) fun npos =>
        if Nat.beq nstep stop && findRep tb ⟨nstep, npos, cur.c.move m⟩ (cur :: prev) then
          .rep
        else
          limitedStep stop tb rem ⟨nstep, npos, cur.c.move m⟩ (cur :: prev)

theorem limitedStep_sound (stop : ℕ) {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hG : GoodMachine M) {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107) (hv : HistValid M (cur :: prev)) :
    match limitedStep stop tb rem cur prev with
    | .rep => False
    | .done cur' prev' => HistValid M (cur' :: prev')
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧ HistValid M (cur' :: prev') := by
  induction rem generalizing cur prev with
  | zero => simpa [limitedStep] using hv
  | succ rem ih =>
    unfold limitedStep
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv⟩
    | some m =>
      simp only [ht, forceNat_eq]
      have ⟨_, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      by_cases hrep : (Nat.beq (cur.step + 1) stop && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv

/-- Reads a small number from the advice stream: one hex digit, or `f` and two more digits. -/
def nib (s : ℕ) : ℕ × ℕ :=
  if Nat.blt (s % 16) 15 then (s % 16, s / 16) else (s / 16 % 256, s / 4096)

/-- Reads a large number: its length in hex digits (two digits), then the digits. -/
def big (s : ℕ) : ℕ × ℕ :=
  (s / 256 % 16 ^ (s % 256), s / 256 / 16 ^ (s % 256))

def checkMoves (f : Move → ℕ → Option ℕ) : List Move → ℕ → Option ℕ
  | [], s => some s
  | m :: ms, s =>
    match f m s with
    | none => none
    | some s' => checkMoves f ms s'

theorem checkMoves_each {f : Move → ℕ → Option ℕ} {ms : List Move}
    {a b : ℕ} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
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

/-- Advice per node: a small number `d`. The machine runs with a repetition check `d` steps
ahead (none when `d = 0`), then branches on the next undefined slot or, at step 107, reads a
leaf certificate: `0` for a listed table, else a FAR reader pair plus one. -/
def gtree : ℕ → Table → ℕ → HistItem → List HistItem → ℕ → Option ℕ
  | 0, _, _, _, _, _ => none
  | f + 1, tb, rem, cur, prev, s0 =>
    forceNat s0 fun s =>
    forceNat (cur.step + (nib s).1) fun stop =>
      match limitedStep stop tb rem cur prev with
      | .rep => some (nib s).2
      | .done cur' prev' =>
        if leafOK tb (cur' :: prev') (big (nib s).2).1 then some (big (nib s).2).2 else none
      | .missing q a rem' cur' prev' =>
        if Nat.beq f 0 then some (nib s).2
        else checkMoves (fun m s' => gtree f (tb.set q a m) rem' cur' prev' s') moves16 (nib s).2

theorem gtree_sound {f : ℕ} {tb : Table} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    {s s' : ℕ} (hCount : (holes tb).card ≤ f) (hCheck : gtree f tb rem cur prev s = some s') :
    ∀ M : Machine4, GoodMachine M → Matches M tb → cur.step + rem = 107 →
      HistValid M (cur :: prev) → False := by
  induction f generalizing tb rem cur prev s s' with
  | zero => simp [gtree] at hCheck
  | succ f ih =>
    intro M hG hm hsum hv
    unfold gtree at hCheck
    simp only [forceNat_eq] at hCheck
    have hstep := limitedStep_sound (cur.step + (nib s).1) hm hG hsum hv
    split at hCheck
    · rename_i hsl
      rw [hsl] at hstep
      exact hstep
    · rename_i cur' prev' hsl
      rw [hsl] at hstep
      split at hCheck
      · rename_i hleaf
        exact leaf_contra hm hG hstep hleaf
      · simp at hCheck
    · rename_i q a rem' cur' prev' hsl
      rw [hsl] at hstep
      obtain ⟨hnone, hq_eq, ha_eq, hsum', _, hv'⟩ := hstep
      have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
      have hM_def : ∃ q' z, M q a = some (some q', z) := by
        rcases hG.2.1 q a with hMnone | hMsome
        · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
            rw [Machine.multiStep_succ, hcur'_run]
            simp [Machine.step, Position.view, hq_eq, ha_eq, hMnone]
          have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 107)
          obtain ⟨q0, t0, hrun107⟩ := hG.1
          rw [h107] at hrun107
          contradiction
        · exact hMsome
      obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
      let m : Move := ⟨q', w, match d with | .left => true | .right => false⟩
      have hm_cmd : M q a = m.command := by
        cases d <;> simpa [m, Move.command] using hMqa
      have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
      split at hCheck
      · rename_i h0
        have h0' : f = 0 := Nat.eq_of_beq_eq_true h0
        have hcard : (holes (tb.set q a m)).card = 0 := by
          rw [holes_set, Finset.card_erase_of_mem hmem_hole]
          omega
        exact hG.2.2.2.2.2 (far_of_full (matches_set hm hm_cmd) (fullOK_of_card hcard))
      · obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
        have hcard_next : (holes (tb.set q a m)).card ≤ f := by
          rw [holes_set, Finset.card_erase_of_mem hmem_hole]
          omega
        exact ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv'

-- ============================================================
-- Roots: A0 = 0RB and B0 = 1LC are given, C0 = ?A is split four ways
-- ============================================================

def A0 : Move := ⟨1, 0, false⟩
def B0 : Move := ⟨2, 1, true⟩
def rootTable (c0 : Move) : Table := ((Table.empty.set 0 0 A0).set 1 0 B0).set 2 0 c0
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move A0⟩
def h2 : HistItem := ⟨2, 128, (startPos.move A0).move B0⟩

theorem root_matches {M : Machine4} {c0 : Move} (hA : M 0 0 = A0.command)
    (hB : M 1 0 = B0.command) (hC : M 2 0 = c0.command) : Matches M (rootTable c0) := by
  intro q a m h
  fin_cases q <;> fin_cases a <;>
    simp [rootTable, Table.set, Table.empty, Table.get] at h <;> subst h <;> assumption

theorem root_hist {M : Machine4} {c0 : Move} (hm : Matches M (rootTable c0)) :
    HistValid M [h2, h1, h0] := by
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm startPos A0 rfl
  have hrun2 : M.multiStep (Machine.init []) (1 + 1) = some h2.c.view := by
    rw [Machine.multiStep_succ, hrun1]
    exact step_move hm (startPos.move A0) B0 rfl
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact ⟨by decide, hrun2⟩
  · exact ⟨by decide, hrun1⟩
  · exact ⟨by decide, rfl⟩

theorem root_holes (c0 : Move) : (holes (rootTable c0)).card ≤ 5 := by
  obtain ⟨q, a, d⟩ := c0
  fin_cases q <;> fin_cases a <;> cases d <;> decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_00L : gtree 5 (rootTable ⟨0, 0, true⟩) 105 h2 [h1, h0]
    0x1 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_00R : gtree 5 (rootTable ⟨0, 0, false⟩) 105 h2 [h1, h0]
    0x12232116213031010031102122212221011011102116210501012231100101030300000011012221222101121110111110112221222101210303001000010111222122210111111011101140411021010021103133312221a110111032232100011521512201100303121271310101013331222131121110111110111331222031117110331222100003fa99464030a0313c111000101113d8965bf753def6ea0d20357fdc91184ec43240100011834b0b19db8f4b67918ff3aad0331d01010010316d66166443def6ea7736676edc3f8e7d84323010110133312221030312126121311101113331222101111110111011000104011123211000000300030121000101000122210110111000000333018c888951541407df92832150100010103013431112301102103012221311411102200003fa99464030a033fa99464030a033141001102111110112221222100003fa99464030a0333a111000101121110125617f02021039c1d555fdb90040e01811011b44122210114c1101000522321531c9d555fdb90040e010110510551222151140110100003fa99464030a033fa99464030a03214100100121151af11f1015f01c110f1111011013a1cf12f24fa222000111afa103112322232000111110100012221011101101222122210110111011202020220211111011222122210112111012b3beeb9b0030b015f1050101211110111011022232122130320100531011376232000141110212212220011111102122122260110111021211080101326240110002027021011101212212225011211102325405050121561016101212212222121105010122321021210303001001010112122122250111111011101253312120000111f12e48806c5ab90310f0051321222020121110251221222021101110347fe480a4210b0321222000111110301221222021111110330331013000010116c8b6416e034806188a6850259814332000010212320221011101012212220211211100020005500121001013cc880dd7fd90310e0321222000111110102113312220011140da10e44a42489fa0d20357fdc91184ec43240110133122200431212000010110010312120121011101131331222001111110111022520000012121c1006160020210212111024200c0010130340028c8cccc06bdf90141701810061601222501181110404002021021111100100023215310111050100122205114111033351de264030b03000001310116c85b2000334a8b0cd1364d51ab9024200100000003032115cc71a961f49fb7ef7f7206c19fda852210101410122133351e98a4030b0300202102111110100300010000000303001611222010121110004001a104150000001111222014101110047fe480a4210b04712020000147fe480a4210b001030000023201011111030000018003832000001011222013101110030c895547df90310d0510103345079014b0fa9b04cea5468421b0102379a844ccfae450311d970828fc5da852200300111122201412111002000500000011010101001222013101110102122122233351de264030b030020210101011020200333011101010112111011111208030131341011111122230111911019c1d555fdb90040f011112220001111100102230330100141020100122230110111023134205030122141001010363000001010313312223011211101111101110111112221000010152022101000121122201011111010111122211110111013001112221111101103101011222212111110101111222111121110001012551012101100111122211110111011011121112221001013231111001101111117f15bfaa986516fd23f040287758630432401101110111112221a11110504cf2de264030b004cf2de264030b0220210111222101111303000005210111411122210111111011100000101500220141001211222010101110101111222411101110047fe480a4210b01112222111011103001112220111111103001240071000016c8b6584cb4806cf30ec502596d0331f061001011222012101110050c895547df90310d0122201a5ca24d4b0fa9b04cea5468421a021011100111122201112111000100055007211010100111222111101110101115111122230111111011122212111222101111110001003230158865821f8ce20338497c33c1fda8521f01010101111110111012221123a31215000000110113530205001000010000010133022101dc87df932a9fcfc0511001505010100100000010004057501210610100001014202310110f0000010155022201101100040555012206101010408150131b630020202026031110100000101320221011d5ddd5fdb90040e00020212324021111100111103010010000002111122201010111011111222011101110614112220111011101201311212010101110201004050521221610100001222511121110100001202412111110111014242324200010151011222122201110111011000312422021d5ddd57db90040e010110100021011d5ddd57db90040e0202c101301102021232202111110101017c1511c1b1300222122211111111012222122251111111001211040400100101021111242010101110111112220111011101111122201110111012221010120224529e8aa4210b02111110111000012225111111101110000012022110033454135435394682212031001010222001111010000012222111011100101122201112111012223d18d8a421090211111031010041300111001001011232001121110111112220111111101111122201111111012225111111103000010011110092400000420210000b61000001350aaee28a30b77b7933ad64f8c87918a8a443260911116001000000000222100011016f0001012122522111f18ae6c5ab90310c000000320241100151001011222011121110000012224111011100101122201112111012225121211101101002320011210100101122201112111011111222011121110111112220111211101222511121110101000210011100000000120214010111010101101011014140000012220111011104555551215610100001202111001c7bc92f5988a3081312011001010222001111010000012221111011100101122201112111012222121a4aa4030a02111110101112232020210111111011222122210111111010303223210111111021333122210111111011000102011111211011121102223002071115681012122122270111111010020032301110001023133122203111111027170020210113111000000303013100010113334f108a4030b0320202101111110111011111222100101323101112110111111011111222121112221011111100010032301c88895554148fdf9283214010001011111101222110100001001000000000012022111408ac6efab90310e0111010101101011011110000012224529ea16c210b011111110d18ef6c21090323a111121a4aa4030a03fff802070121a4aa4030a01011111101110 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_01L : gtree 5 (rootTable ⟨0, 1, true⟩) 105 h2 [h1, h0]
    0x123a31162101813111010012023000440000010159510111511101606222000634316001012151cc0d54c7fd90040e01000012f3718c0d54c7fd90040e0423011621010131116130127200004017f4363101595101110111b16032223006000156510011353112022000140000010162221066141160110121411272000010842621013222106610115611001100011121211101003000100032300001010001011101110160000000004241000102000021b100033b3188a4030a06320261200043c31155000001000051ccd54c7fd90040d010071c8d54c7fd90040d04230103011121011161300000187a0204363101030131113111b16030003416f642415651001127871077127000010277771077121170110100002181006340e388a4030a0622016119291373111510100141000018d5d55cfdf90040d0a12842621013777146612115611001111414e0493944030b00d73264000001211101c111110100111170a792c41090011000202815100000011b3b10181516101001111110e00000101926220112021010101616120011119db101012111112037870200303a18a101aca1a1110111b16097c74214f00001b861010001418101111120000032970009183101a610f131110111b16060d0429630316b61012910f900001100400001726220112232020710591831074222127710116811010202228710591831016222126610116b11011303100011101010014161200111111210200010000000011111011151115110112810061515101001311112190000111fb72622011155107013131612002111315134605f744030b00653242000003101000032022c04000c82806aa27ab928321806320218034605f744030b00641440000104131412aac66407ab90040f00853242000002423200004131880d55cfdd90040e04880d55cfdd90040e030317100003242334f108a4030b06220427200004181c01738b159d09bb4051203c01738b159d09bb4051203021570004104426210101111101111000121216120111110111311101104141111011f51212101001121111020111116120d1b510001311131301106141a4248000a11165a30010110f00002021616f20010000000010160204000000070111000002161000513f20ff2100002123005600031310000112f16112f07001011618f20622213f00001014319f30c4248050a11163a30101112135115111010011513105112110014021c122ec02eae82806aa27ab92832180210140002c002e8c82806aa27ab928321806220234605f744030b02010101d10000007121101112100001013111103312100001017121102312100001012020180012042621010000140012110611001100720040000a00011010110000104111010000730011f111518702010710010001721000001001c310001000000a10015f0310001010105100100019210011101031014150100140000000102a20001110103101415210101042c002c0c82806aa27ab92832180002c002c0caa806aa27ab928321800001c31062201116185114e0493944030b010101005151201413200001011111054121100110111110541011001101010011011010161202121101113100000021212011131000010151111013111000010113131201210100001000000005000111030003011061611f1011030110110111813034c8c8cc0c002ebdf901417010002813030c8c8cc1c002ebdf90141701100000121000001010602071720001833030ccc8cc1c002ebdf90141701100101141210002d1310000010000001a8734d1360288fb8ae4e539184ffb4aa06f443270001010403001610070010116020000000000171030300142007100011601010121151510594e0493944030b0111005000044204002200204204000000049571ab90342b00111015b20183fe7344efd364000d51ab90241f02141210100001dd6025f4c88c4570c7a8c1bcd5dc7e479d88bc4329063204b2b93944030b02aac66407ab90040f03010101110000002111101111100001011111023111000010211110231110000102141cf2024531000000211110231110000100000240888625ab90310f0102011106e3000101870110406310000013010cfd41b9102e3aae5b5d3cb93016ad035d9b673578539845330010001000000240888665ab90310f0400b8bc8b03cfd8ade36272f9cc7b93223a65dadf13558262d01410616f10021212122103411111010021200000010106220414410331311201103121258ac66405ab90040e00445131000001648c0d5547df90040e02880d5547df90040e00880d5547df90040e00011164880d554fdf90040e030213210301111161200ff5200000b17183266c27e959cbd700051203021221033101126110101212000014f0158c0d5547df90040e0a18f1011210303101122210151511098c0d5547df90040e0018c0d5547df90040e041110112104031011323100002102000400000016250641c81d555fdb90040f040000880d5547df90040e001880d5547df90040e01012001020400000010100001101030300100000011111210303101129310400030111210001511131101171612011011414f1402111020210151631012000220010001831020250000101880d5547df90040e01013000001200101100110131110203101415010121310203101415210161202111103041021211102412113340001511100700ff760080008114fa071019400700015250000013ca65120000002540c7dab1112817f690edd02b4368601aa304435000080100113ca6512000004cd588fdab111281a4a9cd1d02b44e5d85ab3044350100101a400c00010e007125250000b1110720016340c8c000000000000725a59e80071e80410a1af12ec0e7d633855527d69d0733f03011121000101c1311021210304102828110111112041011410f1101111140410116e11012020210010001611021210001101880d5547df90040e0101e0912100011010001101010210001010111101121210002101b2e1106110101424221202037395f744030b0616930000001010000025306320d26220651e300001053c1b1a02aec66407ab90040f06d25300000384cc0d54c7fd90040e040000cc0dd4c7fd90040e011a00326f7058006358491a2ae28421e0818c0d54c7fd90040e0423021b500001914f32622024240000e61bf19333022220005103426210101122210111005002131602055141118056921310a001144454000013f61c13fb713ab7ea0aa66ff82e6318151e018316f3011010000202a1010101000525000010171806010515101010161816010000242810171725010010141810161b19010010111110111a18011151301111c1a1011111110110452510991510000001351510191516101001000011d1000473b080c3e280ebab9014140632018127171011111110180111000019ed10192622010010121210161612001112418fa00a02ef013cc0d54cffd90040e012df304282000015f03112420272bfd114140038cccc283ebfd90141700511f01cc0d54cffd90040e05af11106212862eeb9b0030b00a0000112862eeb9b0030b0202000ccd54cffd90040d0642f13f0013ccd54cffd90040d01ccd54cffd90040d016c4cb9b0030b000000ccd54cffd90040d04b30001152502790ff199511f01ccd54cffd90040d0911107010d5d54cffd90040d04a3003113d5d54cffd90040d030cc0dd4cffd90040e021ef2014140038eccc283ebfd90141700337f020fcc0dd4cffd90040e0513af103080010110914140028fccc283ebfd9014170a101071c0d54cffd90040d03230140121111010200010000001041555105517115011012416f100041bf1ba5fac77f21873818539f3f3a5de3b74001747e161b570443001100001311c1900001061b6f735412385aa80346803505d400d81623042621011222105510114611002111a1214e015f744030b004e015f744030b06b013100003101000032022ec4000c82806aa27ab928321806020515510559011501104131c12da1c4778130706584d52982319000532bb8de62c95e75d14572eaadffb6a313c51d4001fd83e018214353402000003b20ff20050e178a282d60e1fcea7ba602064494151d01d34d757cde3614c8051204d34d757cde3614c8051203091510050b414164cf0108a4030b02042720000412cf1d34d757cde3614c805120359f30b122105590114611010111110211100012121612044172111005121210100113b22514f4bca6e0ea4133a0a3a62b15955aecf1a6dd38a63f62044310000011173148e3019b10982dc4051303011011111011150007202167204462111500572ba5faecbfdfc73818539f3f3a5de3b74001747e161b570443002107001136222600081c143830110110100040011100010110121141001049140110102500100016210201061001000172101011001000131006000001100701100110101626004000191400121311300012551011111113300112511016101023c03c3e8283fbb379b9283217000100010210201111100110000011116020111031100020111100001117027000019f51468ef5b5e6929d6c051301a317f3011011111011100000161160201112111011171110110211160026161108001110020000001010303011011414000341d11170000112ff121041811840140101210003001120010214121010000061808d8e686403bbb5353ad0aae3286d51be0443270201b70d2035ec96c977ef640044533b543320011001600131000011111011a1111011000031210003311120010111111033a11120110100101800110426210012100030011200100000140001110611001111111021150009101167202262011500391ba5faecbfdfc7381853aae375d1e3b74001beff929b57044300110700111a2228000c1d143a301101313604074a453810111103041001211101a14148e09a5871d0d81805130146701b81148e30199e6929d6c0513010412113340001311100a0414002000d437fe37896871d2188fab69cd50789d991bdc2528016139071018400700015250101000100b69b20018360348b6a13f5a856d0331e02276c091176a00066f90f67e3cae6d4026e4d6f73080a70dd6dbf620543a01000b001010400900010000d12794ca2400000133a0a3a62b626ae0fce5c2d611983f72044310163c1311b2212f011111103011011211110214111010011113010140000010161410011711001001111100074110011011000111101011151301010110110101010012500010041411c7c2ce25af63f88131206220105026130a111168201100003001744262101000013501011561100323a210140000000013135200013000001017140101012000001000000131020206320100200117f1010116020161711010110000010000001810141062200000003001010429fca06d12099ab111281a4aa19f28acdcce105ab30442d0300000018103430622000000070010ff10359aec84ba001608ab14cb3ccd8ff229b601a1865c429ab3c457117059665a4ce055430300100038610442621010121111001010101002111300010000001011111000131100110111110001311001101010111401212161200001111011111612001016110c111168201113f1210011111001001102011120111116120000044003038cccc883ebdf90141707400111931408d55cfdf90040f030110242400009111000001212210009311001101002000400111050300000016102021602050500146021216020002001b101011602093900100701010000011110000101001102022100071110011010070016101011602000200060010103030002000400111030301020000b202d111010000000211413261001000001001a41000100000045900d44c210b0174433130cc0030380ccc281ebfd90141701031713242da188a40309062201010111113111011000001111121510080101011111211111100000111111cf111011011111111161200000e213f225f129f111f038f10000021111315100100000308134517f613100000111117f311be5ff4cd5cec352e7d85117011011012f1610ff1411618f20100003151310101000000011131115100100000ef276b1b21d7e32f4abdab6df76c2016fd4cb425280001530000000000045900d44c210b01a33111206672d972d70ace9ff3b34e8f28421c0102141212aee6c7ab90040d012cec6afab90310d063201010113210111011000002123171510010101011311311221200000113313112011011321111161201010b24216f017c8d5547df90040d0019f10000021c277251000010101149ab1c8d5547df90040d0311100000914245906864c210b071510b001380d44c210a0546c111743fef81107030101011521011101100000225517371001010101251131144140000012551311401101155131316120000087008900010000000017100251000000002540be53ca6512099ab1112817f690edd02b4368601aa30443100008310014cd588653ca6512099ab111281a4a9cd1d02b44e5d85ab3044320100000a171300510e002528713fff8110701633fff81107030101011521015101100101202010000011011111257131140110111110001011001101357131156110101122321014144000010112221044181140110110001141141410100411414100001014104426210112221044181146110022236141a414100001212210447311401101613010141240000100000013104240600020141916110141140000104000000000153d1ac12795fdc4a3a62b626ae0fce52dd318983f720442e0104030004001410414160200000007001010316f30012213440011461101011111001010411414161204412114002027d61ec39d1b4e63033a20170151b00c6e11183c8bda0f58982dc40511030110111110010014104041602044121110441211401105111104451114011011400200000019103030110110100000011100010000021141348100101010117100103414000001144c311401109141b414163fef811070204416114101000000000000100000015104241000010104cd5888b95fdc4a3a62b15955898e5c2d611983f720442d010000100136b307df01f687f50a24d8752be43857e84324010000001419494100006596d13fff81107016312f3011011211485293944030b0162485293944030b0485293944030b01485293944030b0485293944030b00485293944030b0001111102711100001010ff1710611fa16f1e1ef11101111106754118011016d364016c8334aa1d364000d51ab9024210112112af11132f2cf1485293944030b034f030f0019192828ec083c3c000ebfd9014170151e11100000c111010112a19bc651209597fbf9b243a4bc1ae1de0d364d378bdfd45fc35350612d207908053a135f5773342f7958c3321000e112a19bc651209597fbf9b243a4bc1ae1de0d364d378bdfd45fc3535015cba108ad2c4e7c434d87a14173ab9024210736f401000050021005cba108ad2c4e7c43506c054173ab90242106220002008b1718a2000445c4351e05a0173ab9024210035cba108ad2c4e7c43492ee88173ab902421016d364016c8334aa1d369b20d51ab90242100416d364016c8334aa1d91e8b0d51ab902421012f21002021037f33b60200008241d28f3d5854d8873735eb9499d7ed527a5bb8e40458363f05005b2016c801d31acec376ceb458efc331f01101655f20011114e0493944030b01624e0493944030b04e0493944030b0127f69137e1de9f881312027f69137e1de9f8813120027f69137e1de9f8813120002111102311100001011111066a311501100ff17100030111200101210100002101408ec6afab90310e06320a1a1101311100001031113216d36401723534aa1d369c8d551eb9024210231013151408ac627ab90310e042408ae625eb90310f030010345298944c210b00002161408ac6afab90310e062202020710131b1408ac627ab90310e03a0506bbb0210b03000204003116426210101211485293944030b016485293944030b0485293944030b011485293944030b010485293944030b000531330792150000001815106485293944030b0a311501e4a2d37e1de9f881311001313006914cc28083c3c000ebfd901417011910000106061001000000200022200604004400400049571ab90342b0100e111172e848adce445c43506d71c173ab9024210510f3013121011a11c101601a14e0493944030b013104485293944030b0a11485293944030b0311101020271489151afe96106db9193515b23b10df57b1b7f5cb878c284d89809e5116a1b10a79cb230554c0db011c1c3229ca2b7cec57240ecad31ec4205c432800010f14b864d36ddc84daab14de1ed21c7ed598b9be1095ff968f49501e15f51597b6a7dfe2d64a0464c011afcaf7d133f42d09acd2759753cd7a607e1cc2528073ef4010131020011011110000067f14dd7e12efbcc600c01af43dd9024200071645001010113138021a11511a1003531cc2828083c3c000ebfd901417009521610000021111053111000010313140931160000108151103301012011002c2aac627ab90310f002c2aac627ab90310f02408ac625ab90310f0103e111408ac627ab90310e0510f30010100004118f116020000711f070d11716e203cc0028083c3c000ebfd90141701412000028f1017141333df30000cc0028283cfc281ebfd90141702408ae665eb90310f010310f111408ac6efab90310e0312f301012193944030a000003101315101000000011131115100100000114033b0b3f3e200ebab9014180001538002020000045900d44c210b01d33111206672446fde0ace9ff3b34e8f28421c010211386caa4030a0121411386caa4030a06320642141101001000010000100000282aac627ab90310f058b2269658210b0621ba73ceb9b5c4886441120410000101012600010011100000282aac627ab90310f058b2269658210b06808ae625ab90310e011410cc0028283cfc281ebfd901417000121a4aa4030a01121a4aa4030a02c111121a4aa4030a06e3000001c7bc937e4015f8813120a00216101000010110031110001100000400311600601001010003011120010187311148ac6efab90310c063101010010201101001000008a7937e2c26f8813100020218a7937e2c26f88131000001301010120000110010010100002cc28083c3c140ebfd9014150119100301311f1a121a4aa4030a01d121a4aa4030a00ff1a000002828083c3ccc0ebfd90141502922161000100101102311100011001014023116070310010110330101201103fff8020704833fff8020701412616f100121121110001411111201111040010863711016141001101117f57f18011111010f07011d91101100025001a000a010c0a15c1d55dfdb90040f0000011f018f14c0d55cfdf90040f00ff012f10000010001a11001101a11212c08010f41020103002200220000000001220123014201434102014355200135012601276b571bb1af9bb1a2038520486e10111121210001e1c111100323a0000468621b1013135030010972641010000000000000101001710100109716110010000001000004100262000041211101010000000000000101011f24300004131115105243000043531151061a902001097161106292000042421131011012111000119f114c0d55cfdf90040f0111302111000010711dce53604247088c0513011dcd295a5048f0d405130a310111113812f101114c0d55cfdf90040f0e110111113801011a6110110121161101144140038ccccb83ebdf9014170818010161111101114c0d55cfdf90040f014f1101010c94149a9dfdf48b8d70c45e34247d5fc446dfbd27a3c077aee96d64280453c0116001c319f107a9e3d5edb1afe817a12570151d0101010117001e101110011111dcd295a5048f0d40513013112814c0d55cfdf90040f00114c0d55cfdf90040f014c0d55cfdf90040f011101a13114814c0d55cfdf90040f00114c0d55cfdf90040f014c0d55cfdf90040f011101102424802af00111c8c301212213c0001186110100236080041411a30011111c0000186110104c87e98d06842fe4e43d02b3a564d6cd71bdd6ec3f6204431007a11c0001186110022260400101118100000000001110000020000000000011010202000000010110301744260400144ed923d1f300004605855b2820cb312dee38d05caeecf3a67dbf620543a011181052426060024a825c047580133a0a3a62b28caeb96df76effd563f62044300211810b323606002121183010101010d4d55cfdf90040d011011111200000100000121d1b2fbdfd3d5069441130240888665ab90310f02a21010101381121118f0112f00000101c0c7f527e54c18112d73c904d14151e0e121112fe1101518f0ff1a1e1112000000100280861b10010101101000101100000010a108ae96100101011000010001061a9189716110101010d4d55cfdf90040d01101d4d55cfdf90040d01111d5d55dfdb90040e000101051350ab24233e9ace4e53fb9b31a3a58f74432301030443cccccb83ebdf901415030443cccccb83ebdf901415030443cccccb83ebdf9014150a2860f3e0a1ce228221101011111bae3ec7be4612d73d2513041519010fd5d55cfdf90040d01211d4d55cfdf90040d010f110111111a858cdb0e1a2b7e499c3c7c2efb55444322019fcaf5429e033e71006c0a8421a0b1011a811013fff8110703fff811070b110f1114d55cfdf90040d014d55cfdf90040d01100000b01d5d55dfdb90040e01b12cf16425f400000100112110111000001d5d55dfdb90040e01a130f01d5d5ddfdb90040e08311d5d55dfdb90040e010000010110211111106442c115d5ddfdb90040d0111810100005b2016c8016c96c91cc406b458efc331f01c013f1110ff716d364016c83344efd369b20d51ab9024210700000180811647511000001301751006928fd8d379259bea67c3a68963107faa6db294b91dd65f02c1a86d0453f00113f0ff7170000038882c2aaeee7ab90310f0141755102aac6e7ab90310d0923f98686211cdddcfdd90040d0106426210112232000410261611011222104410113811010000205414261011061555104414113011012121194b106012121111011022230060a2121181012122134470113611010020006502121101001610104102616110715510440411301104100000005024201410282a300004242114105154020410261611042820000424211310110111112441001010651212101101136110111110111114450113611044121112441011301102010006502821101011352426060524a826300992c133a0b6468a48caed17a023dcfd563b62044300211810110100004160521211610010101141020101100000114450113911001010114000130010515414261611044110101d5ddd5fdb90040e004117f111531d5ddd5fdb90040e0300000140411243511010101316f19117531300000144471113511065658ae6e5ab90310c02121181011361100 = some 0 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_01R : gtree 5 (rootTable ⟨0, 1, false⟩) 105 h2 [h1, h0]
    0x1211113112f22aacc0447ab90310f08b000023240000040c40d548ffd90040e00000210660122e12aacc0447ab90310f00b1010011401131000002022232401122510c40d548ffd90040e00101221140121110c40d548ffd90040e001013111201120111121514db0480a4210b0317f30000d1a4db0480a4210b00211e34a69fb008faae468221202b2000101010221d1000033b00000a280c3006bab90141800220ff111f7805c97423786bd446fa61d9104151d0021014a6860f0eacae468221203030000410001150020233b00000b380c3006bab9014180021313101311101614101cf12f24fa1af10f400012f13a107110211116f0e10100110011171810711011116f130916fe1cf816fe1cf0001114f8101322210c40d54cffd90040e001011110f1100111112225011143036000016001116111222501111110111011113142120501611103614112223551011102292030311c215122110010301212713131110000012a2131121110113111100101001110110ff1c110210100111010100000003031503201101000000100001011010000303050310710110000001101100000114114113113000000ff110f1272e010101000c0cd548ffd90040e0181249c0cd548ffd90040e00101000007116f1d7a250e0680030b093191000011a1a1312311000000591910f13101700000019191312311001100001c1cd548fdd90040f010ff11c1cddc8fdd90040f041c1cddc8fdd90040f083126f0f434acd247b4812e6267761971d220a54bb891d065e949585f6f7c92953464a10fdd0464b010000011211011311301013131201101001120113142120501011cdcc0dd7dd90310f010111112921211011101111122285110111012221103012126121010101100001222101111110111011110102020011011100101130311100110001011222000121110030313d3111231100200001292131101110223202c1cddc8fed90040e0317f331410100021131110401113311101101010a011123111010112121000121121120112102023011b3beeb9b0030b01b3beeb9b0030b0101111120210112111011111222701121110122210202c1cddc8fed90040e0333a11101000112111013111000121111120111110001311111101316100110111cc0d54cffd90040e014011111ec0701110ff11011000200011ec4b27b4967d28e665cec7defdb9a44b988bc432800000010ad7bac80ea350c4e202086b0f35f9e4c5650f841c888fdab0eed1a33b1d4c845400000011ec4b2811870536fd8a8c1c2675b9a44b988bc432800010110011010003802280b3f3c300ebab90141601ec4b273d41c458e9dab20f4675b9a44b988bc4328000214100000121111214104012121111001112121132322b20001111100000000000011001013331222101101110110200202202111110112221222101121110121210b3beeb9b0030b0010121111011100323a21275404001004a80113772b200014111020221111f10016001005159122200310111021200000601324aa0110002028031011102322110160162313051591222000121110219101313521225303001001a4022b221292001101110221200000601221a0001510315f30000010102322120260112111012141016324410700100363061421222020121110642611b104150010091521222024101110447fe480a4210b0431314864cc0a4210b00000147fe480a4210b017037c510fa14fa1cf0c010f112fa103002001000413200000102123202310111003201101031023130015212220241211106233050000001100014cc880dd7fd90310e043151cccc0dd7fd90310e000001cc880dd7fd90310e01901020213f4410000100160010ca312b2001101110304864cc0a4210b0b1ff110f14864cc0a4210b0000014864cc0a4210b01102920000010005122100001031212013101110730312a2031121110101c302020001110101410273700000511883630717002021021211107b7011015015811f180a1a0122200018111000000404011000000010002b21531011100333dd50b1da5ba60fc63c1428421b000110103100414001001222053141110430300000a280c3006bab901418040000013101802c1e99a26c8000005b4d933fb75ba15b240f9e1090d3654ebde92d6249a20284101000000031bf32115cc71a961f49fb81768f832c19fda852210101410227270000030331155014880dd4cffd90040e0400000151880dd4cffd90040e01880dd4cffd90040e01901003000100000023030017112220101211100050414107052000001111222017101110047fe480a4210b0581214864cc0a4210b00000147fe480a4210b00303010f06c18fc22f0e514f016f10f1030000010003230070001011222014101110030c895547df90310d0712103345079014b1003e919ad5468421b0200379a844ccfae450311d970828fc5da8522003001111222017121110020005000000110101010012220141011101022230070511341650124221202501141110202003030113010502020030301120104022b2212920311011102430300000b380c3006bab901418040000000131015b29f7800003355ef223d160d99ab902421010000000303314101010213130020230311151014101111120d222d0ece0608ba8051200301411420113111a993011181109cf6eb9b0030b0111122200011111031223311f30000019102010032b200010161024140000040225191001010303000001010212302024021516101111101110121111e10ff22eecc0447ab90310f08a00006b010000040c40d548ffd90040e000000106101bcb12eecc0447ab90310f00a101109110110100000202b5458693a30fef3c131200b0101192210c40d548ffd90040e00101129110121110c40d548ffd90040e001012111501130211121211303101001130201a312921011011102212110001012211303101030300000102021221202101121110111141581101111cc0d55cfdd90040f0130131011111877102111a08101001120111311187710111611061101111122210111030300100102011131112221011111101110121111100110100113001112111030101310111118111211011101111111113110111011111001011112121010101100001011101111110111021101010011010011001101216911111001001130000a1cf12f24f111111afa1031201012222121010101000012221111211100001102b691280277372368c85ecb9ae72c5ed84eca0f84a991666607158113f4453d0010121110011111112c21111011100111611100012111113071110c095011cc0d55cfdd90040f030ff310111116022ed3c1421ac83dd10970e028421d0891011110f11011111089101118110112120141301311acf5ff2c40ca6b73da718013735310da85223010131211111011191101712400404440004040400000002800c0aac0004040400000c0c4048c0c8c00808ceab11adb6f36b1a2038520111001731acf5ff2c365051d51a718013735310da8522301010001102011110110011111cc0d55cfdd90040f01211211cc0dd5cfdd90040f0011cc0d55cfdd90040f01cc0d55cfdd90040f01110110111024244db0480a4210b0121f14db0480a4210b070700005131013231df329f30000713a01010000000021100ff0232353031df010017302021100010100122010000000002201300122224050a012216302c2811f010f000131d17f503e8ec002800cc3416bfd901417030121221221221111001101110220211000101001220212133030010015301121221aaa0011191101110112220008e8c82828002c3006bfd9014170202101000e8cc282800ec3416bfd90141701ef000061000000001f0cc282800ec3416bfd901417070000c7c0c1010009000006420850100167000062c0622a8008ec007ab9283217019f02101001c0c0282800ec3016bfd9014170704000000001012110004000700001010000300000162604220100010000025204122100000000000001310000000412221331011100006c0cc2828002c3406bfd901417023f02101001c0cc282800ec3416bfd9014170700004122257110111000000000500320141001b112220101011100040050584100000001111222e11101110047fe480a4210b0b112228181011103000112220101111103000a00001010000009001011222016101110060c895547df90310d0110f1c8d5547df90310d024200e13f30011112220111211100000005500a21101010001122201010111010230311202010101310220221222511101110000899a4f0eacae46822110899a4f0eacae4682211014f0e11110cc048888004cc157fd928321601034240000011111001030000000000101000000000002011222012101310122221222011121110202000000012110301000a839f2e98109343014a189089b568e8421c016f111100a1030144454020021441650d11112220011111104144122200114111011222000004240010000000000032301c101010404003230312310501111101110123a3121b00002427011353120b101001120119491101101001120202000002022119b25a5c569602253df81a7df90241d0000001100001010202220200110201000101221120101010011013111201120111113011010011202111122202014111011111988121107110614112229221011101201b112120201212102010210001312211202000012021211211101212101424238880000101101122218781211001101280811411211001000210111112110010011211131010011211101300000000022211001013222100012111011001211140410100112021111242020181210111112a212110111011111222621101110122212110000122212111111011101300001980ff3031282900101117f0ff1df011f113f915f910010110ff815f39382d210010111df15f23f828111bf110816fe1cf2221114f810310000130311100112001011232021101110000012b212110111001011222022121110123222212121011010126210112112001011222021101210111112a2121121110111112220211211101222121121110101013511011111200000111f02408c8665ab90310f01240888665ab90310f00240888665ab90310f020ff2101010158112111ccd54cffd90040d0140000010ff000e1211012f110133fff81107013f18ac665ab90310c012111201120212232181800000a910112221808101107110118481101101001170242000002426100101100001010202050010110221000101120110101010011012111001103031101101001110022231101101001130121221292131101110131321212020101b1021220201130143ce8cc3036bfd901415011012211300161121201010111021221292101121110111125030143cc0cc3836bfd90141500ff00011e710191011111412171110906019100211111112110111021111111041101110121114111000121110110211112221011011101101111122210111122201110111011141112221011111101110127210000110111100113001011212011101110000012b2111101110010112220111211101212212151b101110101851101111114f00101011f19001730ff14f1011111ccd54cffd90040d0c91211110f110111110ff99101118110110f11f91a111811011102123a300001219242001135310001214211201000020001010202501101100110112112010201000101421120110001000111121120112112011111000131121120211102021021411101111198810115711061411222000101110010213031010211202000012921011011102121016684001723216c96c91cc4010258efc332103030000010b8bc8b03cfd8ade36272f9cc7b932181a9509713558262d0021210202101121210121210142420808303cc0dd48ffd90040e01a11011222187810114a11010017f01141101121f7170001011111011201201100101000101121120112cc0dd48ffd90040e02820101109cc0dd48ffd90040e01ff113f1014012111000101321120211102021031c19101111120210113111011111222601131110122210101030300001021000111111122270111111011101000011001313211200101021210310111000001202101119f11100101122200014111022921531212100000011000102115f000000031330143ce8cc3036bfd90141500a130143ce8cc3836bfd901415011000000110113f011001800000911dc8c04c0c7fd92832140313000121911dc8c0cc1d7fd92832140932b207622c024e40b8138680151b003fff8110701811391dccccffd90310d01ff113f1010101011f1131321120010102121031010101111129212111bf1110111112220011411101222151141110100005b2016c801d31ac91cc4010258efc331f0130c11116f322802200b3b0d3406bab90141805b2016c801d31acecedac90258efc331f000000120211113111000001101a01500100000012224529e8aa4210b014121110d1e8aa421090317f32141d1a3fff80207001221120121101020010000001111122201010111010ff17100000100010011111222001101110000668416c8016c96c91cc4010258efc331f0131045b2016c801d31ac91cc4010258efc331f03215b2016c8016c96c91cc4010258efc331f0100100000000020211000161601010010000000202171037331d100120005006222210001020245506212216000000410067131b6302020123251311111000016d364017235344efd369c8d551eb90242101310316d364016c8334aa1d369b20d51ab902421032116d364016c83344efd369b20d51ab9024210100002002026121110100111101020010000002111122201010111011111a990311081100ff171122201110111012010ff112120101011102010c7000622221b10120204202612121610100001202513111110111012110100001001000531335c4000001500181510900311001001313050400100100011000000007040100101000011cf195038e02f90012b2ff91c9afe4b83c124e380be736bb4e646c35340363c11bf516ef719228db259c9df325d7a05885d4c17e49c77983e404bbc598dc453e01301010100001100010010020123231311111000001701601c1b1300000122200011111010000122260111111003531040400000101021111242010101110313142420101016108151122201110111012220202100034529e8aa4210b03214529e8aa4210b019014100001222b161111101110000012233456ec542cae46822120010003345413542cae468221203800000212f200016684001723216c96c91cc4010258efc3321000015000100000000012601472400000114200320200400440440004240000000447561433c934b1a2038520410000011540088c8c044c047fd9283218021010154008888c04cc007fd9283218000300000066841723216c96c91cc4010258efc331f00ff00ff10110d77580b26c5cd5c3d63ee2d94f512473e1b6c4326010131138118a4210a04d18d8a421090321d18d8a421090170300001ba13f01300d1000101b15fb1df0d111f113fd100000113fa1bf0a30ff011f11001010ff1df13f25fa5a121bf11f10a14fa1cf7c410f112fa103101001000011200000000a500ff100001e001010100000102017000000500601001090412ef763132363000006202010001a100101122201112111000004210f2010101610010112220111211101222613121110101001620011210400000252403130141af010101000031120100101055620013017e011a163152313000000202003101010010112220111211100101422201310161001011222011121110122291412111000000100011004000000012021101011100000110100160010000001222b461011107519f5622211b501000012288008c88c0cdd157fd928321700100088008888c0cdd117fd928321701a00000220f20001cfd41b9102e3aae5b5d3cb93016c41aeee184434f3398453300000123eee77e2531e664000000168db78c62bdca897fa38e5cf4bafda801449ec8893c26de5e8a785b2fbcb7bdb1306fd8fa922db24956042fd8ee876760410000011540088c8c0cdd157fd9283218021010154008888c0cdd117fd92832180001000000cfd41bbf3aae5b5d3cb93016c41aeee184434f33984532d017f015f1011013fcfd41bbf3aae5b5d3cb93016c41aeee184434f33984532d0101513fff802070388cdd7fd90310c032188cdd7fd90310c01901012232000010162a210112221000101127110100002000101020210110110011011211201000100010112011011000100011112112011211202223103011115112012122120210112111012020133311110112027103129213112111023130020210112121000000319f30131212501121210111110121010117f0162121000111111101121110011111110011211101001010001011211201122111122210112111011011111222100105333011101720112111012101010011111011200101011130143cfccc3036bfd901415001121210111110111211211101111111110112111011111311211102110101001101001120000012022111212101010100111112212000001222111121110133311117112011211101123a300001218c0d54cffd90040e0121601135310862eeb9b0030b00121411160100002c8d54cffd90040d07d101c8d54cffd90040d0121601171136110111111010201ddd55cfdd90040d0d5d55cfdd90040d0d101411160110001000111111110111111011111000131111110211102c04000c82806ea67ab928321800b102880d55cfdd90040e0159c15b8ba43c8dfc05130159c15b8ba2d6ed4005130110111113ffa808cf2eb2f4b9bf6474b44eaee4c53815a1c06294532f0610f1011451106141ad18fb00014ac10010212c002e8c82806ea67ab928321800d101011100103042c002c0c82806ea67ab928321807d2c002c0caa806ea67ab928321802276c04000040df88081cf88c2a004da0824a14b493882943dd30d97620543d0011171000001e6c101100110000012c002eccc2806ea67ab9283218001c021c034ab35be02165cc76dcda87d3d07e5d2066da316d0a4801127c123ee9c56875de8dac4884692d8465550101110121016684001723216c96c91cdaceb458efc332101dd6025f4c88c4570c7a8c1ca188836cf9d88bc432900000000000021210000101b1d31011210d0310111b3101b21210000101d10ff110101424200003038c0d54cffd90040e01e110112221011f010114c110136110010113427bc0150e2916a750c7628421b0d0ff101111110111c0d54cffd90040d014012111011f0101311150211102ec4000c82806ea67ab928321800b103d34fc98eb964de00051201d34fc98eb964de000512051011111e6c10113d11011111dbb80113a1101177581867caf349e588c1ca188836cf9d88bc43260a132c02c0c82806ea67ab928321706c40006800051311d11a01111110000012c02eccc2806ea67ab92832170113011011101010100000000101100011111110ffbb80111a110a110100001116f012a802c0cae806ea67ab92832180111f11115f00101001010000011000001e6c101112f19f1100101000000010001022cec6efab90310d07b12cec6efab90310d00ff15f1b13f10d54cffd90040b010101010f11d1d1110ff00101001010001001011111e6c121110fe1101111100000110011012cec6efab90310d0eb1d11da110100005b2016c801d31ac91cdaceb458efc331f0120e1115cba108ad2c4e7c434d9a23c173ab90242105cba108ad2c4e7c43507323c173ab902421016d364016c8334aa1d91e8b0d51ab90242101000001408ec6efab90310e00a111408ac6efab90310e0408ac6efab90310e0408ac6efab90310e011000001db011c155bbb8ef39bb1e4b9c508c1e53695644328001c011afcaf7d133f42d09acd276daf6fc8a17be1cc25280001000000408ac6efab90310e0c40088cee846ea67ab92832160a4529ea16c210b014129408ac6efab90310e010d18ef6c21090cec6efab90310c01ffb21418ac6efab90310c08ac6efab90310c089cddfed90310c03012111401210 = some 0 := by
  decide +kernel

theorem step_proof :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro M _ hA hB hC hRun hUsed hForm hLoop hNe
  by_contra hNot
  have hG : GoodMachine M := ⟨hRun, hForm, hUsed, hLoop, hNe, fun hf => hNot (Or.inr hf)⟩
  obtain ⟨w, d, hz⟩ := hC
  fin_cases w <;> cases d
  · have hm := root_matches (M := M) (c0 := ⟨0, 0, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_00L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨0, 0, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_00R M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨0, 1, true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_01L M hG hm rfl (root_hist hm)
  · have hm := root_matches (M := M) (c0 := ⟨0, 1, false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_01R M hG hm rfl (root_hist hm)

end OMA.BB4C0A

theorem OMA.solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.BB4C0A.step_proof
