import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-! The transition checker and automaton certificates come from @hyprspacecoyote’s
proof (#4739), as merged and optimized by @ubuwaits (#5662). The freezing argument is adapted
from @henry10101001’s merged BusyBeaver.BB_4.R2 reduction. This proof certifies
the shorter 68 cutoff and handles both forms of a halt instruction. -/

namespace OMA.BB4Bound106

open Turing Turing.BusyBeaver

abbrev q1 := Fin 2
abbrev qc := Fin 4
abbrev Key := qc × q1
abbrev q2 := Machine q1 qc

structure qn where
  state : qc
  write : q1
  left : Bool
  deriving DecidableEq

structure q7 where
  t00 : Option qn
  t01 : Option qn
  t10 : Option qn
  t11 : Option qn
  t20 : Option qn
  t21 : Option qn
  t30 : Option qn
  t31 : Option qn
  deriving DecidableEq

def q7.empty : q7 := ⟨none, none, none, none, none, none, none, none⟩

def q7.get (tb : q7) (q : qc) (a : q1) : Option qn :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def q7.set (tb : q7) (q : qc) (a : q1) (m : qn) : q7 :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def qn.flip (m : qn) : qn := { m with left := !m.left }

def q7.flip (tb : q7) : q7 :=
  ⟨tb.t00.map qn.flip, tb.t01.map qn.flip,
   tb.t10.map qn.flip, tb.t11.map qn.flip,
   tb.t20.map qn.flip, tb.t21.map qn.flip,
   tb.t30.map qn.flip, tb.t31.map qn.flip⟩

theorem q7.get_set_self (tb : q7) (q : qc) (a : q1) (m : qn) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem q7.get_set_ne (tb : q7) {q q' : qc} {a a' : q1} (m : qn)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem q7.get_flip (tb : q7) (q : qc) (a : q1) :
    tb.flip.get q a = (tb.get q a).map qn.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure q4 where
  state : qc
  ls : List q1
  head : q1
  rs : List q1
  deriving DecidableEq

def qr : q4 := ⟨0, [], 0, []⟩

def push (a : q1) (xs : List q1) : List q1 :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List q1 → q1
  | [] => 0
  | x :: _ => x

theorem qe (xs : List q1) : symHead xs = xs.headI := by
  cases xs <;> rfl

def qx : List q1 → List q1 → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && qx xs ys
  | _, _ => false

theorem qt {xs ys : List q1} (h : qx xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [qx] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [qx] at h
    | cons y ys =>
      simp only [qx, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def q4.move (c : q4) (m : qn) : q4 :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def q4.flip (c : q4) : q4 := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : q4) (m : qn) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem mk_push (a : q1) (xs : List q1) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List q1))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def q4.view (c : q4) : Cfg q1 qc :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : qr.view = Machine.init [] := rfl

def qn.command (m : qn) : Option (Option qc × Stmt q1) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def qd (M : q2) (tb : q7) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : q2} {tb : q7} {q : qc} {a : q1} {m : qn}
    (hm : qd M tb) (h : M q a = m.command) : qd M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [q7.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [q7.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : q2} {tb : q7} (hm : qd M tb) (c : q4) (m : qn)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [q4.view, Machine.step, he, qn.command, q4.move,
      Tape.write, Tape.move, mk_push, qe]

theorem qo (M : q2) (c : Cfg q1 qc) (k : ℕ) :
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

def qh : ℕ → List q1 → List q1
  | 0, _ => []
  | k + 1, [] => 0 :: qh k []
  | k + 1, x :: xs => x :: qh k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List q1) :
    (qh k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [qh]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [qh, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [qh, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def q8 (tb : q7) : ℕ → qc → q1 → List q1 → List q1 →
    Option (qc × q1 × List q1 × List q1)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => q8 tb k m.state a' near' (push m.write rs)
      else
        q8 tb k m.state (symHead rs) (m.write :: near) rs.tail

def q9 (tb : q7) (p : ℕ) (q : qc) (a : q1)
    (near rs : List q1) : Bool :=
  match q8 tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && qx rs' rs &&
      qx (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : q2} {tb : q7} (hm : qd M tb)
    (p : ℕ) (q : qc) (a : q1) (near rs : List q1)
    {q' : qc} {a' : q1} {near' rs' : List q1}
    (h : q8 tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank q1) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [q8, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [q8] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [qo]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, qn.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, qn.command, hd, Tape.write, Tape.move, qe]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : q2} {tb : q7} (hm : qd M tb)
    (p : ℕ) (q : qc) (a : q1) (near ls : List q1)
    {q' : qc} {a' : q1} {near' ls' : List q1}
    (h : q8 tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank q1) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [q8, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [q8] at h
    rw [q7.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [qo]
      cases hd : m.left with
      | false =>
        simp only [qn.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, qn.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [qn.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, qn.command, hd, Tape.write, Tape.move, qe]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List q1) (tail : ListBlank q1) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : q2} {tb : q7} (hm : qd M tb)
    {p : ℕ} {q : qc} {a : q1} {near rs : List q1}
    (h : q9 tb p q a near rs = true) (tail : ListBlank q1) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold q9 at h
  cases hr : q8 tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := qt hrs
    have htake' : near'.take near.length = near := qt htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem qs {M : q2} {tb : q7} (hm : qd M tb)
    {p : ℕ} {q : qc} {a : q1} {near ls : List q1}
    (h : q9 tb.flip p q a near ls = true) (tail : ListBlank q1) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold q9 at h
  cases hr : q8 tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := qt hls
    have htake' : near'.take near.length = near := qt htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure q6 where
  step : ℕ
  pos : ℕ
  c : q4

def findRepAux (tb : q7) (cur : q6) (minp maxp : ℕ) : List q6 → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && qx hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := qh dL hi.c.ls
            if qx (qh dL cur.c.ls) near then
              q9 tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && qx hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := qh dR hi.c.rs
          if qx (qh dR cur.c.rs) near then
            q9 tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : q7) (cur : q6) (prev : List q6) : Bool :=
  findRepAux tb cur 1000 0 prev

def qj (M : q2) (hist : List q6) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : q2) : Prop :=
  ∀ (i p : ℕ) (q : qc) (a : q1) (side : Bool)
      (near : List q1) (fixed : ListBlank q1), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank q1 =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg q1 qc)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : q2} {tb : q7} (hm : qd M tb)
    (hLoop : NoRepeatHyp M) {cur : q6} {prev : List q6}
    (hcur : cur.step ≤ 107) (hvalid : qj M prev)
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
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && qx hi.c.rs cur.c.rs then
          if qx (qh (hi.pos - minp') cur.c.ls) (qh (hi.pos - minp') hi.c.ls) then
            q9 tb (cur.step - hi.step) hi.c.state hi.c.head (qh (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (qh (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [q4.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && qx hi.c.ls cur.c.ls then
            if qx (qh (maxp' - hi.pos) cur.c.rs) (qh (maxp' - hi.pos) hi.c.rs) then
              q9 tb.flip (cur.step - hi.step) hi.c.state hi.c.head (qh (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (qh (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [q4.view, takePad_foldr_drop] using hrun_hi⟩
                (qs hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h

-- ============================================================
-- FAR (Finite Automata Reduction) certificate verifier
-- ============================================================

inductive CanStop (tb : q7) : q4 → Prop
  | missing {c} : tb.get c.state c.head = none → CanStop tb c
  | move {c m} : tb.get c.state c.head = some m → CanStop tb (c.move m) → CanStop tb c

theorem canStop_flip {tb : q7} {c : q4} (h : CanStop tb c) :
    CanStop tb.flip c.flip := by
  induction h with
  | missing h => exact .missing (by simpa [q4.flip, q7.get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m := m.flip) ?_ ?_
    · change tb.flip.get c.state c.head = some m.flip
      simp [q7.get_flip, h]
    · rwa [← flip_move]

theorem cannot_stop_run {M : q2} {tb : q7}
    (hm : qd M tb) (c : q4) (hc : ¬ CanStop tb c) (k : ℕ) :
    M.multiStep c.view k ≠ none := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases h : tb.get c.state c.head with
    | none => exact (hc (.missing h)).elim
    | some m =>
      rw [qo, step_move hm c m h, Option.bind_some]
      exact ih _ (fun hs => hc (.move h hs))

structure qi where
  extraStates : ℕ
  code : ℕ

abbrev qi.size (D : qi) : ℕ := D.extraStates + 1

def qi.next (D : qi) (a : q1) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem qi.blank (D : qi) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [qi.next]

def qi.read (D : qi) (xs : List q1) : Fin D.size :=
  xs.foldr D.next 0

theorem qi.read_push (D : qi) (a : q1) (xs : List q1) :
    D.read (push a xs) = D.next a (D.read xs) := by
  fin_cases a
  · cases xs with
    | nil => exact D.blank.symm
    | cons x xs => rfl
  · rfl

theorem qi.read_pop (D : qi) (xs : List q1) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

structure q3 where
  mirror : Bool
  dfa : qi
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : q3) := Option (qc × Fin cert.dfa.size)

def nodeId (cert : q3) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def q3.edgeRow (cert : q3) (p : Node cert) (a : q1) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges >>> ((2 * nodeId cert p + a.val) * (4 * cert.dfa.size + 1))) &&&
      ((1 <<< (4 * cert.dfa.size + 1)) - 1)

def q3.edge (cert : q3) (p : Node cert) (a : q1)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)

theorem edge_none (cert : q3) (a : q1) (q : Node cert) :
    cert.edge none a q = q.isNone := by
  unfold q3.edge q3.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [nodeId]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hl : l.val < cert.dfa.size := l.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId, hne]

def q3.onBlank (cert : q3) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

def unpack (val : ℕ) : q3 :=
  let extra := (val >>> 1) &&& 31
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := (val >>> 6) / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val.testBit 0, ⟨extra, (val >>> 6) % dfaBase⟩, payload >>> width, payload &&& (initialBase - 1)⟩

def nodes (cert : q3) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : q3} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

-- A single inclusion check verifies every target in an automaton edge row.
theorem included_bit {x y : ℕ} (h : Nat.beq (x &&& y) x = true) (k : ℕ)
    (bit : x.testBit k = true) : y.testBit k = true := by
  have e := congrArg (fun n : ℕ => n.testBit k) (Nat.eq_of_beq_eq_true h)
  simpa [Nat.testBit_and, bit] using e

def checkBlank (cert : q3) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        Nat.beq (row &&& cert.blankReach) row
      else true

def checkAt (tb : q7) (cert : q3) (q : qc) (a : q1)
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
              Nat.beq (swRow &&& pRow) swRow
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state, cert.dfa.next m.write l)))

def checkMachine (tb : q7) (cert : q3) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

inductive Reads (cert : q3) : Node cert → ListBlank q1 → Prop
  | done (t) : Reads cert none t
  | step {p q t} : cert.edge p t.head q = true → Reads cert q t.tail → Reads cert p t

theorem Reads.push {cert : q3} {p q : Node cert} {a : q1} {xs : ListBlank q1}
    (he : cert.edge p a q = true) (h : Reads cert q xs) : Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)

theorem Reads.pop {cert : q3} {p : Node cert} {xs : ListBlank q1} {a : q1}
    (h : Reads cert p (xs.cons a)) : ∃ q, cert.edge p a q = true ∧ Reads cert q xs := by
  cases h with
  | done => exact ⟨none, by simp [edge_none], .done _⟩
  | step he hr => exact ⟨_, by simpa using he, by simpa using hr⟩

theorem no_read_blank {cert : q3} (hb : checkBlank cert = true) :
    ¬ Reads cert (some (0, 0)) (ListBlank.mk []) := by
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart, hsink⟩, hclosure⟩ := hb
  have each {p : Node cert} {t : ListBlank q1} (hr : Reads cert p t) :
      t = ListBlank.mk [] → cert.onBlank p = true → False := by
    induction hr with
    | done _ => intro _ hp; exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht := allNodes hclosure p
      simp only [hp, if_true] at ht
      exact ih rfl (included_bit ht (nodeId cert q) he)
  exact fun hr => each hr rfl hstart

theorem reads_of_canStop {tb : q7} {cert : q3} (hchk : checkMachine tb cert = true)
    {c : q4} (hs : CanStop tb c) :
    Reads cert (some (c.state, cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head) := by
  induction hs with
  | @missing c hh =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt, hh] at h
    exact Reads.push (show cert.edge (some (c.state, cert.dfa.read c.ls)) c.head none = true from h) (.done _)
  | @move c m hh _ ih =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt, hh] at h
    cases hd : m.left with
    | false =>
      have hstep : cert.edge (some (c.state, cert.dfa.read c.ls)) c.head
          (some (m.state, cert.dfa.next m.write (cert.dfa.read c.ls))) = true := by
        simpa [hd, q3.edge] using h
      refine Reads.push hstep ?_
      simpa [q4.move, hd, qi.read_push, qe, ← ListBlank.head_mk, ← ListBlank.tail_mk]
        using ih
    | true =>
      have hr : Reads cert (some (m.state, cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI) := by
        simpa [q4.move, hd, mk_push, qe] using ih
      obtain ⟨s, he, hr⟩ := Reads.pop hr
      obtain ⟨t, hf, ht⟩ := Reads.pop hr
      simp only [hd, if_true] at h
      have h' := allFin (allFin h (cert.dfa.read c.ls.tail)) c.ls.headI
      have hbeq : Nat.beq (cert.dfa.next c.ls.headI (cert.dfa.read c.ls.tail)).val (cert.dfa.read c.ls).val = true := by
        simp [qi.read_pop]
      simp only [hbeq, if_true] at h'
      have h'' := allNodes h' s
      have he' : (cert.edgeRow (some (m.state, cert.dfa.read c.ls.tail)) c.ls.headI).testBit (nodeId cert s) = true := he
      simp only [he', if_true] at h''
      exact Reads.push (included_bit h'' (nodeId cert t) hf) ht

def qv (tb : q7) (val : ℕ) : Bool :=
  let C := unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

theorem certificate_sound {tb : q7} {val : ℕ}
    (h : qv tb val = true) : ¬ CanStop tb qr := by
  intro hs
  unfold qv at h
  have ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp h
  apply no_read_blank hb
  have blank : (ListBlank.mk ([] : List q1)).cons 0 = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  split at hm
  · simpa only [q4.flip, qr, qi.read, List.foldr_nil, blank] using
      (reads_of_canStop hm (canStop_flip hs))
  · simpa only [qr, qi.read, List.foldr_nil, blank] using (reads_of_canStop hm hs)

-- ============================================================
-- Symmetry: swapping states 2 and 3
-- ============================================================

def qb : Equiv.Perm qc := Equiv.swap (2 : qc) (3 : qc)

theorem swap23_0 : qb 0 = 0 := by decide
theorem swap23_1 : qb 1 = 1 := by decide
theorem swap23_2 : qb 2 = 3 := by decide
theorem swap23_3 : qb 3 = 2 := by decide
theorem swap23_inv (q : qc) : qb.symm q = qb q := by fin_cases q <;> decide

def q5 (M : q2) : q2 :=
  fun q a => (M (qb q) a).map fun (s, b) => (s.map qb, b)

def qp (c : Cfg q1 qc) : Cfg q1 qc :=
  ⟨c.q.map qb, c.tape⟩

theorem reindex23_step (M : q2) (c : Cfg q1 qc) :
    (q5 M).step (qp c) = (M.step c).map qp := by
  obtain ⟨q, t⟩ := c
  cases q with
  | none => rfl
  | some q =>
    simp only [Machine.step, qp, Option.map_some, q5]
    have hinv : qb (qb q) = q := by fin_cases q <;> decide
    rw [hinv]
    cases M q t.head with
    | none => rfl
    | some entry => rfl

theorem qk (M : q2) (c : Cfg q1 qc) (k : ℕ) :
    (q5 M).multiStep (qp c) k = (M.multiStep c k).map qp := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' => exact reindex23_step M c'

theorem qw : qp (Machine.init []) = Machine.init [] := by
  simp [qp, Machine.init, swap23_0]


def sp0Table : q7 :=
  ⟨some ⟨1, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 1, true⟩, some ⟨2, 0, false⟩,
   some ⟨3, 1, true⟩, some ⟨2, 1, false⟩, none, some ⟨0, 0, true⟩⟩

def sp1Table : q7 :=
  ⟨some ⟨1, 1, false⟩, some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, some ⟨1, 1, false⟩,
   none, some ⟨3, 0, true⟩, some ⟨0, 1, false⟩, some ⟨3, 1, true⟩⟩

def m0Table : q7 :=
  ⟨some ⟨1, 1, false⟩, some ⟨2, 0, true⟩, some ⟨2, 1, false⟩, some ⟨3, 1, false⟩,
   some ⟨0, 1, true⟩, some ⟨1, 0, false⟩, some ⟨0, 1, false⟩, none⟩

def qf (entries : List ℕ) : q2 := fun q a =>
  let v := entries[2*q.val+a.val]?.getD 16
  if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
    Stmt.write ⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩ (if v % 2 = 0 then Dir.right else Dir.left))

theorem eq_sp0_of_matches {M : q2} (hm : qd M sp0Table) (hMiss : ∃ q a, M q a = none) :
    M = qf [6,3,3,8,15,10,16,1] := by
  obtain ⟨qm, am, hMmiss⟩ := hMiss
  have hqm : qm = 3 ∧ am = 0 := by
    fin_cases qm <;> fin_cases am
    · exfalso; change M 0 0 = none at hMmiss; rw [hm 0 0 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 0 1 = none at hMmiss; rw [hm 0 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 1 0 = none at hMmiss; rw [hm 1 0 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 1 1 = none at hMmiss; rw [hm 1 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 2 0 = none at hMmiss; rw [hm 2 0 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 2 1 = none at hMmiss; rw [hm 2 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exact ⟨rfl, rfl⟩
    · exfalso; change M 3 1 = none at hMmiss; rw [hm 3 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
  rcases hqm with ⟨rfl, rfl⟩
  funext q a
  fin_cases q <;> fin_cases a
  · exact hm 0 0 _ rfl
  · exact hm 0 1 _ rfl
  · exact hm 1 0 _ rfl
  · exact hm 1 1 _ rfl
  · exact hm 2 0 _ rfl
  · exact hm 2 1 _ rfl
  · exact hMmiss
  · exact hm 3 1 _ rfl

theorem eq_sp1_of_matches {M : q2} (hm : qd M sp1Table) (hMiss : ∃ q a, M q a = none) :
    M = qf [6,4,11,6,16,13,2,15] := by
  obtain ⟨qm, am, hMmiss⟩ := hMiss
  have hqm : qm = 2 ∧ am = 0 := by
    fin_cases qm <;> fin_cases am
    · exfalso; change M 0 0 = none at hMmiss; rw [hm 0 0 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 0 1 = none at hMmiss; rw [hm 0 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 1 0 = none at hMmiss; rw [hm 1 0 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 1 1 = none at hMmiss; rw [hm 1 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exact ⟨rfl, rfl⟩
    · exfalso; change M 2 1 = none at hMmiss; rw [hm 2 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 3 0 = none at hMmiss; rw [hm 3 0 _ rfl] at hMmiss; simp [qn.command] at hMmiss
    · exfalso; change M 3 1 = none at hMmiss; rw [hm 3 1 _ rfl] at hMmiss; simp [qn.command] at hMmiss
  rcases hqm with ⟨rfl, rfl⟩
  funext q a
  fin_cases q <;> fin_cases a
  · exact hm 0 0 _ rfl
  · exact hm 0 1 _ rfl
  · exact hm 1 0 _ rfl
  · exact hm 1 1 _ rfl
  · exact hMmiss
  · exact hm 2 1 _ rfl
  · exact hm 3 0 _ rfl
  · exact hm 3 1 _ rfl

def runPos (tb : q7) : ℕ → q4 → Option q4
  | 0, c => some c
  | k + 1, c =>
    match tb.get c.state c.head with
    | none => none
    | some m => runPos tb k (c.move m)

theorem runPos_sound {M : q2} {tb : q7} (hm : qd M tb)
    (k : ℕ) (c : q4) {c' : q4} (h : runPos tb k c = some c') :
    M.multiStep c.view k = some c'.view := by
  induction k generalizing c with
  | zero =>
    simp only [runPos, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    simp only [runPos] at h
    cases ht : tb.get c.state c.head with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      rw [qo, step_move hm c m ht, Option.bind_some]
      exact ih (c.move m) h

theorem run_add (M : q2) (x : Cfg q1 qc) (m n : ℕ) :
    M.multiStep x (m + n) = (M.multiStep x m).bind (fun y => M.multiStep y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Machine.multiStep_succ, ih]
    cases M.multiStep x m <;> simp

theorem m0_not_halting {M : q2} (hm : qd M m0Table) (hHalts : M.IsHalting) : False := by
  have h85 : ∃ c85, runPos m0Table 85 qr = some c85 ∧
      q9 m0Table.flip 29 c85.state c85.head [] c85.ls = true := by
    refine ⟨(runPos m0Table 85 qr).getD qr, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨c85, hrun, hcyc⟩ := h85
  have hM85 : M.multiStep (Machine.init []) 85 = some c85.view := runPos_sound hm 85 qr hrun
  let cfg (tail : ListBlank q1) : Cfg q1 qc :=
    ⟨some c85.state, ⟨c85.head, ListBlank.mk c85.ls, tail⟩⟩
  have hEnter : ∃ tail, M.multiStep (Machine.init []) 85 = some (cfg tail) :=
    ⟨ListBlank.mk c85.rs, hM85⟩
  have hStep : ∀ tail, ∃ tail', M.multiStep (cfg tail) 29 = some (cfg tail') := by
    intro tail
    simpa [cfg] using qs hm hcyc tail
  have hRec (m : ℕ) : ∃ tail, M.multiStep (Machine.init []) (85 + 29 * m) = some (cfg tail) := by
    induction m with
    | zero => simpa using hEnter
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := hStep t
      refine ⟨t', ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, run_add M _ (85 + 29 * m) 29, ht]
      exact ht'
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
  obtain ⟨t, ht⟩ := hRec (k + 1)
  have hnone := Machine.multiStep_eq_none_mono hk (by omega : k + 1 ≤ 85 + 29 * (k + 1))
  rw [ht] at hnone
  contradiction

def qq (M : q2) : Prop :=
  (∃ q t, M.multiStep (Machine.init []) 68 = some ⟨some q, t⟩) ∧
  (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) ∧
  (∃ q a, M q a = none) ∧
  NoRepeatHyp M ∧
  M.IsHalting ∧
  (M ≠ qf [6,3,3,8,15,10,16,1] ∧ q5 M ≠ qf [6,3,3,8,15,10,16,1]) ∧
  (M ≠ qf [6,4,11,6,16,13,2,15] ∧ q5 M ≠ qf [6,4,11,6,16,13,2,15])

theorem reindex23_invol (M : q2) : q5 (q5 M) = M := by
  funext q a
  have hinv : qb (qb q) = q := by fin_cases q <;> decide
  simp only [q5, hinv]
  cases M q a with
  | none => rfl
  | some p =>
    rcases p with ⟨s, b⟩
    cases s with
    | none => rfl
    | some s =>
      have hs : qb (qb s) = s := by fin_cases s <;> decide
      simp [hs]

theorem goodMachine_reindex23 {M : q2} (hG : qq M) :
    qq (q5 M) := by
  obtain ⟨⟨q0, t0, hRun⟩, hForm, ⟨qm, am, hMiss⟩, hLoop, hHalts, ⟨hsp0, hsp0'⟩, ⟨hsp1, hsp1'⟩⟩ := hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hsp0', by rwa [reindex23_invol]⟩, ⟨hsp1', by rwa [reindex23_invol]⟩⟩
  · refine ⟨qb q0, t0, ?_⟩
    rw [← qw, qk, hRun]; rfl
  · intro q a
    rcases hForm (qb q) a with h | ⟨q', z, h⟩
    · left; simp [q5, h]
    · right; exact ⟨qb q', z, by simp [q5, h]⟩
  · exact ⟨qb qm, am, by
      have : qb (qb qm) = qm := by fin_cases qm <;> decide
      simp [q5, this, hMiss]⟩
  · intro i p q a side near fixed hp hle cfg hEnter hCycle
    let cfgM : ListBlank q1 → Cfg q1 qc := fun tail =>
      let free := near.foldr ListBlank.cons tail
      ⟨some (qb q), if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩
    have hmap : ∀ tail, qp (cfgM tail) = cfg tail := by
      intro tail
      have : qb (qb q) = q := by fin_cases q <;> decide
      simp [qp, cfgM, cfg, this]
    apply hLoop i p (qb q) a side near fixed hp hle
    · obtain ⟨tail, ht⟩ := hEnter
      rw [← qw, qk] at ht
      cases hMi : M.multiStep (Machine.init []) i with
      | none => simp [hMi] at ht
      | some c' =>
        simp only [hMi, Option.map_some, Option.some.injEq] at ht
        refine ⟨tail, ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [qp, cfg, Cfg.mk.injEq] at ht
        rcases ht with ⟨hq', ht'⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = qb q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht']
    · intro tail
      obtain ⟨tail', ht'⟩ := hCycle tail
      rw [← hmap tail, qk] at ht'
      cases hMp : M.multiStep (cfgM tail) p with
      | none => simp [hMp] at ht'
      | some c' =>
        simp only [hMp, Option.map_some, Option.some.injEq] at ht'
        refine ⟨tail', ?_⟩
        congr 1
        obtain ⟨q', t'⟩ := c'
        simp only [qp, cfg, Cfg.mk.injEq] at ht'
        rcases ht' with ⟨hq', ht''⟩
        cases q' with
        | none => simp at hq'
        | some q' =>
          simp only [Option.map_some, Option.some.injEq] at hq'
          have : q' = qb q := by rw [← hq']; fin_cases q' <;> decide
          simp [this, ht'']
  · obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hHalts
    refine (Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k, ?_⟩
    unfold Machine.HaltsAfter
    rw [← qw, qk, hk]; rfl

def qg (tb : q7) : Prop :=
  tb.t20 = none ∧ tb.t21 = none ∧ tb.t30 = none ∧ tb.t31 = none ∧
  (∀ q a m, tb.get q a = some m → m.state = 0 ∨ m.state = 1)

theorem matches_reindex23 {M : q2} {tb : q7}
    (hm : qd M tb) (h01 : qg tb) : qd (q5 M) tb := by
  intro q a m hget
  have hms := h01.2.2.2.2 q a m hget
  have hq : q = 0 ∨ q = 1 := by
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · fin_cases a <;> simp [q7.get, h01.1, h01.2.1] at hget
    · fin_cases a <;> simp [q7.get, h01.2.2.1, h01.2.2.2.1] at hget
  have hsq : qb q = q := by rcases hq with rfl | rfl <;> decide
  have hsm : qb m.state = m.state := by rcases hms with h | h <;> rw [h] <;> decide
  simp only [q5, hsq, hm q a m hget, qn.command, Option.map_some, hsm]

theorem histValid_reindex23 {M : q2} {hist : List q6}
    (hv : qj M hist)
    (h01 : ∀ h ∈ hist, h.c.state = 0 ∨ h.c.state = 1) :
    qj (q5 M) hist := by
  intro h hh
  have ⟨hle, hrun⟩ := hv h hh
  refine ⟨hle, ?_⟩
  rw [← qw, qk, hrun]
  have hs : qb h.c.state = h.c.state := by
    rcases h01 h hh with hs | hs <;> rw [hs] <;> decide
  simp [qp, q4.view, hs]

-- ============================================================
-- Stateful DFS Tree Verifier
-- ============================================================

def holes (tb : q7) : Finset Key :=
  Finset.univ.filter fun k => tb.get k.1 k.2 = none

theorem holes_set (tb : q7) (q : qc) (a : q1) (m : qn) :
    holes (tb.set q a m) = (holes tb).erase (q, a) := by
  ext ⟨q', a'⟩
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    simp [q7.get_set_self]
  · simp [q7.get_set_ne tb m e, e]

def moves12 : List qn :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩]

def moves16 : List qn :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

def ql (used2 : Bool) : List qn :=
  if used2 then moves16 else moves12

theorem mem_movesAllowed (used2 : Bool) (m : qn) (h : used2 = false → m.state ≠ 3) :
    m ∈ ql used2 := by
  obtain ⟨q, a, d⟩ := m
  cases used2
  · have h3 := h rfl
    fin_cases q <;> fin_cases a <;> cases d <;> simp_all [ql, moves12]
  · fin_cases q <;> fin_cases a <;> cases d <;> simp [ql, moves16]

inductive StepResult where
  | rep
  | done
  | missing (q : qc) (a : q1) (rem : ℕ) (cur : q6) (prev : List q6)

def checkMoves (f : qn → List ℕ → Option (List ℕ)) : List qn → List ℕ → Option (List ℕ)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => checkMoves f ms rest

theorem checkMoves_each {f : qn → List ℕ → Option (List ℕ)} {ms : List qn}
    {a b : List ℕ} (h : checkMoves f ms a = some b) {m : qn} (hm : m ∈ ms) :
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

theorem usesOnly01_set {tb : q7} (h01 : qg tb) {q : qc} {a : q1} {m : qn}
    (hq : q = 0 ∨ q = 1) (hm : m.state = 0 ∨ m.state = 1) :
    qg (tb.set q a m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.2.1
  · intro q' a' m' hh
    by_cases e : (q', a') = (q, a)
    · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      rw [q7.get_set_self] at hh
      exact (Option.some.inj hh) ▸ hm
    · rw [q7.get_set_ne tb m e] at hh
      exact h01.2.2.2.2 q' a' m' hh

def qy (stop : ℕ) (tb : q7) : ℕ → q6 → List q6 → StepResult
  | 0, _, _ => .done
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      let nc := cur.c.move m
      let nstep := cur.step + 1
      let npos := if m.left then cur.pos - 1 else cur.pos + 1
      let ncur : q6 := ⟨nstep, npos, nc⟩
      let nprev := cur :: prev
      if Nat.beq nstep stop &&
          findRep tb ncur nprev then
        .rep
      else
        qy stop tb rem ncur nprev

theorem limitedStep_sound (stop : ℕ) {M : q2} {tb : q7} (hm : qd M tb)
    (hG : qq M)
    {used2 : Bool} {rem : ℕ} {cur : q6} {prev : List q6}
    (hsum : cur.step + rem = 107)
    (hv : qj M (cur :: prev))
    (h01 : used2 = false → qg tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) :
    match qy stop tb rem cur prev with
    | .rep => False
    | .done => True
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧
      qj M (cur' :: prev') ∧
      (used2 = false → qg tb ∧ ∀ h ∈ cur' :: prev', h.c.state = 0 ∨ h.c.state = 1) := by
  induction rem generalizing cur prev with
  | zero => simp [qy]
  | succ rem ih =>
    unfold qy
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv, h01⟩
    | some m =>
      simp only
      have ⟨hcur_le, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : q6 := ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : qj M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      have hn01 : used2 = false → qg tb ∧ ∀ h ∈ ncur :: cur :: prev, h.c.state = 0 ∨ h.c.state = 1 := by
        intro hu
        have ⟨u, hprev01⟩ := h01 hu
        refine ⟨u, fun h hh => ?_⟩
        rcases List.mem_cons.mp hh with rfl | hh'
        · have hms := u.2.2.2.2 cur.c.state cur.c.head m ht
          cases hd : m.left <;> simpa [ncur, q4.move, hd] using hms
        · exact hprev01 h hh'
      by_cases hrep : (Nat.beq (cur.step + 1) stop && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv hn01


def stopAt (tag : ℕ) : ℕ :=
  match tag with
  | 1 => 6 | 2 => 12 | 3 => 24 | 4 => 48 | 5 => 107 | _ => 0

def qz (tag : ℕ) (tb : q7) (rem : ℕ) (cur : q6) (prev : List q6) : StepResult :=
  if Nat.beq tag 6 then .done else qy (stopAt tag) tb rem cur prev

theorem advisedStep_sound (tag : ℕ) {M : q2} {tb : q7} (hm : qd M tb)
    (hG : qq M)
    {used2 : Bool} {rem : ℕ} {cur : q6} {prev : List q6}
    (hsum : cur.step + rem = 107)
    (hv : qj M (cur :: prev))
    (h01 : used2 = false → qg tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) :
    match qz tag tb rem cur prev with
    | .rep => False
    | .done => True
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧
      qj M (cur' :: prev') ∧
      (used2 = false → qg tb ∧ ∀ h ∈ cur' :: prev', h.c.state = 0 ∨ h.c.state = 1) := by
  by_cases h : Nat.beq tag 6 = true
  · simp [qz, h]
  · simpa only [qz, if_neg h] using limitedStep_sound (stopAt tag) hm hG hsum hv h01

def guidedTree : ℕ → Bool → q7 → ℕ → q6 → List q6 → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [] => none
  | holesLeft + 1, used2, tb, rem, cur, prev, code :: certs =>
    match qz (code % 8) tb rem cur prev with
    | .rep => some ((code >>> 3) :: certs)
    | .done =>
      match certs with
      | [] => none
      | v :: rest =>
        if Nat.beq v 0 then
          if tb == sp0Table || tb == sp1Table || tb == m0Table then some ((code >>> 3) :: rest) else none
        else if qv tb v then some ((code >>> 3) :: rest) else none
    | .missing q a rem' cur' prev' =>
      if rem' ≤ 39 then none
      else if Nat.beq holesLeft 0 then some ((code >>> 3) :: certs)
      else
        checkMoves (fun m rest =>
          guidedTree holesLeft (used2 || Nat.beq m.state.val 2) (tb.set q a m) rem' cur' prev' rest)
          (ql used2) ((code >>> 3) :: certs)

theorem qa {holesLeft : ℕ} {used2 : Bool} {tb : q7}
    {rem : ℕ} {cur : q6} {prev : List q6} {a b : List ℕ}
    (hCount : (holes tb).card ≤ holesLeft)
    (hCheck : guidedTree holesLeft used2 tb rem cur prev a = some b) :
    ∀ M : q2, qq M → qd M tb →
      cur.step + rem = 107 →
      qj M (cur :: prev) →
      (used2 = false → qg tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
      False := by
  induction holesLeft generalizing used2 tb rem cur prev a b with
  | zero => simp [guidedTree] at hCheck
  | succ holesLeft ih =>
    intro M hG hm hsum hv hu
    cases a with
    | nil => simp [guidedTree] at hCheck
    | cons code a =>
      unfold guidedTree at hCheck
      have hstep := advisedStep_sound (code % 8) hm hG hsum hv hu
      cases hsl : qz (code % 8) tb rem cur prev with
      | rep => rw [hsl] at hstep; exact hstep
      | done =>
        simp only [hsl] at hCheck
        cases a with
        | nil => simp at hCheck
        | cons v rest =>
          simp only at hCheck
          by_cases hv0 : Nat.beq v 0 = true
          · simp only [hv0, ↓reduceIte] at hCheck
            split at hCheck
            · rename_i hsp
              simp only [Bool.or_eq_true, beq_iff_eq] at hsp
              rcases hsp with (rfl | rfl) | rfl
              · exact hG.2.2.2.2.2.1.1 (eq_sp0_of_matches hm hG.2.2.1)
              · exact hG.2.2.2.2.2.2.1 (eq_sp1_of_matches hm hG.2.2.1)
              · exact m0_not_halting hm hG.2.2.2.2.1
            · simp at hCheck
          · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hCheck
            split at hCheck
            · rename_i hcert
              have hns := certificate_sound hcert
              obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hG.2.2.2.2.1
              exact cannot_stop_run hm qr hns (k + 1) hk
            · simp at hCheck
      | missing q a rem' cur' prev' =>
        simp only [hsl] at hCheck hstep
        by_cases hlast : rem' ≤ 39
        · simp [hlast] at hCheck
        simp only [hlast, if_false] at hCheck
        obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hu'⟩ := hstep
        have hcur'_run := (hv' cur' (List.mem_cons_self ..)).2
        -- This branch is reached strictly before step 68.
        have hM_def : ∃ q' z, M q a = some (some q', z) := by
          rcases hG.2.1 q a with hMnone | hMsome
          · have hnone_next : M.multiStep (Machine.init []) (cur'.step + 1) = none := by
              rw [Machine.multiStep_succ, hcur'_run]
              simp [Machine.step, q4.view, hq_eq, ha_eq, hMnone]
            have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur'.step + 1 ≤ 68)
            obtain ⟨q0, t0, hrun107⟩ := hG.1
            rw [h107] at hrun107
            contradiction
          · exact hMsome
        obtain ⟨q', ⟨w, d⟩, hMqa⟩ := hM_def
        split at hCheck
        · -- holesLeft == 0: (holes tb).card ≤ 1 and (q, a) ∈ holes tb, so M has no none!
          rename_i h0
          have h0' : holesLeft = 0 := Nat.eq_of_beq_eq_true h0
          have hmem : (q, a) ∈ holes tb := by simp [holes, hnone]
          have hcard1 : (holes tb).card = 1 :=
            le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hmem⟩)
          obtain ⟨qm, am, hMmiss⟩ := hG.2.2.1
          have hqm_mem : (qm, am) ∈ holes tb := by
            simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hget : tb.get qm am with
            | none => rfl
            | some m =>
              have := hm qm am m hget
              rw [hMmiss] at this
              simp [qn.command] at this
          have heq_key : (qm, am) = (q, a) := by
            have hsub : ({(q, a)} : Finset Key) ⊆ holes tb := Finset.singleton_subset_iff.mpr hmem
            have hEq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
            rw [← hEq, Finset.mem_singleton] at hqm_mem
            exact hqm_mem
          rcases Prod.mk.inj heq_key with ⟨rfl, rfl⟩
          rw [hMmiss] at hMqa
          contradiction
        · -- Branch on ql used2
          let m : qn := ⟨q', w, match d with | .left => true | .right => false⟩
          have hm_cmd : M q a = m.command := by
            cases d <;> simpa [m, qn.command] using hMqa
          have hmem_hole : (q, a) ∈ holes tb := by simp [holes, hnone]
          have hcard_next : (holes (tb.set q a m)).card ≤ holesLeft := by
            rw [holes_set, Finset.card_erase_of_mem hmem_hole]
            omega
          by_cases hswap : used2 = false ∧ q' = 3
          · rcases hswap with ⟨hu2, rfl⟩
            have ⟨h01, hprev01⟩ := hu' hu2
            let m2 : qn := ⟨2, w, match d with | .left => true | .right => false⟩
            have hmem_m2 : m2 ∈ ql used2 := mem_movesAllowed used2 m2 (by simp [m2])
            obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck hmem_m2
            have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
            have hsq : qb q = q := by rcases hq01 with rfl | rfl <;> decide
            have hM2qa : (q5 M) q a = m2.command := by
              cases d <;> simp [q5, hsq, hm_cmd, m, m2, qn.command, swap23_3]
            have hcard2 : (holes (tb.set q a m2)).card ≤ holesLeft := by
              rw [holes_set, Finset.card_erase_of_mem hmem_hole]
              omega
            exact ih hcard2 hxy (q5 M) (goodMachine_reindex23 hG)
              (matches_set (matches_reindex23 hm h01) hM2qa) hsum'
              (histValid_reindex23 hv' hprev01) (by simp [m2])
          · have hmem_m : m ∈ ql used2 :=
              mem_movesAllowed used2 m (fun hu2 h3 => hswap ⟨hu2, h3⟩)
            obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck hmem_m
            refine ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv' ?_
            intro hnext_u2
            simp only [Bool.or_eq_false_iff] at hnext_u2
            have ⟨h01, hprev01⟩ := hu' hnext_u2.1
            have hq01 : q = 0 ∨ q = 1 := hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
            have hm01 : m.state = 0 ∨ m.state = 1 := by
              have hne2 : q' ≠ 2 := by intro h2; subst h2; simp [m] at hnext_u2
              have hne3 : q' ≠ 3 := fun h3 => hswap ⟨hnext_u2.1, h3⟩
              fin_cases q' <;> simp_all [m]
            exact ⟨usesOnly01_set h01 hq01 hm01, hprev01⟩

def qu (tb : q7) (used2 : Bool) (rem : ℕ) (cur : q6) (prev : List q6) : Prop :=
  ∀ M : q2, qq M → qd M tb →
    cur.step + rem = 107 →
    qj M (cur :: prev) →
    (used2 = false → qg tb ∧ ∀ h ∈ cur :: prev, h.c.state = 0 ∨ h.c.state = 1) →
    False

private theorem mk_good_ne_sp1 (M : q2) (h : M 1 0 ≠ some (some 2, Stmt.write 1 Dir.left))
    (h2 : M 1 0 ≠ some (some 3, Stmt.write 1 Dir.left)) :
    M ≠ qf [6,4,11,6,16,13,2,15] ∧ q5 M ≠ qf [6,4,11,6,16,13,2,15] := by
  refine ⟨fun heq => h (by rw [heq]; rfl), fun heq => h2 ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  have hrhs : qf [6,4,11,6,16,13,2,15] 1 0 = some (some 2, Stmt.write 1 Dir.left) := rfl
  rw [hrhs] at h10
  simp only [q5, swap23_1] at h10
  cases hM : M 1 0 with
  | none => simp [hM] at h10
  | some p =>
    rcases p with ⟨s, z⟩
    cases s with
    | none => simp [hM] at h10
    | some s =>
      simp only [hM, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h10
      rcases h10 with ⟨hs, hz⟩
      have hs3 : s = 3 := by revert hs; fin_cases s <;> decide
      subst hs3; subst hz; rfl

private theorem mk_good_ne_sp0 (M : q2) (h : M 1 0 ≠ some (some 0, Stmt.write 1 Dir.left)) :
    M ≠ qf [6,3,3,8,15,10,16,1] ∧ q5 M ≠ qf [6,3,3,8,15,10,16,1] := by
  refine ⟨fun heq => h (by rw [heq]; rfl), fun heq => h ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  have hrhs : qf [6,3,3,8,15,10,16,1] 1 0 = some (some 0, Stmt.write 1 Dir.left) := rfl
  rw [hrhs] at h10
  simp only [q5, swap23_1] at h10
  cases hM : M 1 0 with
  | none => simp [hM] at h10
  | some p =>
    rcases p with ⟨s, z⟩
    cases s with
    | none => simp [hM] at h10
    | some s =>
      simp only [hM, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h10
      rcases h10 with ⟨hs, hz⟩
      have hs0 : s = 0 := by revert hs; fin_cases s <;> decide
      subst hs0; subst hz; rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_0 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 0, false⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x124a498400033cc34124d349600049209209249040248201a09a0c041048200009e4120936d04024d80820980000f20904c34d34180a209049ac8201441049279a0824920924800824824826db6db00071e0924d341049241249349249049040361a4000120924104124124136d868209248249049049049000300009a00209249a6924824820924900100dbcd04924924820924824924924920920806826830004124820826924824924920926920826000036824124924926c248249249a498cd040a4934136db0c0098c8269a0000120d04db6c30026124904130d34d349049024b4100004d26104d24004124924100030d34c27900820000820020104c34d34924130c30da4da7984d2490248, 1130383991181505, 1128185100044353, 365399103964897076967743171740240873249883321154, 4153049406159124849731669713328262698878112008606895405297787329162115395083023393932825672345943586230696892378070418147771901580291190239938555485070105537807488157761893958, 2076195733907563424423218752919705972513283005990311738559370344476956089397873526294484106327678660, 354123283435968, 
    283958550204864, 283958550204864, 638763511499107679325966391126393200634711396606467059220997789302805842380876417924522708548251717, 91366501655131037985663318136427239530093886274, 283958550204864, 3114332582089866865587314485581906852615126420036066980425154611558337586783094927486385258698720580, 
    2076195733907563424423218752919705977980083346507057434696909808961440783292019391603307764179328708]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_1 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 0, true⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x24b269a69b0c04904d38db01009c09a69a6c301241ac980020830d800000000001800019b91b6c001b6000184986d87802524934d34d86034c679b4d00006984d34d36180d309248308009a6c26824824d44db0000180b36d3520cc0602cda69b0c06906dc6db0000db09b69a6c301a41a0c04004100c009b6d04db6c30000036f3cdb6c04d04d65934101b60924d34d341013609a6d36000924135934d040060249b4da0c049061361b4180020904000100124186186d860018008000040041041000000001009a4d34106924134934d0403cc26934d041a49009b6db6c00036c2cdb7336000db0b369a6c301a4135a36c04038c26da69b0c06908836c3cc00036c261800361b0c3018cc36f38f301bc126e28d001b8d04db4a26d36224166d34d86034c6cdb6d8003cd84db4d36180d20d0602092c9b8d04db4826d36e240001879e6de6c2cc24930e36db0c00d8c126db00001b0c36db6c300361a4d80020926da6900000036e36da08001849b6db4804924d24d36180101964d34000124124934d860248249208261a69b49209209acc36db6c30036186e36c06000030db6db0c00d86b26180c36f36dbc031800de7236c36dc0db6e48e00c061b79b8de01349c6db6d86006067934d00006986db6db6180db0926830904926d2682480c800004024101980036186de0124000100820000800920c008208001a4da59001200000001009240069369a41308001a4da590db20024b3cf20db6008db8e3c33c90492cdb48269009200008249208248009241248200000369849201240001049240208009a6d248261000349b5b609c7000db6dc6c36d801b6db6d84920424800020120820920000804920904000d26d248049000041249049200249b4920984000d26d26826db0036db6db0db6006db6db612480, 1128322409042113, 1128184970088641, 1128253685371073, 1128253618194497, 1128665935054913, 1128665935054913, 
    1128322408978625, 1128184898717761, 1128184898717761, 1128253618194497, 1128665935054913, 2923371238340061865343368227926343987563549766466, 
    1128665935054913, 1128184970025153, 1128185100044353, 133816258058848940926468124843190183060244707070977878120964413137345923864021859638157100446900484, 66441797783171491808080836178675739982439706226983392600694744699229628488636714238991870945684147396, 132879538548455479010670491505896146271138793778095168540268361923357752780640185758681932700500156676, 
    290555619840448, 290555619840448, 1128322476153025, 1128322409042113, 1128253685371073, 99891607233880560330628571490009752224789020271927948280532930767981830340586766790500337700535959700591620706731587415023122358876763790690549557391399923275061893196638955757850472610175927460922363362505436879898884141684461796698699331509206647701950518322226516002996202853265896253475926798801263512030416017404252734902822973784651862329790044249304449174201940398409297759137400934247959494502991622088102398165157462931378767927872732510290814351976338910658671719622921325085850307231805571392829998973771898161340013011052424548340506161340947804136833797584415997097072529070816738017902693145072242914697799902668653894188883221804152618649181809569817156685324319020611505049568063719825440158923109198390984633226971367854323487534578607100189715335162108334932054996527413961140200134573670325492896268298686867312748584210466257588137918018805886424325434982614645604707021991706860099860807166487056153703998259729256643436674809299984688054209379686336449396797452720484085861807093898223827893075591290047923256046235208496528180170526639981746649352615224740741023254721522732343108592715139929890269115325661181230403475468834474406296360258598043352804656624596599882059221928116026762921657264440775042132, 
    1128185037199553, 1128184970088641, 3957317558990021763896597074513483777321156805350689660184779155668186796641584776610130369817004664743966618729157637333945775665309284335129430047629605578506187959930150470, 3957317558990021763896597074513483777321179430508008949843914401840611926891679826522145216615943444482926970830029219585733195874021530996831939694250207091012304685431217734, 290555619840448, 290555619840448, 
    1461529513368780940808987017555877737785634853699, 2923371238321452602275896138018807016802232578882, 1128184898717761, 1128184898717761, 1128184898717761, 1128184898717761, 
    79449387438528, 589639962596288, 290555619971520, 589906250568640, 960962621259340297057677422063182476857708814791000968182031025767761290532114054662934279788436017963666500033200301788866773997472270197641447516704438617612315754716475510308692333129850293380266692545289165189736825254535594466821305412451460978583798281246991112, 1128185175747393, 
    1128185175747393, 3957340674509873768378188911914518212778801862219515202564758153999156833648264956248390091894313399019976387632674268808101369649183063890375506523245286460653860320207435334, 33222925915530249330393399661577410146221186406382724844132034808863213295614335035917564742207594756, 589639963120576, 589906251092928, 871389817738176, 
    589906251092928, 290555619971520, 3957287367290624894035598853668097132687774399588490607998728059317599850749494701903335639326607307409515041786847820486116239838392326199466720711843195112146987716955387974, 871389817213888, 362919376458176, 290555619971520, 
    362919376458176, 290555619971520, 362919376458176, 290555619971520, 589906250568640, 1128185175747393, 
    1128185175747393, 572314064786368, 11908007530436053810993964339550845021140997921401489821610122258966937756248230340407420845976550139534016306241194440686255282454902209499860554368512687680045642404686985887704831273274834615507099618147273670620964786414560262975582402050980507387419745571238920956232656817771926423556035064731113940124869762048360666906187822026842386038939962384230422701451460528357877451171588891843796123898478744228834471175296691452019882893694959339391779325088097168372482537624046143794535302669631373892573514744325406142226457082666863188835471466619981883580558960059056382014969911656343765695794231181420200500130664191471055499789044762554427190203702110082941182445747351059828373322568226456531725393211783153960840529795259415815418734824402354712457959514614696929377722723462178179443171913686244764879179915903000867826075583146563753425750182988320148220780878866151006211397163154764089822491314078137416299831631086034248673415500002509000926608624477641285858209226393575546250422765373621355237414972021443996227306219892155296063748934345782823445103778006691905572252636977851466397038878241731192297099822525760687511178742602531940851860469462347595611119863601959067989310549928508648233414606718972757, 572314064786368, 290555620233664, 290555620233664, 
    531566814648517978207501577992281223225957562689410909010909477636145889558758213277082330530778934468, 290555619971520, 3957317558990021763896597074513483777321156805350689660184779155668186796641584776610130369817004664743966618729157637333945775665309284335129430047629605578506187959930150470, 3957317558990021763896597074513483777321179430508008949843914401840611926891679826522145216615943444482926970830029219585733195874021530996831939694250207091012304685431217734]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_4 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨1, 0, false⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x124a6db6db69368401a4d44964920000926924924904026da69a4d20004db4d349a4000930d30da4da000482000412092086482c9240001209040048208049279a49208209249a4924824826db6db71e0000924d34924104124934924924904db6da4da0100936de69248208208261a48208209241041241241248209248248249049049249009b6db4da4da6906934d24924820824db49249249209b69a6934830136d24926d24824d36d36936826134c20924824826da49a4980104db49209209200a4938db6db6db080c9269adb20100db6db6db6c201249349024b81b0c06db41869a00269a4920100000000120124986824924830c30da6db51808261a69a4820d36c36936d26124800924924831030db6db7984d2490248, 1132582949492929, 286156768940480, 145419280585152, 286156768940480, 286156768940480, 286156768940480, 
    426761113309632, 286156768940480, 88528152185409, 88528152185409, 286156768940480]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_5 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨1, 0, true⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x229249249a692c926000124924924980804d34d34d400009a4d34926104126d34d24984100006184000000934000120124104905904000024920804984100924925934d3d9300009249200061c6dc79b09b6d86db6de6c04936f36f66e36d84d34d36920101968d34d34820124d34da48040649349209249269a4936980804924b248269a0024104d30924904804134c208261a4954c30924904924d34c30c30da4d24d849269a6006b2cdb618450, 1130521365121089, 1130383926167617, 1130383992164545, 1130452577419329, 290554681233856, 290554681233856, 
    735045141664704, 308438925054912, 589905311830976, 1130452710723777, 1130452710723777, 149817327096256, 
    290554815451584, 580834475119552, 11507228419573289408614916196888154110077174595, 290554815451584]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_8 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨2, 0, false⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x124a49a4924924d269e0000934d24924c04020826930f00004824d2000092092492490402480cb2692cf36f3cf3018092492592410433ce68f3cc36c249649249049000300209a00009249241041241249649249049009249249249249a68208249249249209208209a4c360001249248208248249249249209200924b4d30d34d00004d34c34d34104130c34d34da49009a0020820000c30d34d36924124d00034d34d24904104c3492492410248, 79449387438528, 149817327096256, 290554815451584, 290554815451584, 290554815451584, 290554815451584, 
    290554815451584, 149817327096256, 290554815451584, 290554815451584, 290554815451584, 290554815451584, 
    290554815451584, 290555620757952, 290555620757952, 88253542697025, 149675458957760]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_9 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨2, 0, true⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x22924924928e36e3cdc0000934d259280001269249b4900c041001001b0000904d240001241badbb1b6c0a0249249b0804d009149209209249200041049209a0db0924824924826104d049a6c00024130100180000920006db6dbce30b09186dbcd86020824924926d80008f36db6e309248249249a6104920924920000924c24924c20836d04904d00000804126986920d341241340001200041449879b0936d84d36d800000049269a49208201049a41248205249248249040249249249249209a6924136030124904924924824904904d000049b6d86da6d24824db6d341b6c301041249a492482492412492492080, 1134850761429953, 1134782245514049, 818783921166709118066698725725881366947667094225228184714991456056091619568544099113791838402169530250058676024429793666892672165044120315040601205611771367809459306701456472100661027706902479237825725479564257465949941172216575374659335122883992556783555987955941050119922358925163278037033526047553410345842124307225280203244218861715068807574175702551345065348871105518155, 480481084203240450432080877190139154811989515053442435874789679711051441878947742999308991867259810455178929306174411043647158238990012390174971447523251346845261735809792534494360571389852383644920529181788705463993908147776879898660215625348204456461729793246959113, 1134781976873025, 149817327096256, 
    290554815451584]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_12 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨3, 0, false⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x124a49269a49269a49201009249a69248248249269801008209249a69248248208a493cdb8f3cf30180d24934d00134d041049024b4d30c04da4104d34c30134904130d30d34d80000800000000820d34c34d34104130db0da4da1804d34d00004d24904d3400412492410248, 74852829499585, 299350908473792, 299350908473792, 299350908473792, 299350908473792]) (b := [0]) (by decide) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_b8_15_13 : qu ⟨some ⟨1, 1, false⟩, none, some ⟨2, 0, false⟩, none, some ⟨3, 1, true⟩, none, some ⟨3, 0, true⟩, none⟩ true 104 ⟨3, 129, ⟨3, [1], 0, [1]⟩⟩ [⟨2, 130, ⟨2, [0, 1], 0, []⟩⟩, ⟨1, 129, ⟨1, [1], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine qa (holesLeft := 4) (a := [0x124a4d34964d349249301009b6924d361041249249a4c2482db2db64b04904d349001008209b6924100124124924924804026da4824984900924928e36e3d1c0000924924920926e00104930230db0020824c04836c00804924926da69e0000926925926104124da69a70208649649208269c0820920924926924924d84904924936d24926c208248249241009a6c30920920924920004904100180c309249249248241209209a4da0000000004800020986d04d26c04824920804926186f30006db6c309249241248201049208269869209209241349000009261041201340249049254208241061b49b4300936d801b6e36d849200009a49209248208241248205249248249248249249049249040249b4c04824904924124924920924904d26d06024db6006db8db612490402492082492492092492080, 23014457560917385301969830696113236373271491394, 4169565881362077212660851155996506481707611342567675281637298081387612534227428990428032550565521795185925276334619633973587839830351751452761531630999914558983472905455661638, 1038343154854761125642749648409976747267357263027445512656581079382127357147827602280673836171055428, 91701014069372659985672593267478796450272392002, 149817327096256, 154073505468864, 
    290554815451584, 294810993824192, 294810993824192, 294819717976512, 294819852194240, 294819717976512, 
    312429352326080, 294819852194240, 312429352326080, 290555620757952]) (b := [0]) (by decide) ?_
  decide +kernel

theorem no_repeat {M : Machine (Fin 2) (Fin 4)} (halts : M.IsHalting)
    {i p : ℕ} (hp : 0 < p) {α : Type} (cfg : α → Cfg (Fin 2) (Fin 4))
    (entered : ∃ v, M.multiStep (Machine.init []) i = some (cfg v))
    (cycle : ∀ v, ∃ w, M.multiStep (cfg v) p = some (cfg w)) : False := by
  have recur (m : ℕ) : ∃ v, M.multiStep (Machine.init []) (i + p * m) = some (cfg v) := by
    induction m with
    | zero => simpa using entered
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := cycle v
      refine ⟨w, ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, run_add M _ (i + p*m) p, hv]
      exact hw
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp halts
  obtain ⟨v, hv⟩ := recur (k + 1)
  have hle : k + 1 ≤ i + p * (k + 1) := by
    have := Nat.mul_le_mul_right (k+1) hp
    omega
  have hnone := Machine.multiStep_eq_none_mono hk hle
  rw [hv] at hnone
  contradiction

set_option maxRecDepth 10000 in
private theorem freeze {M : q2} (halts : M.IsHalting)
    (late : ¬ M.HaltsAfter (Machine.init []) 68) :
    ∃ P : q2, P.IsHalting ∧
      (∃ q t, P.multiStep (Machine.init []) 68 = some ⟨some q,t⟩) ∧
      (∀ q a, P q a = none ∨ ∃ r z, P q a = some (some r,z)) ∧
      (∃ q a, P q a = none) ∧
      (∀ i ≤ 68, P.multiStep (Machine.init []) i = M.multiStep (Machine.init []) i) ∧
      (∀ i < 68, ∀ q t, M.multiStep (Machine.init []) i = some ⟨some q,t⟩ →
        P q t.head = M q t.head) := by
  classical
  let start : Cfg q1 qc := Machine.init []
  have alive (i : ℕ) (hi : i ≤ 69) : M.multiStep start i ≠ none :=
    fun h => late (Machine.multiStep_eq_none_mono h hi)
  let seen (q : qc) (a : q1) : Prop := ∃ i < 68, ∃ t : Tape q1,
    M.multiStep start i = some ⟨some q,t⟩ ∧ t.head = a
  let P : q2 := fun q a => if seen q a then M q a else none
  have used {q a} (h : seen q a) : ∃ r z, M q a = some (some r,z) := by
    obtain ⟨i, hi, t, ht, rfl⟩ := h
    have ha := alive (i+1+1) (by omega)
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ht] at ha
    cases hc : M q t.head with
    | none => simp [Machine.step, hc] at ha
    | some entry =>
      obtain ⟨s,z⟩ := entry
      cases s with
      | none => simp [Machine.step, hc] at ha
      | some s => exact ⟨s,z,rfl⟩
  have same (i : ℕ) (hi : i < 68) (q : qc) (t : Tape q1)
      (ht : M.multiStep start i = some ⟨some q,t⟩) : P q t.head = M q t.head := by
    exact if_pos ⟨i, hi, t, ht, rfl⟩
  have agree (i : ℕ) (hi : i ≤ 68) : P.multiStep start i = M.multiStep start i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih (by omega)]
      cases h : M.multiStep start i with
      | none => rfl
      | some c =>
        obtain ⟨q,t⟩ := c
        cases q with
        | none => rfl
        | some q => simp [Machine.step, same i (by omega) q t h]
  have restrictRun (i : ℕ) : P.multiStep start i = none ∨
      P.multiStep start i = M.multiStep start i := by
    induction i with
    | zero => exact Or.inr rfl
    | succ i ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ]
      rcases ih with hi | hi
      · simp [hi]
      · rw [hi]
        cases hc : M.multiStep start i with
        | none => exact Or.inl rfl
        | some c =>
          obtain ⟨q,t⟩ := c
          cases q with
          | none => exact Or.inl rfl
          | some q => by_cases h : seen q t.head <;> simp [Machine.step,P,h]
  obtain ⟨k,hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp halts
  have haltP : P.IsHalting := by
    apply (Machine.isHalting_iff_exists_haltsAt P).mpr
    refine ⟨k,?_⟩
    rcases restrictRun (k+1) with h | h
    · exact h
    · exact h.trans hk
  obtain ⟨q,t,ht⟩ := Machine.exists_of_not_haltsAfter M (Machine.init []) 68 late
  refine ⟨P, haltP, ⟨q,t,(agree 68 (by decide)).trans ht⟩, ?_, ?_, agree, same⟩
  · intro q a
    by_cases h : seen q a
    · exact Or.inr (by simpa [P,h] using used h)
    · exact Or.inl (by simp [P,h])
  · by_contra! all
    apply Machine.not_isHalting_of_forall_isSome P _ haltP
    intro q a
    by_cases h : seen q a
    · simpa [P,h] using used h
    · exact (all q a (by simp [P,h])).elim

private theorem prefixMatches {M : q2} {r : qc} {w : q1} {left : Bool}
    (h0 : M 0 0 = some (some 1, Stmt.write 1 .right))
    (h1 : M 1 0 = some (some 2, Stmt.write 0 .right))
    (h2 : M 2 0 = some (some 3, Stmt.write 1 .left))
    (h3 : M 3 0 = some (some r, Stmt.write w (if left then .left else .right))) :
    qd M ⟨some ⟨1,1,false⟩, none, some ⟨2,0,false⟩, none,
      some ⟨3,1,true⟩, none, some ⟨r,w,left⟩, none⟩ := by
  intro q a m h
  fin_cases q <;> fin_cases a <;> simp [q7.get] at h
  all_goals subst m; first | exact h0 | exact h1 | exact h2 | (cases left <;> exact h3)

private theorem run_prefix {M : q2} {r : qc} {w : q1} {left : Bool}
    (hm : qd M ⟨some ⟨1,1,false⟩, none, some ⟨2,0,false⟩, none,
      some ⟨3,1,true⟩, none, some ⟨r,w,left⟩, none⟩) :
    qj M [⟨3,129,⟨3,[1],0,[1]⟩⟩, ⟨2,130,⟨2,[0,1],0,[]⟩⟩,
      ⟨1,129,⟨1,[1],0,[]⟩⟩, ⟨0,128,⟨0,[],0,[]⟩⟩] := by
  have h0 : M.multiStep (Machine.init []) 0 = some qr.view := rfl
  have h1 : M.multiStep (Machine.init []) 1 = some (q4.view ⟨1,[1],0,[]⟩) := by
    rw [Machine.multiStep_one]
    exact step_move hm qr ⟨1,1,false⟩ rfl
  have h2 : M.multiStep (Machine.init []) 2 = some (q4.view ⟨2,[0,1],0,[]⟩) := by
    change M.multiStep (Machine.init []) (1+1) = _
    rw [Machine.multiStep_succ, h1]
    exact step_move hm ⟨1,[1],0,[]⟩ ⟨2,0,false⟩ rfl
  have h3 : M.multiStep (Machine.init []) 3 = some (q4.view ⟨3,[1],0,[1]⟩) := by
    change M.multiStep (Machine.init []) (2+1) = _
    rw [Machine.multiStep_succ,h2]
    exact step_move hm ⟨2,[0,1],0,[]⟩ ⟨3,1,true⟩ rfl
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ⟨by decide,h3⟩
  · exact ⟨by decide,h2⟩
  · exact ⟨by decide,h1⟩
  · exact ⟨by decide,h0⟩

private theorem branch_bound (M : q2) (r : qc) (left : Bool)
    (h0 : M 0 0 = some (some 1, Stmt.write 1 .right))
    (h1 : M 1 0 = some (some 2, Stmt.write 0 .right))
    (h2 : M 2 0 = some (some 3, Stmt.write 1 .left))
    (h3 : M 3 0 = some (some r, Stmt.write 0 (if left then .left else .right)))
    (halts : M.IsHalting) : M.HaltsAfter (Machine.init []) 68 := by
  by_contra late
  obtain ⟨P, haltP, alive, form, missing, _, same⟩ := freeze halts late
  have hv := run_prefix (prefixMatches h0 h1 h2 h3)
  have s0 := (hv ⟨0,128,⟨0,[],0,[]⟩⟩ (by simp)).2
  have s1 := (hv ⟨1,129,⟨1,[1],0,[]⟩⟩ (by simp)).2
  have s2 := (hv ⟨2,130,⟨2,[0,1],0,[]⟩⟩ (by simp)).2
  have s3 := (hv ⟨3,129,⟨3,[1],0,[1]⟩⟩ (by simp)).2
  have claim0 : P 0 0 = _ := (same 0 (by decide) 0 _ s0).trans h0
  have claim1 : P 1 0 = _ := (same 1 (by decide) 1 _ s1).trans h1
  have claim2 : P 2 0 = _ := (same 2 (by decide) 2 _ s2).trans h2
  have claim3 : P 3 0 = _ := (same 3 (by decide) 3 _ s3).trans h3
  have hm := prefixMatches claim0 claim1 claim2 claim3
  have noLoop : NoRepeatHyp P := by
    intro i p q a side near fixed hp _ cfg entry cycle
    exact no_repeat haltP hp cfg entry cycle
  have good : qq P := ⟨alive,form,missing,noLoop,haltP,
    mk_good_ne_sp0 P (by simp [claim1]), mk_good_ne_sp1 P (by simp [claim1]) (by simp [claim1])⟩
  have af := run_prefix hm
  fin_cases r <;> cases left <;>
    first
    | exact tv_b8_15_0 P good hm rfl af (by simp)
    | exact tv_b8_15_1 P good hm rfl af (by simp)
    | exact tv_b8_15_4 P good hm rfl af (by simp)
    | exact tv_b8_15_5 P good hm rfl af (by simp)
    | exact tv_b8_15_8 P good hm rfl af (by simp)
    | exact tv_b8_15_9 P good hm rfl af (by simp)
    | exact tv_b8_15_12 P good hm rfl af (by simp)
    | exact tv_b8_15_13 P good hm rfl af (by simp)

end OMA.BB4Bound106

open Turing Turing.BusyBeaver in
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro M r left h0 h1 h2 h3 halts
  exact Machine.multiStep_eq_none_mono
    (OMA.BB4Bound106.branch_bound M r left h0 h1 h2 h3 halts) (by decide)
