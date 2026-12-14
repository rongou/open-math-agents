import FormalConjectures.Wikipedia.BusyBeaver

/-!
# Three-state Busy Beaver value (`BB 3 = 21`)

Combines the 21-step witness machine and the finite-automata reduction upper bound
(Blanchard et al., *Determination of the fifth Busy Beaver value*).
-/
-- Witness, classification and certificate checker: @steveDOTdigital
-- Reconstruction of the NFA from the left-tape DFA: @scsa007316

namespace OMA.BB3Witness

open Turing Turing.BusyBeaver BusyBeaver

private def champion : Machine (Fin 2) (Fin 3) := fun q s =>
  match q.val, s.val with
  | 0, 0 => some (some 1, ⟨1, .right⟩)
  | 0, _ => some (none,   ⟨1, .right⟩)
  | 1, 0 => some (some 1, ⟨1, .left⟩)
  | 1, _ => some (some 2, ⟨0, .right⟩)
  | _, 0 => some (some 2, ⟨1, .left⟩)
  | _, _ => some (some 0, ⟨1, .left⟩)

private theorem stop : champion.multiStep (Machine.init []) 22 = none := by rfl
private theorem live : (champion.multiStep (Machine.init []) 21).isSome := by rfl

theorem witness : ∃ C : Candidate 3, C.M.haltingNumber = (21 : ℕ) := by
  let C : Candidate 3 :=
    { Γ := Fin 2
      Λ := Fin 3
      Γ_fintype := inferInstance
      Γ_card := Fintype.card_fin _
      Γ_inhabited := inferInstance
      Λ_fintype := inferInstance
      Λ_card := Fintype.card_fin _
      Λ_inhabited := inferInstance
      M := champion
      M_isHalting := (Machine.isHalting_iff_exists_haltsAt champion).mpr ⟨21, stop⟩ }
  refine ⟨C, ?_⟩
  exact Machine.haltingNumber_def champion 21 (Option.isSome_iff_exists.mp live) stop

end OMA.BB3Witness

namespace BeaverBound

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev Key (n : ℕ) := Fin n × Symbol
abbrev MachineOf (n : ℕ) [NeZero n] := Machine Symbol (Fin n)

structure Move (n : ℕ) where
  state : Fin n
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Position (n : ℕ) where
  state : Fin n
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def start (n : ℕ) [NeZero n] : Position n := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  if a = 0 ∧ xs = [] then [] else a :: xs

def Position.move (c : Position n) (m : Move n) : Position n :=
  if m.left then ⟨m.state, c.ls.tail, c.ls.headI, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, c.rs.headI, c.rs.tail⟩

def Move.flip (m : Move n) : Move n := { m with left := !m.left }

def Position.flip (c : Position n) : Position n := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position n) (m : Move n) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with
  | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
  · exact (ListBlank.cons_mk a xs).symm

def Position.view [NeZero n] (c : Position n) : Cfg Symbol (Fin n) :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start (n : ℕ) [NeZero n] : (start n).view = Machine.init [] := rfl

def Move.command (m : Move n) : Option (Option (Fin n) × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def ongoing [NeZero n] (M : MachineOf n) (k : Key n) : Option (Move n) :=
  match M k.1 k.2 with
  | some (some q, ⟨b, .left⟩) => some ⟨q, b, true⟩
  | some (some q, ⟨b, .right⟩) => some ⟨q, b, false⟩
  | _ => none

theorem ongoing_command [NeZero n] (M : MachineOf n) (k : Key n) (m : Move n)
    (h : ongoing M k = some m) : M k.1 k.2 = m.command := by
  rcases m with ⟨q, a, d⟩
  unfold ongoing at h
  split at h <;> simp_all [Move.command, Move.mk.injEq]

theorem step_move [NeZero n] (M : MachineOf n) (c : Position n) (m : Move n)
    (h : ongoing M (c.state, c.head) = some m) :
    M.step c.view = some (c.move m).view := by
  have he := ongoing_command M (c.state, c.head) m h
  change M c.state c.head = m.command at he
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push]

theorem step_stop [NeZero n] (M : MachineOf n) (c : Position n)
    (h : ongoing M (c.state, c.head) = none) : M.HaltsAfter c.view 1 := by
  unfold ongoing at h
  split at h
  all_goals try contradiction
  cases hc : M c.state c.head with
  | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
  | some pair =>
    obtain ⟨q, b, d⟩ := pair
    cases q with
    | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
    | some q => cases d <;> simp_all

theorem multi_succ_front [NeZero n] (M : MachineOf n) (c : Cfg Symbol (Fin n)) (k : ℕ) :
    M.multiStep c (k+1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

theorem get_flip (tb : Program n) (k : Key n) : tb.flip.get k = (tb.get k).map Move.flip := by
  induction tb with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k', m⟩ := x
    by_cases h : k = k' <;> simp [Program.flip, Program.get, h] at ih ⊢
    exact ih

inductive CanStop (tb : Program n) : Position n → Prop
  | missing {c} : tb.get (c.state, c.head) = none → CanStop tb c
  | move {c m} : tb.get (c.state, c.head) = some m → CanStop tb (c.move m) → CanStop tb c

theorem canStop_flip {tb : Program n} {c : Position n} (h : CanStop tb c) :
    CanStop tb.flip c.flip := by
  induction h with
  | missing h => exact .missing (by simpa [Position.flip, get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m := m.flip) ?_ ?_
    · change tb.flip.get (c.state, c.head) = some m.flip
      simp [get_flip, h]
    · rwa [← flip_move]

def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

theorem matches_empty [NeZero n] (M : MachineOf n) : Matches M [] := by
  intro k m h
  contradiction

theorem matches_add [NeZero n] {M : MachineOf n} {tb : Program n} {k : Key n} {m : Move n}
    (hm : Matches M tb) (h : ongoing M k = some m) : Matches M ((k, m) :: tb) := by
  intro k' m' hh
  by_cases e : k' = k
  · subst k'
    simp [Program.get] at hh
    simpa [← hh] using h
  · apply hm k' m'
    simpa [Program.get, e] using hh

theorem cannot_stop_run [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (c : Position n) (hc : ¬ CanStop tb c) (k : ℕ) :
    M.multiStep c.view k ≠ none := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases h : tb.get (c.state, c.head) with
    | none => exact (hc (.missing h)).elim
    | some m =>
      rw [multi_succ_front, step_move M c m (hm _ _ h), Option.bind_some]
      exact ih _ (fun hs => hc (.move h hs))

end BeaverBound


namespace BeaverBound

open Turing Turing.BusyBeaver

-- A DFA reads a left half-tape from the far end toward the head. Its initial
-- state is fixed by the blank symbol, so appending blank cells changes nothing.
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

def TapeDFA.read (D : TapeDFA) (xs : List Symbol) : Fin D.size :=
  xs.foldr D.next 0

theorem TapeDFA.read_push (D : TapeDFA) (a : Symbol) (xs : List Symbol) :
    D.read (push a xs) = D.next a (D.read xs) := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact D.blank.symm
  · rfl

theorem TapeDFA.read_pop (D : TapeDFA) (xs : List Symbol) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

-- Each NFA state records a control state and a left DFA state. The extra state
-- is accepting. The NFA reads the other half of the tape, starting at the head.
structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate n) := Option (Fin n × Fin cert.dfa.size)

def nodeId (cert : Certificate n) : Node cert → ℕ
  | none => n * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edge (cert : Certificate n) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  match p with
  | none => q.isNone
  | some _ => cert.edges.testBit ((2 * nodeId cert p + a.val) *
      (n * cert.dfa.size + 1) + nodeId cert q)

def Certificate.onBlank (cert : Certificate n) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

-- Take the union of all rows selected by a set of NFA states.
private def successors (rows : Array ℕ) (width symbol mask : ℕ) : ℕ := Id.run do
  let mut out := 0
  for s in [:width] do
    if mask.testBit s then out := out ||| rows[2*s+symbol]!
  return out

-- The hint gives the orientation and the left-tape DFA. Right moves determine
-- edges immediately. A left move requires a two-edge path to be closed under
-- the predecessor step. Iterate these inclusions, then follow blanks from start.
private def reconstruct (tb : Program n) (hint : ℕ) : Certificate n := Id.run do
  let mirror := hint % 2 == 1
  let dfa : TapeDFA := ⟨hint / 2 % 8, hint / 16⟩
  let size := dfa.size
  let accept := n * size
  let width := accept + 1
  let mut rows := Array.replicate (2 * width) 0
  for a in [:2] do rows := rows.set! (2*accept+a) (1 <<< accept)
  let mut rules : Array (ℕ × ℕ × ℕ) := #[]
  for q in List.finRange n do
    for a in List.finRange 2 do
      for l in List.finRange dfa.size do
        let row := 2 * (q.val * size + l.val) + a.val
        match tb.get (q,a) with
        | none => rows := rows.set! row (1 <<< accept)
        | some m =>
          if m.left == mirror then
            rows := rows.set! row (1 <<< (m.state.val * size + (dfa.next m.write l).val))
          else
            for prev in List.finRange dfa.size do
              for sym in List.finRange 2 do
                if dfa.next sym prev == l then
                  rules := rules.push (row, 2 * (m.state.val * size + prev.val) + sym.val,
                    m.write.val)
  for _ in [:2 * accept * width + 1] do
    let before := rows
    for (target, via, symbol) in rules do
      rows := rows.set! target (rows[target]! ||| successors rows width symbol rows[via]!)
    if rows == before then break
  let mut blank := 1
  for _ in [:width] do
    let step := blank ||| successors rows width 0 blank
    if step == blank then break
    blank := step
  let mut edges := 0
  for i in [:2 * accept] do edges := edges ||| (rows[i]! <<< (width * i))
  return ⟨mirror, dfa, edges, blank⟩

def nodes (cert : Certificate n) : List (Node cert) :=
  none :: (List.finRange n).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate n} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩
  · simp [nodes]
  · simp [nodes]

def checkBlank (cert : Certificate n) [NeZero n] : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all (fun p => if cert.onBlank p then
      (nodes cert).all fun q => !cert.edge p 0 q || cert.onBlank q
    else true)

def checkAt (tb : Program n) (cert : Certificate n) (q : Fin n) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  match tb.get (q, a) with
  | none => cert.edge p a none
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if cert.dfa.next a' l' = l then
          (nodes cert).all fun s => if cert.edge (some (m.state, l')) a' s then
            (nodes cert).all fun t => !cert.edge s m.write t || cert.edge p a t
          else true
        else true
    else cert.edge p a (some (m.state, cert.dfa.next m.write l))

def checkMachine (tb : Program n) (cert : Certificate n) : Bool :=
  (List.finRange n).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

inductive Reads (cert : Certificate n) : Node cert → ListBlank Symbol → Prop
  | done (t) : Reads cert none t
  | step {p q t} : cert.edge p t.head q = true → Reads cert q t.tail → Reads cert p t

theorem Reads.push {cert : Certificate n} {p q : Node cert} {a : Symbol} {xs : ListBlank Symbol}
    (he : cert.edge p a q = true) (h : Reads cert q xs) : Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)

theorem Reads.pop {cert : Certificate n} {p : Node cert} {xs : ListBlank Symbol} {a : Symbol}
    (h : Reads cert p (xs.cons a)) : ∃ q, cert.edge p a q = true ∧ Reads cert q xs := by
  cases h with
  | done => exact ⟨none, rfl, .done _⟩
  | step he hr => exact ⟨_, by simpa using he, by simpa using hr⟩

theorem no_read_blank [NeZero n] {cert : Certificate n} (hb : checkBlank cert = true) :
    ¬ Reads cert (some (0, 0)) (ListBlank.mk []) := by
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart, hsink⟩, hclosure⟩ := hb
  have each {p : Node cert} {t : ListBlank Symbol} (hr : Reads cert p t) :
      t = ListBlank.mk [] → cert.onBlank p = true → False := by
    induction hr with
    | done _ => intro _ hp; exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht := allNodes hclosure p
      simp only [hp, if_true] at ht
      have hn := allNodes ht q
      have he0 : cert.edge p 0 q = true := he
      simp [he0] at hn
      exact ih rfl hn
  exact fun hr => each hr rfl hstart

theorem reads_of_canStop {tb : Program n} {cert : Certificate n} (hchk : checkMachine tb cert = true)
    {c : Position n} (hs : CanStop tb c) :
    Reads cert (some (c.state, cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head) := by
  induction hs with
  | @missing c hh =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    rw [checkAt, hh] at h
    exact Reads.push h (.done _)
  | @move c m hh _ ih =>
    have h := allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    rw [checkAt, hh] at h
    cases hd : m.left with
    | false =>
      have hstep : cert.edge (some (c.state, cert.dfa.read c.ls)) c.head
          (some (m.state, cert.dfa.next m.write (cert.dfa.read c.ls))) = true := by
        simpa [hd] using h
      refine Reads.push hstep ?_
      simpa [Position.move, hd, TapeDFA.read_push, ← ListBlank.head_mk, ← ListBlank.tail_mk]
        using ih
    | true =>
      have hr : Reads cert (some (m.state, cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI) := by
        simpa [Position.move, hd, mk_push] using ih
      obtain ⟨s, he, hr⟩ := Reads.pop hr
      obtain ⟨t, hf, ht⟩ := Reads.pop hr
      simp only [hd, if_true] at h
      have h' := allFin (allFin h (cert.dfa.read c.ls.tail)) c.ls.headI
      simp only [TapeDFA.read_pop, if_true] at h'
      have h'' := allNodes h' s
      simp only [he, if_true] at h''
      have h''' := allNodes h'' t
      simp [hf] at h'''
      exact Reads.push h''' ht

def checkCertificate [NeZero n] (tb : Program n) (val : ℕ) : Bool :=
  let C := reconstruct tb val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

theorem certificate_sound [NeZero n] {tb : Program n} {val : ℕ}
    (h : checkCertificate tb val = true) : ¬ CanStop tb (start n) := by
  intro hs
  unfold checkCertificate at h
  have ⟨hb, hm⟩ := Bool.and_eq_true_iff.mp h
  apply no_read_blank hb
  have blank : (ListBlank.mk ([] : List Symbol)).cons 0 = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  split at hm
  · simpa only [Position.flip, start, TapeDFA.read, List.foldr_nil, blank] using
      (reads_of_canStop hm (canStop_flip hs))
  · simpa only [start, TapeDFA.read, List.foldr_nil, blank] using (reads_of_canStop hm hs)

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

def firstMissing (tb : Program n) : ℕ → Position n → Option (Key n)
  | 0, _ => none
  | fuel + 1, c =>
    match tb.get (c.state, c.head) with
    | none => some (c.state, c.head)
    | some m => firstMissing tb fuel (c.move m)

theorem firstMissing_stops [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (fuel : ℕ) (c : Position n) {k : Key n}
    (h : firstMissing tb fuel c = some k) (halt : ongoing M k = none) : M.HaltsAfter c.view fuel := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases ht : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, ht] at h
      subst k
      exact Machine.multiStep_eq_none_mono (step_stop M c halt) (by omega)
    | some m =>
      have htail : firstMissing tb fuel (c.move m) = some k := by
        simpa [firstMissing, ht] using h
      unfold Machine.HaltsAfter
      rw [multi_succ_front, step_move M c m (hm _ _ ht), Option.bind_some]
      exact ih _ htail

def holes (tb : Program n) : Finset (Key n) :=
  Finset.univ.filter fun k => tb.get k = none

theorem missing_is_hole {tb : Program n} {c : Position n} {k : Key n} {fuel : ℕ}
    (h : firstMissing tb fuel c = some k) : k ∈ holes tb := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases he : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, he] at h
      subst k
      simp [holes, he]
    | some m =>
      exact ih (by simpa [firstMissing, he] using h)

theorem holes_add (tb : Program n) (k : Key n) (m : Move n) :
    holes ((k, m) :: tb) = (holes tb).erase k := by
  ext k'
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [Program.get]
  by_cases e : k' = k <;> simp [e]

theorem no_holes_cannot_stop {tb : Program n} (h : (holes tb).card = 0) {c : Position n} :
    ¬ CanStop tb c := by
  intro hs
  induction hs with
  | @missing c hm =>
    have he : (c.state, c.head) ∈ holes tb := by simp [holes, hm]
    have := Finset.card_pos.mpr ⟨_, he⟩
    omega
  | move _ _ ih => exact ih

def moves (n : ℕ) : List (Move n) := (List.finRange n).flatMap fun q =>
  (List.finRange 2).flatMap fun a => [⟨q, a, false⟩, ⟨q, a, true⟩]

theorem mem_moves (m : Move n) : m ∈ moves n := by
  obtain ⟨q, a, d⟩ := m
  rw [moves, List.mem_flatMap]
  refine ⟨q, by simp, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, by simp, ?_⟩
  cases d <;> simp

def checkTree [NeZero n] (limit : ℕ) : ℕ → Program n → List ℕ → Option (List ℕ)
  | 0, _, certs => some certs
  | fuel + 1, tb, certs =>
    match firstMissing tb limit (start n) with
    | none => match certs with
      | [] => none
      | v :: rest => if checkCertificate tb v then some rest else none
    | some k => (moves n).foldlM (fun rest m => checkTree limit fuel ((k, m) :: tb) rest) certs

theorem succeeds_each {α β : Type*} {items : List α} {f : β → α → Option β}
    {a b : β} (h : items.foldlM f a = some b) {i : α} (hi : i ∈ items) :
    ∃ x y, f x i = some y := by
  induction items generalizing a with
  | nil => simp at hi
  | cons head tail ih =>
    rw [List.foldlM_cons] at h
    cases hh : f a head with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hi with rfl | ht
      · exact ⟨_, _, hh⟩
      · exact ih h ht

def Upper [NeZero n] (M : MachineOf n) (limit : ℕ) : Prop :=
  M.HaltsAfter (Machine.init []) limit ∨ ¬ M.IsHalting

theorem upper_cannot_stop [NeZero n] {M : MachineOf n} {tb : Program n} {limit : ℕ}
    (hm : Matches M tb) (h : ¬ CanStop tb (start n)) : Upper M limit := by
  right
  intro halts
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp halts
  apply cannot_stop_run hm (start n) h (k + 1)
  rwa [view_start]

abbrev TreeBound [NeZero n] (limit : ℕ) (tb : Program n) : Prop :=
  ∀ M : MachineOf n, Matches M tb → Upper M limit

theorem branch_bound [NeZero n] {limit : ℕ} {tb : Program n} {k : Key n}
    (h : firstMissing tb limit (start n) = some k)
    (children : ∀ m, TreeBound limit ((k, m) :: tb)) : TreeBound limit tb := by
  intro M hm
  cases hs : ongoing M k with
  | none =>
    left
    simpa only [view_start] using firstMissing_stops hm limit (start n) h hs
  | some m => exact children m M (matches_add hm hs)

theorem subtree_bound [NeZero n] {limit fuel : ℕ} {tb : Program n} {a b : List ℕ}
    (hCount : (holes tb).card ≤ fuel) (h : checkTree limit fuel tb a = some b) :
    TreeBound limit tb := by
  induction fuel generalizing tb a b with
  | zero =>
    intro M hm
    exact upper_cannot_stop hm (no_holes_cannot_stop (by omega))
  | succ fuel ih =>
    rw [checkTree.eq_def] at h
    cases hFirst : firstMissing tb limit (start n) with
    | none =>
      simp only [hFirst] at h
      intro M hm
      cases a with
      | nil => contradiction
      | cons v rest =>
        by_cases hc : checkCertificate tb v = true
        · exact upper_cannot_stop hm (certificate_sound hc)
        · simp [hc] at h
    | some k =>
      simp only [hFirst] at h
      apply branch_bound hFirst
      intro m
      obtain ⟨x, y, hy⟩ := succeeds_each h (mem_moves m)
      refine ih ?_ hy
      rw [holes_add, Finset.card_erase_of_mem (missing_is_hole hFirst)]
      omega

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

def orient (mirror : Bool) (d : Dir) : Dir :=
  if mirror then match d with
  | .left => .right
  | .right => .left
  else d

def orientTape (mirror : Bool) (t : Tape Symbol) : Tape Symbol :=
  if mirror then ⟨t.head, t.right, t.left⟩ else t

def orientCfg (e : Fin n ≃ Fin n) (mirror : Bool) (c : Cfg Symbol (Fin n)) : Cfg Symbol (Fin n) :=
  ⟨c.q.map e, orientTape mirror c.tape⟩

def reindex (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool) : MachineOf n :=
  fun q a => (M (e.symm q) a).map fun (s, b) => (s.map e, ⟨b.symbol, orient mirror b.dir⟩)

theorem reindex_step (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) : (reindex M e mirror).step (orientCfg e mirror c) =
      (M.step c).map (orientCfg e mirror) := by
  obtain ⟨q, ⟨a, l, r⟩⟩ := c
  cases q with
  | none => rfl
  | some p =>
    cases mirror <;>
      simp only [Machine.step, orientCfg, orientTape, Bool.false_eq_true, if_false, if_true,
        Option.map_some, reindex, Equiv.symm_apply_apply]
    all_goals
      cases h : M p a with
      | none => rfl
      | some entry =>
        rcases entry with ⟨p', b, d⟩
        cases d <;> rfl

theorem reindex_init (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool) :
    orientCfg e mirror (Machine.init []) = Machine.init [] := by
  cases mirror <;> simpa [orientCfg, orientTape, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk']
    using h0

theorem reindex_multi (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) (k : ℕ) :
    (reindex M e mirror).multiStep (orientCfg e mirror c) k =
      (M.multiStep c k).map (orientCfg e mirror) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases he : M.multiStep c k with
    | none => rfl
    | some c' => exact reindex_step M e mirror c'

theorem reindex_haltsAfter (M : MachineOf n) (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) (k : ℕ) : (reindex M e mirror).HaltsAfter (Machine.init []) k ↔
      M.HaltsAfter (Machine.init []) k := by
  unfold Machine.HaltsAfter
  conv_lhs => rw [← reindex_init e h0 mirror, reindex_multi]
  exact Option.map_eq_none_iff

theorem upper_of_reindex {M : MachineOf n} (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) {limit : ℕ} (h : Upper (reindex M e mirror) limit) : Upper M limit := by
  rcases h with h | h
  · exact Or.inl ((reindex_haltsAfter M e h0 mirror limit).mp h)
  · right
    intro hs
    obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hs
    exact h ((Machine.isHalting_iff_exists_haltsAt _).mpr
      ⟨k, (reindex_haltsAfter M e h0 mirror k).mpr hk⟩)

omit [NeZero n] in
theorem orient_command (m : Move n) (e : Fin n ≃ Fin n) :
    m.command.map (fun (q, b) => (q.map e, ⟨b.symbol, orient m.left b.dir⟩)) =
      (Move.mk (e m.state) m.write false).command := by
  rcases m with ⟨q, b, d⟩
  cases d <;> rfl

theorem first_reindex {M : MachineOf n} (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (m : Move n)
    (h : ongoing M (0, 0) = some m) :
    ongoing (reindex M e m.left) (0, 0) = some ⟨e m.state, m.write, false⟩ := by
  have he : e.symm 0 = (0 : Fin n) := e.symm_apply_eq.mpr h0.symm
  have hcmd := ongoing_command M (0, 0) m h
  change M 0 0 = m.command at hcmd
  have hr : reindex M e m.left 0 0 = (Move.mk (e m.state) m.write false).command := by
    unfold reindex
    rw [he, hcmd, orient_command]
  simp [ongoing, hr, Move.command]

end Symmetry

theorem canonical_start {n : ℕ} (hn : 1 < n) [NeZero n] {limit : ℕ} (hl : 1 ≤ limit)
    (same : ∀ a, TreeBound (n := n) limit [((0, 0), ⟨0, a, false⟩)])
    (other : ∀ a, TreeBound (n := n) limit [((0, 0), ⟨1, a, false⟩)]) :
    TreeBound (n := n) limit [] := by
  intro M _
  cases h : ongoing M (0, 0) with
  | none =>
    left
    rw [← view_start n]
    exact Machine.multiStep_eq_none_mono (step_stop M (start n) h) (by omega)
  | some m =>
    by_cases hs : m.state = 0
    · apply upper_of_reindex (Equiv.refl (Fin n)) rfl m.left
      apply same m.write
      apply matches_add (matches_empty _)
      simpa [hs] using first_reindex (Equiv.refl (Fin n)) rfl m h
    · let e := Equiv.swap m.state (1 : Fin n)
      have h1 : (0 : Fin n) ≠ 1 := by
        intro he
        have hval := congrArg Fin.val he
        change 0 = 1 % n at hval
        rw [Nat.mod_eq_of_lt hn] at hval
        omega
      have h0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hs) h1
      have he : e m.state = 1 := Equiv.swap_apply_left _ _
      apply upper_of_reindex e h0 m.left
      apply other m.write
      apply matches_add (matches_empty _)
      simpa [he] using first_reindex e h0 m h

end BeaverBound

namespace BeaverBound

-- Each leaf stores only its DFA hint, in the enumeration order of `moves`.

set_option maxRecDepth 10000 in
private def certs : List (ℕ × Program 3 × List (List ℕ)) := [
  (5, [((0, 0), ⟨0, 0, false⟩)], [
    [0]
  ]),
  (5, [((0, 0), ⟨0, 1, false⟩)], [
    [0]
  ]),
  (4, [((1, 0), ⟨0, 0, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (4, [((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82]
  ]),
  (4, [((1, 0), ⟨0, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨0, 0, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82]
  ]),
  (3, [((1, 1), ⟨0, 0, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1]
  ]),
  (3, [((1, 1), ⟨0, 1, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82]
  ]),
  (3, [((1, 1), ⟨0, 1, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1]
  ]),
  (3, [((1, 1), ⟨1, 0, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1]
  ]),
  (3, [((1, 1), ⟨1, 0, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1]
  ]),
  (3, [((1, 1), ⟨1, 1, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0],
    [0, 0, 0, 0, 2900, 3764, 2900, 3764, 3764, 3860, 3860, 3860],
    [0, 0, 0, 0, 0, 0, 0, 2900, 3764, 3860, 3860]
  ]),
  (3, [((1, 1), ⟨1, 1, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1]
  ]),
  (3, [((1, 1), ⟨2, 0, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 82, 82, 82, 82, 114, 0, 0, 0, 0, 0, 3860],
    [114, 1, 1556, 1, 1, 1, 1, 1, 1, 83, 1, 82],
    [114, 82, 114]
  ]),
  (3, [((1, 1), ⟨2, 0, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 1, 82, 1, 1, 1, 82, 82, 82, 82, 82, 83],
    [83, 83, 1, 82, 1, 82, 1]
  ]),
  (3, [((1, 1), ⟨2, 1, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 0, 18, 0, 2900, 0, 82, 0, 82, 3764, 82, 82],
    [0, 0, 0, 82, 0, 3764, 82, 82, 0, 18, 0, 0],
    [0, 0, 82, 82, 1, 1, 1, 1, 1, 1, 82, 82],
    [2900, 82, 2900, 1, 1, 1, 1, 1, 1, 1, 82, 1],
    [1, 82, 1, 1, 1, 1, 1]
  ]),
  (3, [((1, 1), ⟨2, 1, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1, 1, 1, 1, 1, 1, 1, 82, 1, 82, 1, 1],
    [1, 1, 1, 1, 1, 83, 83, 82, 82, 1, 1, 1],
    [83, 83, 82, 83, 82, 83, 82, 1, 82, 1, 82, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 82, 82, 1, 1],
    [1, 1, 1, 1, 1, 1]
  ]),
  (4, [((1, 0), ⟨1, 0, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (4, [((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (4, [((1, 0), ⟨1, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (4, [((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (4, [((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0, 82, 0, 82, 82, 82, 82, 82, 82, 82, 82, 1],
    [82, 1, 1, 1, 1, 1, 1, 1, 1, 82, 114, 0],
    [0, 0, 0, 3764, 114, 0, 82, 0, 82, 82, 82, 82],
    [1, 82, 1, 1, 1, 1, 1, 1, 1, 1, 82, 82],
    [82, 82, 82, 83, 2900, 2900, 0, 0, 0, 0, 0, 0],
    [0, 0, 83, 0, 114, 0, 114]
  ]),
  (4, [((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 83, 82, 114, 1, 1, 1, 1, 1, 1, 242583, 82],
    [3573, 3764, 1, 1, 1, 83, 2901, 2901, 2901, 1, 1, 1],
    [83, 1, 1, 1, 114, 1, 82, 82, 82, 82, 2901, 82],
    [2901, 2901, 1, 82, 83, 0, 83, 0, 3765, 83, 83, 19],
    [1, 2901, 1, 83, 1, 1, 0, 83, 0, 83, 0, 0],
    [0, 3765, 0, 0, 0, 0, 0, 0, 0, 0, 83, 82],
    [83, 82, 83]
  ]),
  (3, [((2, 0), ⟨0, 0, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨0, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0, 0, 0, 0, 2900, 0, 0, 0, 82, 0, 2900, 82],
    [2900, 0, 115, 0, 2900, 83, 2900, 83, 2900, 83, 83, 83],
    [0, 115, 0, 242582, 0, 3572, 83, 3764, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨0, 1, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [18, 308, 18, 308, 18, 18, 18, 82, 18, 0, 0, 0],
    [0, 0, 0, 82, 82, 0, 0, 0, 0, 0, 0, 0],
    [0, 82, 0, 82, 1557, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2900, 83, 83, 18, 82, 18, 18, 82, 82, 18],
    [3332, 3764, 3764, 3332, 1557, 3764, 3764, 3764, 18, 18, 18, 18],
    [18, 18, 82, 3332, 3332, 3332, 1557, 3764, 3764]
  ]),
  (3, [((2, 0), ⟨1, 0, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨1, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0, 115, 0, 2900, 0, 0, 0, 2900, 2900, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 115, 0, 1557]
  ]),
  (3, [((2, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨1, 1, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [18, 18, 18, 18, 18, 82, 82, 18, 2900, 2900, 1, 1],
    [1, 83, 1, 1, 18, 18, 18, 18, 18, 18, 18, 18],
    [82, 2900, 18, 82, 18, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [260, 1556, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 0, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨2, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0, 115, 0, 2900, 2900, 2900, 2900, 2900, 3812, 3764, 3764, 2900],
    [3764, 0, 115, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨2, 1, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [0, 18, 0, 18, 82, 82, 82, 0, 82, 0, 0, 2900],
    [0, 2900, 0, 83, 0, 83, 0, 0, 0, 0, 0, 18],
    [0, 18, 18, 0, 18, 0, 0, 2900, 2900, 3812, 3764, 3764],
    [3764, 18, 1, 18, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 3812, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0]
  ]),
  (3, [((2, 0), ⟨0, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 82, 82, 1, 1, 1, 1, 1, 1, 1, 82, 1],
    [82, 1, 82, 83, 0, 0, 3764, 0, 0, 83, 82, 82],
    [82, 82]
  ]),
  (3, [((2, 0), ⟨0, 0, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (3, [((2, 0), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 82, 82, 1, 1, 1, 1, 1, 83, 83, 1, 1],
    [82, 82, 1, 1, 1, 1, 83, 83, 82, 82, 83, 0],
    [0, 0, 0, 83, 1, 1, 1, 1, 83, 83, 83, 82],
    [0, 82, 0, 82, 83, 83, 0, 82, 0, 82, 82, 0],
    [0, 0, 83, 83, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨0, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [1, 1, 1, 1, 1, 1, 1, 114, 1, 1, 1, 1],
    [1, 1, 1, 1, 262038, 2901, 1, 1, 1, 83, 1, 1],
    [1, 83, 1, 1, 1, 114, 1, 1, 1, 1, 83, 1],
    [1, 1, 1, 1, 1556, 2901, 2901, 1]
  ]),
  (3, [((2, 0), ⟨1, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 1, 82, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 82, 1, 82, 1]
  ]),
  (3, [((2, 0), ⟨1, 0, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (3, [((2, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 82, 82, 82, 82, 82, 83, 83, 83, 82, 82, 82],
    [82, 82, 82, 83, 82, 83, 83, 82, 83, 0, 0, 0],
    [0, 0, 0, 0, 0, 83, 83, 83, 0, 0, 0, 0],
    [0, 0, 0, 0, 82, 1, 82, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨1, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (3, [((2, 0), ⟨2, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 82, 82, 82, 1, 82, 1, 1, 1, 1, 1, 1],
    [82, 1, 82, 83, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 83, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 0, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (3, [((2, 0), ⟨2, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [82, 82, 0, 82, 0, 83, 0, 83, 0, 0, 0, 0],
    [82, 82, 82, 82, 83, 83, 82, 83, 82, 82, 83, 82],
    [83, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 83, 83, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)], [
    [83]
  ]),
  (4, [((1, 0), ⟨0, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨0, 0, false⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨0, 0, true⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨0, 1, true⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 2900, 2900, 3765, 2901],
    [2900, 2901, 2900, 2900, 1, 1, 1, 1, 82, 1, 1, 1],
    [2900, 2900, 2900, 2900, 1, 1, 1, 1, 1, 1, 1]
  ]),
  (3, [((0, 1), ⟨1, 0, false⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨1, 0, true⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83]
  ]),
  (3, [((0, 1), ⟨1, 1, false⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨1, 1, true⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83]
  ]),
  (3, [((0, 1), ⟨2, 0, false⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 82, 82, 82, 82, 82, 82, 82, 82, 0],
    [82, 0, 82, 0, 83, 0, 83]
  ]),
  (3, [((0, 1), ⟨2, 0, true⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [115, 83, 0, 0, 0, 0, 115, 0, 1557, 0, 0, 0],
    [82, 1, 1, 1, 1, 1, 3861, 83, 83, 83, 83, 115],
    [83, 115, 83]
  ]),
  (3, [((0, 1), ⟨2, 1, false⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 18, 18, 18, 18, 82, 82, 82, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 83, 0, 83, 0, 18],
    [0, 82, 0, 0, 0, 0, 83, 83, 0, 0, 0, 0],
    [0, 83, 0, 83, 0, 0, 0, 0, 0, 0, 0, 0],
    [83, 83, 0, 0, 0, 0]
  ]),
  (3, [((0, 1), ⟨2, 1, true⟩), ((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83, 83, 0, 0, 0, 83, 83, 0, 0, 0, 1, 1],
    [1, 19, 1, 1, 83, 1, 1, 19, 1, 2900, 1, 3765],
    [83, 83, 83, 83, 1, 1, 1, 1, 2900, 83, 0, 0],
    [0, 2901, 83, 2900, 83, 0, 0, 0, 0, 83, 0, 0],
    [0, 83, 0, 0, 0, 0, 83]
  ]),
  (4, [((1, 0), ⟨0, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((0, 1), ⟨0, 0, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18]
  ]),
  (3, [((0, 1), ⟨0, 0, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82]
  ]),
  (3, [((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18]
  ]),
  (3, [((0, 1), ⟨0, 1, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 82, 82, 2901],
    [18, 18, 1, 1, 1, 1, 82, 1, 1, 1, 18, 2900],
    [82, 82, 3572, 18, 1, 1, 1, 1, 1, 1, 1]
  ]),
  (3, [((0, 1), ⟨1, 0, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 3860, 0, 3860, 82, 83, 82, 82, 82],
    [83, 82, 83, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [83, 82, 83, 83]
  ]),
  (3, [((0, 1), ⟨1, 0, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 260, 82, 18, 0],
    [0, 0, 2901, 1, 1, 1, 83, 1, 1, 1, 1556, 82],
    [82, 82, 0, 0, 0, 1, 1, 1, 1, 1, 1]
  ]),
  (3, [((0, 1), ⟨1, 1, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 82, 1, 1],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1]
  ]),
  (3, [((0, 1), ⟨1, 1, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 82, 82, 2901],
    [18, 1, 1, 234391, 1, 83, 1, 1, 1, 18, 82, 82],
    [82, 18, 1, 1, 1, 1, 1, 1]
  ]),
  (3, [((0, 1), ⟨2, 0, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 82, 0, 0, 0, 0, 0, 0, 0, 82, 82],
    [0, 0, 0, 0, 0, 0, 0, 82, 0, 0, 0, 0],
    [0, 0, 0, 83, 83, 18, 0, 0, 0, 0, 0, 18],
    [83, 18, 83, 18, 82, 82, 18, 18, 18, 18, 18, 18],
    [82, 82, 82, 18, 18, 18, 18, 18, 82, 18, 18, 82],
    [18, 18, 18, 18, 18, 82, 82, 18, 18, 18, 18]
  ]),
  (3, [((0, 1), ⟨2, 0, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [1, 1, 1, 83, 1, 1, 2900, 2900, 83, 2900, 2900, 1413],
    [1413, 1, 1, 1, 83, 1, 1, 83, 1, 1, 83, 1],
    [1, 261, 1, 1, 83, 1, 1, 2901, 2901, 83, 19, 1],
    [1, 83, 1, 1, 2900, 82, 2900, 18, 18, 18, 18, 83],
    [2900, 82, 18, 18, 18, 18, 83]
  ]),
  (3, [((0, 1), ⟨2, 1, false⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 18, 18, 18, 18, 82, 18, 82, 18, 82, 18, 18],
    [0, 0, 0, 0, 0, 0, 0, 82, 0, 83, 0, 0],
    [0, 0, 0, 0, 82, 83, 0, 0, 0, 0, 0, 18],
    [18, 18, 82, 82, 116, 18, 18, 18, 18, 18, 18, 82],
    [82, 82, 18, 18, 18, 18, 18, 82, 82, 82, 18, 18],
    [18, 18, 18, 18, 82, 82, 18, 18, 18, 18]
  ]),
  (3, [((0, 1), ⟨2, 1, true⟩), ((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83, 83, 18, 82, 18, 82, 82, 18, 1, 1, 1, 83],
    [1, 1, 83, 1, 1, 83, 1, 1, 83, 1557, 1, 1],
    [83, 1, 1, 2901, 2901, 83, 1, 1, 83, 1, 1, 83],
    [1, 1, 83, 1, 1, 18, 82, 18, 18, 18, 18, 18],
    [83, 18, 82, 82, 83, 18, 18, 18, 18, 83]
  ]),
  (4, [((1, 0), ⟨1, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨0, 0, false⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨0, 0, true⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83]
  ]),
  (3, [((1, 1), ⟨0, 1, false⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨0, 1, true⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 1]
  ]),
  (3, [((1, 1), ⟨1, 0, false⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨1, 0, true⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨1, 1, false⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨1, 1, true⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨2, 0, false⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 82, 0, 82, 0, 0, 0, 82, 0, 83, 0, 83]
  ]),
  (3, [((1, 1), ⟨2, 0, true⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [115, 83, 0, 115, 0, 1557, 0, 0, 0, 0, 0, 0],
    [0, 83, 1, 83, 1, 1, 1, 1, 1, 1, 1, 1],
    [83, 83, 83, 83, 115, 83, 115, 83]
  ]),
  (3, [((1, 1), ⟨2, 1, false⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 83, 0, 83, 0, 83],
    [0, 0, 82, 0, 0, 82, 0, 83, 0, 0, 0, 18],
    [18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83, 0],
    [0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((1, 1), ⟨2, 1, true⟩), ((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [2900, 83, 83, 83, 2900, 83, 2900, 2900, 2900, 83, 83, 2900],
    [83, 2901, 83, 83, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 83, 83, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 83, 2900, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 83, 2900, 0, 0, 0, 0, 0, 0, 0, 0, 83]
  ]),
  (4, [((1, 0), ⟨1, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨0, 0, false⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 82, 82, 82],
    [3860, 3860, 18, 3860, 18, 3860, 18, 3860, 1, 83, 82, 3861],
    [1, 1, 1, 1, 82, 83, 82, 83, 18, 18, 18, 18],
    [82, 18, 18, 18, 1, 83, 2901, 1, 1, 1, 1, 83],
    [83]
  ]),
  (3, [((1, 1), ⟨0, 0, true⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83]
  ]),
  (3, [((1, 1), ⟨0, 1, false⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 82, 82, 82],
    [116, 18, 18, 18, 18, 83, 1, 3572, 1, 1, 1, 1],
    [18, 82, 82, 82, 18, 82, 18, 18, 83, 1, 1, 1],
    [1, 1]
  ]),
  (3, [((1, 1), ⟨0, 1, true⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0, 0],
    [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    [1]
  ]),
  (3, [((1, 1), ⟨1, 0, false⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨1, 0, true⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨1, 1, false⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨1, 1, true⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((1, 1), ⟨2, 0, false⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 82, 82, 1, 82, 1, 1, 1, 1, 1, 1],
    [3861, 82, 3573, 82, 18, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 18, 83, 82, 3861, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0],
    [0]
  ]),
  (3, [((1, 1), ⟨2, 0, true⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 83, 0, 83, 0, 0, 0, 0, 2900, 0, 2900, 83],
    [0, 0, 0, 0, 0, 0, 0, 83, 1, 83, 1, 1],
    [1, 1, 1, 1, 1, 1, 83, 83, 83, 83, 18, 1],
    [82, 1, 0, 0, 0, 0, 0, 0, 0, 0, 83, 18],
    [82, 0, 0, 0, 0, 0, 0, 0, 0, 83]
  ]),
  (3, [((1, 1), ⟨2, 1, false⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 18, 0, 82, 0, 83, 0, 0, 18, 18, 82, 18],
    [82, 83, 82, 18, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0],
    [82, 0, 0, 82, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 18, 83, 82, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83, 2901],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((1, 1), ⟨2, 1, true⟩), ((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [2900, 83, 83, 83, 83, 83, 83, 2900, 83, 83, 83, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 83, 83, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 83, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 0],
    [0, 0, 0, 0, 83]
  ]),
  (3, [((2, 0), ⟨0, 0, false⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨0, 0, true⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82]
  ]),
  (3, [((2, 0), ⟨0, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨0, 1, true⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82, 0, 82, 0, 82, 0, 82, 0, 82, 82, 0, 1557],
    [0, 0, 0, 0, 0, 82, 82, 82, 1, 1, 1, 1],
    [1, 1, 1, 1557, 1557, 82, 82, 82, 82, 1, 1, 1],
    [1, 1557, 1557, 0, 28611384, 0, 0, 0, 1, 1, 1, 1],
    [1557, 1557]
  ]),
  (3, [((2, 0), ⟨1, 0, false⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨1, 0, true⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82]
  ]),
  (3, [((2, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨1, 1, true⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82, 82, 82, 82, 82, 1, 1, 1, 1, 1, 82, 82],
    [82, 82, 82, 83, 0, 0, 0, 0, 0, 0, 0, 0],
    [2900, 0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0],
    [0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 0, false⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨2, 0, true⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 115, 0, 3765, 3812, 83, 83, 3812, 3812, 3812, 0, 83],
    [0, 83, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨2, 1, true⟩), ((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 82, 0, 82, 82, 0, 82, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 82, 0, 0, 0, 0, 3812, 83],
    [83, 3381, 3381, 82, 0, 0, 0, 0, 0, 0, 0, 0],
    [83, 0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0],
    [0, 0]
  ]),
  (3, [((2, 1), ⟨0, 0, false⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18]
  ]),
  (3, [((2, 1), ⟨0, 0, true⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83]
  ]),
  (3, [((2, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82]
  ]),
  (3, [((2, 1), ⟨0, 1, true⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [2900, 1, 1, 1, 1, 1, 1, 1, 1, 1, 82, 1413],
    [1, 83, 82, 3765, 82, 1, 1, 1, 1, 18, 1, 18],
    [18, 83, 1, 1, 1, 83, 1, 2900, 1, 83, 1, 1],
    [1, 1, 1, 1, 1, 1, 3812, 1, 1, 1, 1, 1],
    [19, 1, 19, 19, 83, 1, 261, 1, 1, 1, 1, 1],
    [1, 1, 1, 2900, 83, 83, 2901, 83, 2901, 83, 2901, 2900],
    [1, 2900, 2900, 2900, 2900, 2900, 1]
  ]),
  (3, [((2, 1), ⟨1, 0, false⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 83, 0, 3765, 1, 1, 83, 1, 1, 0, 83, 0],
    [83, 0, 0, 0, 83]
  ]),
  (3, [((2, 1), ⟨1, 0, true⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [115, 83, 0, 115, 0, 0, 0, 0, 0, 0, 0, 0],
    [3333, 3333, 1, 1, 1, 1, 1, 1, 83, 83, 83, 83],
    [83, 83, 115, 83]
  ]),
  (3, [((2, 1), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18]
  ]),
  (3, [((2, 1), ⟨1, 1, true⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [3764, 0, 0, 0, 0, 242582, 0, 3572, 83, 83, 0, 0],
    [0, 0, 262039, 0, 3572, 3765, 1, 1, 1, 1, 1, 1],
    [83, 83, 83, 83, 83, 83, 0, 0, 0, 0, 0, 0],
    [0, 0, 83]
  ]),
  (3, [((2, 1), ⟨2, 0, false⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 82, 0, 82, 82, 1, 1, 1, 1, 1, 1, 0],
    [83, 0, 83, 0, 0, 0, 0]
  ]),
  (3, [((2, 1), ⟨2, 0, true⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 83, 0, 3333, 1, 1, 1, 3861, 1, 1, 0, 83],
    [0, 83, 0, 0, 0, 0]
  ]),
  (3, [((2, 1), ⟨2, 1, false⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 83, 0, 83, 0, 0, 0, 0],
    [0, 18, 82, 18, 18, 82, 0, 0, 83, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 1), ⟨2, 1, true⟩), ((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 82, 0, 2900, 82, 2900, 0, 2900, 0, 0, 83, 0],
    [82, 0, 0, 82, 0, 0, 1, 1, 1, 1, 19, 1],
    [2900, 82, 0, 0, 0, 0, 0, 0, 0, 0, 83, 2900],
    [0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0],
    [0]
  ]),
  (3, [((2, 0), ⟨0, 0, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨0, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 82, 0, 0, 0, 82, 0, 0, 0],
    [0, 0, 82, 0, 0, 0, 0, 115, 0, 0, 308, 2900],
    [1557, 0, 0, 0, 0, 0, 115, 0, 0, 0, 0, 0],
    [0, 262039, 0, 308, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨0, 1, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82, 2900, 82, 0, 82, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 82, 0, 0, 0],
    [82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 308, 1604],
    [82, 82, 82, 82, 82, 82, 82, 83, 1604, 82, 82, 82],
    [82, 82, 82, 82, 83, 308, 83]
  ]),
  (3, [((2, 0), ⟨1, 0, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨1, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 82, 0, 0, 0, 0, 115, 0, 1557],
    [0, 0, 0, 0, 0, 0, 0, 1557, 1557, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 115, 0],
    [1557, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3381, 0],
    [0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨1, 1, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [82, 82, 82, 82, 82, 82, 82, 82, 308, 2900, 1604, 1604],
    [82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82],
    [82, 82, 82, 82, 82, 82, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 82, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 18, 1557, 82, 2085, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3381],
    [0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 0, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨2, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 0, 0, 115, 0, 1557, 0, 0, 0, 0],
    [0, 308, 83, 1604, 3381, 115, 83, 115, 0, 0, 115, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 0), ⟨2, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0]
  ]),
  (3, [((2, 0), ⟨2, 1, true⟩), ((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 82, 0, 82, 82, 82, 82, 0, 82, 0, 0, 0],
    [0, 0, 2085, 0, 0, 0, 0, 0, 82, 0, 82, 82],
    [0, 82, 0, 0, 308, 83, 308, 3381, 115, 83, 115, 82],
    [82, 82, 0, 0, 0, 0, 0, 0, 0, 0, 308, 1557],
    [308, 0, 0, 0, 0, 0, 0, 0, 0, 82, 82, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 1), ⟨0, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 82, 1, 1, 1, 1, 1, 1, 1, 0, 0],
    [3860, 3860, 0, 3860, 0, 3860, 82, 83, 83, 83, 82, 83],
    [82, 82, 18, 82, 83, 83, 83, 82, 83, 82, 82, 0],
    [0, 0, 3717, 18, 3717, 0, 18, 0, 0, 0, 82, 0],
    [83, 82, 83, 0, 18, 0, 82, 0, 0, 0, 18, 82],
    [0, 18, 0, 0, 0, 0, 0, 83, 83, 0, 83, 0],
    [0]
  ]),
  (3, [((2, 1), ⟨0, 0, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83]
  ]),
  (3, [((2, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 18, 1, 1, 1, 1, 1, 82, 1, 82, 1],
    [0, 0, 0, 0, 18, 83, 1, 1, 82, 83, 1, 1],
    [82, 18, 0, 0, 0, 116, 18, 116, 0, 82, 0, 0],
    [82, 0, 0, 0, 82, 18, 0, 82, 0, 0, 18]
  ]),
  (3, [((2, 1), ⟨0, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [1, 1, 1, 1, 2901, 1, 2901, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 261, 1, 83, 1, 1, 1, 1, 18],
    [1, 18, 18, 2901, 1, 1, 83, 1, 83, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [82, 3572, 1, 2901, 82, 82, 3572, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 2900, 83, 83, 83, 83, 2900, 1, 82],
    [82, 82, 82, 82, 2901, 1]
  ]),
  (3, [((2, 1), ⟨1, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 82, 18, 82, 82, 18, 18, 18, 83, 2901, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 18, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 18, 82, 82, 82, 0, 0, 0, 0],
    [0, 0, 0, 0, 82, 1, 82, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 18, 18, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  ]),
  (3, [((2, 1), ⟨1, 0, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [83, 83, 2901, 83, 3332, 3764, 3764, 83, 83, 83, 83, 83],
    [2901, 1, 1, 1, 1, 1, 1, 0, 83, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 83, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 83, 83, 83, 3860, 83, 0, 0],
    [0, 0, 0, 0, 0, 0, 83]
  ]),
  (3, [((2, 1), ⟨1, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 1, 1, 1, 1, 1, 18, 1, 1, 1, 1, 18],
    [1, 18, 82, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 1, 82, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 18, 82, 0],
    [0, 0, 0, 0, 0, 0, 0, 1]
  ]),
  (3, [((2, 1), ⟨1, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [3332, 83, 83, 83, 2901, 83, 83, 142870, 83, 2901, 83, 83],
    [2901, 1, 1, 1, 1, 1, 2901, 1, 83, 0, 0, 0],
    [0, 0, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0],
    [0, 0, 83, 83, 83, 83, 0, 0, 0, 0, 0, 0],
    [0, 0, 83]
  ]),
  (3, [((2, 1), ⟨2, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 82, 82, 82, 1, 1, 1, 1, 1, 1, 0],
    [82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83, 18],
    [83, 0, 0, 0, 0]
  ]),
  (3, [((2, 1), ⟨2, 0, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 18, 82, 308, 18, 308, 18, 83, 2900, 2900, 82, 2900],
    [82, 2900, 82, 251799, 1, 1, 1, 1, 1, 82, 0, 0],
    [0, 0, 0, 0, 0, 0, 83, 82, 83, 0, 0, 0],
    [0]
  ]),
  (3, [((2, 1), ⟨2, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [18, 82, 0, 82, 0, 0, 0, 0, 0, 0, 82, 82],
    [82, 82, 82, 82, 83, 0, 82, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0]
  ]),
  (3, [((2, 1), ⟨2, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)], [
    [0, 0, 0, 82, 82, 0, 0, 0, 83, 0, 0, 0],
    [0, 82, 0, 0, 2901, 1, 1, 1, 1, 2901, 1, 82],
    [0, 0, 0, 0, 0, 0, 0, 0, 83, 0, 0, 0],
    [0, 0, 0, 0, 0, 83, 0, 0, 0, 0]
  ])
]

set_option maxHeartbeats 4000000 in
private theorem certs_ok : ∀ i : Fin 147,
    checkTree 21 (certs.get i).1 (certs.get i).2.1 (List.flatten (certs.get i).2.2) = some [] ∧
      (holes (certs.get i).2.1).card ≤ (certs.get i).1 := by
  intro i
  fin_cases i <;> exact ⟨by decide +kernel, by decide⟩

private theorem tree_of (i : Fin 147) : TreeBound (n := 3) 21 (certs.get i).2.1 := by
  have h1 := (certs_ok i).1
  have h2 := (certs_ok i).2
  exact subtree_bound h2 h1

theorem bound4_3 : TreeBound (n := 3) 21 [((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)] := by
  apply branch_bound (k := (1, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨5, by decide⟩
  · exact tree_of ⟨6, by decide⟩
  · exact tree_of ⟨7, by decide⟩
  · exact tree_of ⟨8, by decide⟩
  · exact tree_of ⟨9, by decide⟩
  · exact tree_of ⟨10, by decide⟩
  · exact tree_of ⟨11, by decide⟩
  · exact tree_of ⟨12, by decide⟩
  · exact tree_of ⟨13, by decide⟩
  · exact tree_of ⟨14, by decide⟩
  · exact tree_of ⟨15, by decide⟩
  · exact tree_of ⟨16, by decide⟩

theorem bound4_10 : TreeBound (n := 3) 21 [((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 0, false⟩)] := by
  apply branch_bound (k := (2, 0)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨23, by decide⟩
  · exact tree_of ⟨24, by decide⟩
  · exact tree_of ⟨25, by decide⟩
  · exact tree_of ⟨26, by decide⟩
  · exact tree_of ⟨27, by decide⟩
  · exact tree_of ⟨28, by decide⟩
  · exact tree_of ⟨29, by decide⟩
  · exact tree_of ⟨30, by decide⟩
  · exact tree_of ⟨31, by decide⟩
  · exact tree_of ⟨32, by decide⟩
  · exact tree_of ⟨33, by decide⟩
  · exact tree_of ⟨34, by decide⟩

theorem bound4_11 : TreeBound (n := 3) 21 [((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 0, false⟩)] := by
  apply branch_bound (k := (2, 0)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨35, by decide⟩
  · exact tree_of ⟨36, by decide⟩
  · exact tree_of ⟨37, by decide⟩
  · exact tree_of ⟨38, by decide⟩
  · exact tree_of ⟨39, by decide⟩
  · exact tree_of ⟨40, by decide⟩
  · exact tree_of ⟨41, by decide⟩
  · exact tree_of ⟨42, by decide⟩
  · exact tree_of ⟨43, by decide⟩
  · exact tree_of ⟨44, by decide⟩
  · exact tree_of ⟨45, by decide⟩
  · exact tree_of ⟨46, by decide⟩

theorem bound4 : TreeBound (n := 3) 21 [((0, 0), ⟨1, 0, false⟩)] := by
  apply branch_bound (k := (1, 0)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨2, by decide⟩
  · exact tree_of ⟨3, by decide⟩
  · exact tree_of ⟨4, by decide⟩
  · exact bound4_3
  · exact tree_of ⟨17, by decide⟩
  · exact tree_of ⟨18, by decide⟩
  · exact tree_of ⟨19, by decide⟩
  · exact tree_of ⟨20, by decide⟩
  · exact tree_of ⟨21, by decide⟩
  · exact tree_of ⟨22, by decide⟩
  · exact bound4_10
  · exact bound4_11

theorem bound6_1 : TreeBound (n := 3) 21 [((1, 0), ⟨0, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (0, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨48, by decide⟩
  · exact tree_of ⟨49, by decide⟩
  · exact tree_of ⟨50, by decide⟩
  · exact tree_of ⟨51, by decide⟩
  · exact tree_of ⟨52, by decide⟩
  · exact tree_of ⟨53, by decide⟩
  · exact tree_of ⟨54, by decide⟩
  · exact tree_of ⟨55, by decide⟩
  · exact tree_of ⟨56, by decide⟩
  · exact tree_of ⟨57, by decide⟩
  · exact tree_of ⟨58, by decide⟩
  · exact tree_of ⟨59, by decide⟩

theorem bound6_3 : TreeBound (n := 3) 21 [((1, 0), ⟨0, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (0, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨61, by decide⟩
  · exact tree_of ⟨62, by decide⟩
  · exact tree_of ⟨63, by decide⟩
  · exact tree_of ⟨64, by decide⟩
  · exact tree_of ⟨65, by decide⟩
  · exact tree_of ⟨66, by decide⟩
  · exact tree_of ⟨67, by decide⟩
  · exact tree_of ⟨68, by decide⟩
  · exact tree_of ⟨69, by decide⟩
  · exact tree_of ⟨70, by decide⟩
  · exact tree_of ⟨71, by decide⟩
  · exact tree_of ⟨72, by decide⟩

theorem bound6_5 : TreeBound (n := 3) 21 [((1, 0), ⟨1, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (1, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨74, by decide⟩
  · exact tree_of ⟨75, by decide⟩
  · exact tree_of ⟨76, by decide⟩
  · exact tree_of ⟨77, by decide⟩
  · exact tree_of ⟨78, by decide⟩
  · exact tree_of ⟨79, by decide⟩
  · exact tree_of ⟨80, by decide⟩
  · exact tree_of ⟨81, by decide⟩
  · exact tree_of ⟨82, by decide⟩
  · exact tree_of ⟨83, by decide⟩
  · exact tree_of ⟨84, by decide⟩
  · exact tree_of ⟨85, by decide⟩

theorem bound6_7 : TreeBound (n := 3) 21 [((1, 0), ⟨1, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (1, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨87, by decide⟩
  · exact tree_of ⟨88, by decide⟩
  · exact tree_of ⟨89, by decide⟩
  · exact tree_of ⟨90, by decide⟩
  · exact tree_of ⟨91, by decide⟩
  · exact tree_of ⟨92, by decide⟩
  · exact tree_of ⟨93, by decide⟩
  · exact tree_of ⟨94, by decide⟩
  · exact tree_of ⟨95, by decide⟩
  · exact tree_of ⟨96, by decide⟩
  · exact tree_of ⟨97, by decide⟩
  · exact tree_of ⟨98, by decide⟩

theorem bound6_8 : TreeBound (n := 3) 21 [((1, 0), ⟨2, 0, false⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (2, 0)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨99, by decide⟩
  · exact tree_of ⟨100, by decide⟩
  · exact tree_of ⟨101, by decide⟩
  · exact tree_of ⟨102, by decide⟩
  · exact tree_of ⟨103, by decide⟩
  · exact tree_of ⟨104, by decide⟩
  · exact tree_of ⟨105, by decide⟩
  · exact tree_of ⟨106, by decide⟩
  · exact tree_of ⟨107, by decide⟩
  · exact tree_of ⟨108, by decide⟩
  · exact tree_of ⟨109, by decide⟩
  · exact tree_of ⟨110, by decide⟩

theorem bound6_9 : TreeBound (n := 3) 21 [((1, 0), ⟨2, 0, true⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (2, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨111, by decide⟩
  · exact tree_of ⟨112, by decide⟩
  · exact tree_of ⟨113, by decide⟩
  · exact tree_of ⟨114, by decide⟩
  · exact tree_of ⟨115, by decide⟩
  · exact tree_of ⟨116, by decide⟩
  · exact tree_of ⟨117, by decide⟩
  · exact tree_of ⟨118, by decide⟩
  · exact tree_of ⟨119, by decide⟩
  · exact tree_of ⟨120, by decide⟩
  · exact tree_of ⟨121, by decide⟩
  · exact tree_of ⟨122, by decide⟩

theorem bound6_10 : TreeBound (n := 3) 21 [((1, 0), ⟨2, 1, false⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (2, 0)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨123, by decide⟩
  · exact tree_of ⟨124, by decide⟩
  · exact tree_of ⟨125, by decide⟩
  · exact tree_of ⟨126, by decide⟩
  · exact tree_of ⟨127, by decide⟩
  · exact tree_of ⟨128, by decide⟩
  · exact tree_of ⟨129, by decide⟩
  · exact tree_of ⟨130, by decide⟩
  · exact tree_of ⟨131, by decide⟩
  · exact tree_of ⟨132, by decide⟩
  · exact tree_of ⟨133, by decide⟩
  · exact tree_of ⟨134, by decide⟩

theorem bound6_11 : TreeBound (n := 3) 21 [((1, 0), ⟨2, 1, true⟩), ((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (2, 1)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨135, by decide⟩
  · exact tree_of ⟨136, by decide⟩
  · exact tree_of ⟨137, by decide⟩
  · exact tree_of ⟨138, by decide⟩
  · exact tree_of ⟨139, by decide⟩
  · exact tree_of ⟨140, by decide⟩
  · exact tree_of ⟨141, by decide⟩
  · exact tree_of ⟨142, by decide⟩
  · exact tree_of ⟨143, by decide⟩
  · exact tree_of ⟨144, by decide⟩
  · exact tree_of ⟨145, by decide⟩
  · exact tree_of ⟨146, by decide⟩

theorem bound6 : TreeBound (n := 3) 21 [((0, 0), ⟨1, 1, false⟩)] := by
  apply branch_bound (k := (1, 0)) (by rfl)
  rintro ⟨q, s, d⟩
  fin_cases q <;> fin_cases s <;> cases d
  · exact tree_of ⟨47, by decide⟩
  · exact bound6_1
  · exact tree_of ⟨60, by decide⟩
  · exact bound6_3
  · exact tree_of ⟨73, by decide⟩
  · exact bound6_5
  · exact tree_of ⟨86, by decide⟩
  · exact bound6_7
  · exact bound6_8
  · exact bound6_9
  · exact bound6_10
  · exact bound6_11

theorem initialBound : TreeBound (n := 3) 21 [] := by
  apply canonical_start (by decide) (by decide)
  · intro a
    fin_cases a
    · exact tree_of ⟨0, by decide⟩
    · exact tree_of ⟨1, by decide⟩
  · intro a
    fin_cases a
    · exact bound4
    · exact bound6

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver BusyBeaver

-- The relabeling argument is from @steveDOTdigital's four-state reduction.
theorem normalize (n : ℕ) [NeZero n] (C : Candidate n) :
    ∃ M : Machine (Fin 2) (Fin n), M.IsHalting ∧ M.haltingNumber = C.M.haltingNumber := by
  classical
  let a := (Fintype.equivFinOfCardEq C.Γ_card).setValue default (default : Fin 2)
  let b := (Fintype.equivFinOfCardEq C.Λ_card).setValue default (default : Fin n)
  let f : PointedMap C.Γ (Fin 2) := ⟨a,by simp [a]⟩
  let conf (s : Cfg C.Γ C.Λ) : Cfg (Fin 2) (Fin n) := ⟨s.q.map b,s.tape.map f⟩
  let M : Machine (Fin 2) (Fin n) := fun q t =>
    (C.M (b.symm q) (a.symm t)).map (fun (q',cmd) => (q'.map b, Stmt.write (f cmd.symbol) cmd.dir))
  have step (s : Cfg C.Γ C.Λ) : M.step (conf s) = (C.M.step s).map conf := by
    obtain ⟨q,T⟩ := s
    cases q with
    | none => rfl
    | some q =>
      simp only [Machine.step,conf,Option.map_some,Tape.map_fst,M]
      change ((C.M (b.symm (b q)) (a.symm (a T.head))).map _).map _ = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases h : C.M q T.head with
      | none => rfl
      | some z =>
        obtain ⟨q',⟨t,d⟩⟩ := z
        simp [Tape.map_move,Tape.map_write]
  have start : conf (Machine.init []) = Machine.init [] := by
    simp [conf,Machine.init,Tape.map_mk₁,b]
  have trace (k : ℕ) : M.multiStep (Machine.init []) k = (C.M.multiStep (Machine.init []) k).map conf := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [Machine.multiStep_succ,Machine.multiStep_succ,ih]
      cases he : C.M.multiStep (Machine.init []) k with
      | none => rfl
      | some s => exact step s
  have stops (k : ℕ) : M.HaltsAfter (Machine.init []) k ↔ C.M.HaltsAfter (Machine.init []) k := by
    simp only [Machine.HaltsAfter,trace,Option.map_eq_none_iff]
  refine ⟨M,?_,?_⟩
  · obtain ⟨k,hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp C.M_isHalting
    exact (Machine.isHalting_iff_exists_haltsAt _).mpr ⟨k,(stops k).mpr hk⟩
  · unfold Machine.haltingNumber
    congr 1
    ext e
    constructor <;> rintro ⟨k,hk,rfl⟩
    · exact ⟨k,(stops k).mp hk,rfl⟩
    · exact ⟨k,(stops k).mpr hk,rfl⟩

end BeaverBound

namespace OMA.BB3Bound

open Turing Turing.BusyBeaver BusyBeaver

theorem bound : ∀ (C : Candidate 3) (n : ℕ), C.M.haltingNumber = n → n ≤ 21 := by
  intro C k hk
  obtain ⟨M, hM, hEq⟩ := BeaverBound.normalize 3 C
  rcases BeaverBound.initialBound M (BeaverBound.matches_empty M) with h | h
  · have hle : M.haltingNumber ≤ (21 : ℕ) := sInf_le ⟨21, h, rfl⟩
    rw [hEq, hk] at hle
    exact_mod_cast hle
  · exact (h hM).elim

end OMA.BB3Bound

section
open Turing Turing.BusyBeaver BusyBeaver

theorem OMA.solution : type_of% @BusyBeaver.BB_3 := by
  let S := {n : ℕ | ∃ C : Candidate 3, C.M.haltingNumber = n}
  have hm : 21 ∈ S := OMA.BB3Witness.witness
  have hub : ∀ n ∈ S, n ≤ 21 := fun n ⟨C, hC⟩ => OMA.BB3Bound.bound C n hC
  change sSup S = 21
  exact le_antisymm (csSup_le ⟨21, hm⟩ hub) (le_csSup ⟨21, hub⟩ hm)

end
