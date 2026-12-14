/- Standalone proof component for the one/zero-write Busy Beaver family.
This proves only return states 1, 2. -/
import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!

New certificate construction and assembly: Hanan Beer (@hananzlt).
The generic finite-automata verifier is reused from James Halldon (@Halldon),
merged PR1292. The tape-reader soundness lemmas and target reduction are by
@marcusbuffett (PR4876 and PR4509). Their attribution is retained.
The untrusted certificate search follows the direct FAR and n-gram CPS methods
from bbchallenge. Every resulting certificate is checked by Lean.

The following verifier originally established the three-state upper bound.

That original search branches on the first unassigned transition in 21 steps.
The present four-state application uses the first unassigned transition in
107 steps. The new bit-mask tests imply the original verifier checks. Nonhalting leaves use finite-automata reduction: a DFA summarizes
one half of the tape and an NFA recognizes a superset of configurations that
can reach an unassigned transition. The NFA excludes the entirely blank tape.
See Blanchard et al., *Determination of the fifth Busy Beaver value*, for the
finite-automata reduction method. Every certificate is checked by Lean.
-/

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

def unpack (n val : ℕ) : Certificate n :=
  let extra := val / 2 % 8
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 16 / dfaBase
  let width := n * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 16 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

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
  let C := unpack n val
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


end BeaverBound

namespace BeaverBound

def forceNat {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceNat v f = f v := by
  cases v <;> rfl

/-- Normalize packed fields once before the kernel checks repeated edge lookups. -/
def checkCertificateFast [NeZero n] (tb : Program n) (val : ℕ) : Bool :=
  forceNat (val / 2 % 8) fun extra =>
  let size := extra + 1
  forceNat (size ^ (2 * size - 1)) fun dfaBase =>
  forceNat (val / 16 % dfaBase) fun dfaCode =>
  forceNat (val / 16 / dfaBase) fun payload =>
  forceNat (2 ^ (n * size + 1)) fun initialBase =>
  forceNat (payload / initialBase) fun edges =>
  forceNat (payload % initialBase) fun blankReach =>
  let C : Certificate n := ⟨val % 2 == 1, ⟨extra,dfaCode⟩, edges,blankReach⟩
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

theorem checkCertificateFast_eq [NeZero n] (tb : Program n) (val : ℕ) :
    checkCertificateFast tb val = checkCertificate tb val := by
  simp only [checkCertificateFast, forceNat_eq]
  rfl
end BeaverBound
namespace BeaverBound

def Certificate.row (cert : Certificate n) (p : Node cert) (a : Symbol) : ℕ :=
  match p with
  | none => 2 ^ (n * cert.dfa.size)
  | some _ => (cert.edges >>> ((2 * nodeId cert p + a.val) *
      (n * cert.dfa.size + 1))) % 2 ^ (n * cert.dfa.size + 1)

theorem state_nodeId_lt (cert : Certificate n) (q : Fin n) (l : Fin cert.dfa.size) :
    nodeId cert (some (q,l)) < n * cert.dfa.size := by
  have hh := Nat.mul_le_mul_right cert.dfa.size (Nat.succ_le_of_lt q.isLt)
  simp only [Nat.succ_mul] at hh
  have hl := l.isLt
  simp only [nodeId]
  omega

theorem nodeId_lt (cert : Certificate n) (p : Node cert) :
    nodeId cert p < n * cert.dfa.size + 1 := by
  rcases p with _ | ⟨q,l⟩
  · simp [nodeId]
  · exact Nat.lt_succ_of_lt (state_nodeId_lt cert q l)

theorem row_bit (cert : Certificate n) (p q : Node cert) (a : Symbol) :
    (cert.row p a).testBit (nodeId cert q) = cert.edge p a q := by
  cases p with
  | none =>
    cases q with
    | none => simp [Certificate.row,Certificate.edge,nodeId]
    | some q =>
      have hh := state_nodeId_lt cert q.1 q.2
      simp [Certificate.row,Certificate.edge,ne_of_gt hh]
  | some p =>
    have hq := nodeId_lt cert q
    simp only [Certificate.row,Certificate.edge,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,hq,decide_true,Bool.true_and]

def rowsIncluded (a b : ℕ) : Bool := decide (a &&& b = a)

theorem rowsIncluded_bit {a b i : ℕ} (h : rowsIncluded a b = true)
    (ha : a.testBit i = true) : b.testBit i = true := by
  have he : a &&& b = a := of_decide_eq_true h
  have hh := congrArg (fun v => v.testBit i) he
  simpa only [Nat.testBit_and,ha,Bool.true_and] using hh

def checkAtBits (tb : Program n) (cert : Certificate n) (q : Fin n) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q,l)
  match tb.get (q,a) with
  | none => cert.edge p a none
  | some m =>
    if m.left then
      forceNat (cert.row p a) fun target =>
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if cert.dfa.next a' l' = l then
          (nodes cert).all fun s => if cert.edge (some (m.state,l')) a' s then
            rowsIncluded (cert.row s m.write) target
          else true
        else true
    else cert.edge p a (some (m.state,cert.dfa.next m.write l))

theorem checkAtBits_sound {tb : Program n} {cert : Certificate n} {q : Fin n}
    {a : Symbol} {l : Fin cert.dfa.size} (h : checkAtBits tb cert q a l = true) :
    checkAt tb cert q a l = true := by
  unfold checkAtBits checkAt at *
  cases hg : tb.get (q,a) with
  | none => simpa [hg] using h
  | some m =>
    simp only [hg] at h ⊢
    cases hd : m.left with
    | false => simpa [hd] using h
    | true =>
      simp only [hd,if_true,forceNat_eq] at h ⊢
      apply List.all_eq_true.mpr
      intro l' _
      apply List.all_eq_true.mpr
      intro a' _
      have hh := allFin (allFin h l') a'
      by_cases he : cert.dfa.next a' l' = l
      · simp only [he,if_true] at hh ⊢
        apply List.all_eq_true.mpr
        intro s _
        have hs := allNodes hh s
        by_cases hed : cert.edge (some (m.state,l')) a' s = true
        · simp only [hed,if_true] at hs ⊢
          apply List.all_eq_true.mpr
          intro t _
          by_cases het : cert.edge s m.write t = true
          · have hrow : (cert.row s m.write).testBit (nodeId cert t) = true := by
              rwa [row_bit]
            have ht := rowsIncluded_bit hs hrow
            rw [row_bit] at ht
            simp only [het,ht,Bool.not_true,Bool.false_or]
          · simp [het]
        · simp [hed]
      · simp [he]

def checkMachineBits (tb : Program n) (cert : Certificate n) : Bool :=
  (List.finRange n).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAtBits tb cert q a l

theorem checkMachineBits_sound {tb : Program n} {cert : Certificate n}
    (h : checkMachineBits tb cert = true) : checkMachine tb cert = true := by
  unfold checkMachineBits at h
  unfold checkMachine
  apply List.all_eq_true.mpr
  intro q _
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro l _
  exact checkAtBits_sound (allFin (allFin (allFin h q) a) l)

end BeaverBound

namespace BeaverBound

def checkBlankBits (cert : Certificate n) [NeZero n] : Bool :=
  cert.onBlank (some (0,0)) && !cert.onBlank none &&
    (nodes cert).all fun p => if cert.onBlank p then
      rowsIncluded (cert.row p 0) cert.blankReach
    else true

theorem checkBlankBits_sound {cert : Certificate n} [NeZero n]
    (h : checkBlankBits cert = true) : checkBlank cert = true := by
  simp only [checkBlankBits,Bool.and_eq_true_iff] at h
  unfold checkBlank
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
  apply List.all_eq_true.mpr
  intro p _
  have hp := allNodes h.2 p
  by_cases hb : cert.onBlank p = true
  · simp only [hb,if_true] at hp ⊢
    apply List.all_eq_true.mpr
    intro q _
    by_cases he : cert.edge p 0 q = true
    · have hrow : (cert.row p 0).testBit (nodeId cert q) = true := by rwa [row_bit]
      have hq := rowsIncluded_bit hp hrow
      change cert.onBlank q = true at hq
      simp only [he,hq,Bool.not_true,Bool.false_or]
    · simp [he]
  · simp [hb]

def checkCertificateBits [NeZero n] (tb : Program n) (val : ℕ) : Bool :=
  forceNat (val / 2 % 8) fun extra =>
  let size := extra + 1
  forceNat (size ^ (2 * size - 1)) fun dfaBase =>
  forceNat (val / 16 % dfaBase) fun dfaCode =>
  forceNat (val / 16 / dfaBase) fun payload =>
  forceNat (2 ^ (n * size + 1)) fun initialBase =>
  forceNat (payload / initialBase) fun edges =>
  forceNat (payload % initialBase) fun blankReach =>
  let C : Certificate n := ⟨val % 2 == 1, ⟨extra,dfaCode⟩, edges,blankReach⟩
  checkBlankBits C && checkMachineBits (if C.mirror then tb.flip else tb) C

theorem checkCertificateBits_sound [NeZero n] {tb : Program n} {val : ℕ}
    (h : checkCertificateBits tb val = true) : ¬ CanStop tb (start n) := by
  apply certificate_sound (val := val)
  rw [← checkCertificateFast_eq]
  unfold checkCertificateBits at h
  unfold checkCertificateFast
  simp only [forceNat_eq] at h ⊢
  exact Bool.and_eq_true_iff.mpr ⟨checkBlankBits_sound (Bool.and_eq_true_iff.mp h).1,
    checkMachineBits_sound (Bool.and_eq_true_iff.mp h).2⟩

end BeaverBound
namespace BeaverBound

/- The constructor is an untrusted finite calculation following direct FAR
saturation from bbchallenge. Its output must pass `checkCertificateFast`, whose
soundness is inherited from James Halldon's verifier. -/

def nfaRow (size edges p : ℕ) (a : Fin 2) : ℕ :=
  let width := 4 * size + 1
  if p = 4 * size then 1 <<< (4 * size)
  else (edges >>> ((2 * p + a.val) * width)) % (2 ^ width)

def nfaInsert (size edges p : ℕ) (a : Fin 2) (row : ℕ) : ℕ :=
  edges ||| (row <<< ((2 * p + a.val) * (4 * size + 1)))

def nfaInitial (tb : Program 4) (D : TapeDFA) : ℕ :=
  (List.finRange 4).foldl (fun e q =>
    (List.finRange 2).foldl (fun e a =>
      (List.finRange D.size).foldl (fun e l =>
        match tb.get (q,a) with
        | none => nfaInsert D.size e (q.val * D.size + l.val) a (1 <<< (4 * D.size))
        | some cmd => if cmd.left then e else
            nfaInsert D.size e (q.val * D.size + l.val) a
              (1 <<< (cmd.state.val * D.size + (D.next cmd.write l).val))) e) e) 0

def nfaCompose (size edges mask : ℕ) (a : Fin 2) : ℕ :=
  forceNat mask fun mask =>
  (List.range (4 * size + 1)).foldl (fun out p =>
    if mask.testBit p then out ||| nfaRow size edges p a else out) 0

def nfaIteration (tb : Program 4) (D : TapeDFA) (edges : ℕ) : ℕ :=
  (List.finRange 4).foldl (fun out q =>
    (List.finRange 2).foldl (fun out a =>
      match tb.get (q,a) with
      | none => out
      | some cmd => if cmd.left then
          (List.finRange D.size).foldl (fun out l =>
            (List.finRange 2).foldl (fun out b =>
              nfaInsert D.size out (q.val * D.size + (D.next b l).val) a
                (nfaCompose D.size edges (nfaRow D.size edges
                  (cmd.state.val * D.size + l.val) b) cmd.write)) out) out
        else out) out) edges

def nfaSaturate (tb : Program 4) (D : TapeDFA) : ℕ → ℕ → ℕ
  | 0, edges => edges
  | fuel + 1, edges => forceNat (nfaIteration tb D edges) fun next =>
      if next = edges then next else nfaSaturate tb D fuel next

def nfaBlankStep (size edges reach : ℕ) : ℕ :=
  reach ||| nfaCompose size edges reach 0

def nfaBlankReach (size edges : ℕ) : ℕ → ℕ → ℕ
  | 0, reach => reach
  | fuel + 1, reach => forceNat (nfaBlankStep size edges reach) fun next =>
      if next = reach then next else nfaBlankReach size edges fuel next

def constructCertificate (tb : Program 4) (choice : ℕ) : ℕ :=
  forceNat (choice / 2 % 8) fun extra =>
  let size := extra + 1
  forceNat (size ^ (2 * size - 1)) fun dfaBase =>
  forceNat (choice / 16 % dfaBase) fun code =>
  let D : TapeDFA := ⟨extra,code⟩
  let oriented := if choice % 2 == 1 then tb.flip else tb
  forceNat (nfaInitial oriented D) fun initial =>
  forceNat (nfaSaturate oriented D (2 * (4 * size + 1) ^ 2) initial) fun edges =>
  forceNat (nfaBlankReach size edges (4 * size + 1) 1) fun reach =>
  choice % 2 + 2 * extra + 16 * (code + dfaBase * (reach + 2^(4 * size + 1) * edges))

def checkChoice (tb : Program 4) (choice : ℕ) : Bool :=
  forceNat (constructCertificate tb choice) fun cert => checkCertificateBits tb cert

theorem choice_sound {tb : Program 4} {choice : ℕ}
    (h : checkChoice tb choice = true) : ¬ CanStop tb (start 4) := by
  apply checkCertificateBits_sound (val := constructCertificate tb choice)
  simpa only [checkChoice, forceNat_eq] using h


def decodeVarints : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, data, acc, shift =>
    forceNat (data % 256) fun b =>
    forceNat (data / 256) fun rest =>
    let next := acc + (b % 128) * 2 ^ shift
    if b < 128 then next :: decodeVarints fuel rest 0 0
    else decodeVarints fuel rest next (shift + 7)

def checkGen : ℕ → Program 4 → List ℕ → Option (List ℕ)
  | 0, _, certs => some certs
  | _ + 1, _, [] => none
  | fuel + 1, tb, v :: rest =>
    if v = 0 then
      match firstMissing tb 107 (start 4) with
      | none => none
      | some k => (moves 4).foldlM (fun xs m => checkGen fuel ((k, m) :: tb) xs) rest
    else if checkChoice tb (v - 1) then some rest else none

theorem gen_bound {fuel : ℕ} {tb : Program 4} {a b : List ℕ}
    (hCount : (holes tb).card ≤ fuel) (h : checkGen fuel tb a = some b) :
    TreeBound 107 tb := by
  induction fuel generalizing tb a b with
  | zero =>
    intro M hm
    exact upper_cannot_stop hm (no_holes_cannot_stop (by omega))
  | succ fuel ih =>
    cases a with
    | nil => simp [checkGen] at h
    | cons v rest =>
      by_cases hv : v = 0
      · simp only [checkGen, hv, if_true] at h
        cases hFirst : firstMissing tb 107 (start 4) with
        | none => simp [hFirst] at h
        | some k =>
          simp only [hFirst] at h
          apply branch_bound hFirst
          intro m
          obtain ⟨x, y, hy⟩ := succeeds_each h (mem_moves m)
          refine ih ?_ hy
          rw [holes_add, Finset.card_erase_of_mem (missing_is_hole hFirst)]
          omega
      · simp only [checkGen, hv, if_false] at h
        by_cases hc : checkChoice tb (v - 1) = true
        · intro M hm
          exact upper_cannot_stop hm (choice_sound hc)
        · simp [hc] at h

private def stepChild (tb : Program 4) (i : ℕ) : Option (Program 4) :=
  match firstMissing tb 107 (start 4), (moves 4)[i]? with
  | some k, some m => some ((k, m) :: tb)
  | _, _ => none

private def checkRootLeaf (tb : Program 4) (i : ℕ) (cd : ℕ × ℕ) : Bool :=
  match stepChild tb i with
  | some tb' => (checkGen 4 tb' (decodeVarints cd.1 cd.2 0 0)).isSome
  | none => false

private def checkBranchKid (tb : Program 4) (i j : ℕ) (cd : ℕ × ℕ) : Bool :=
  match stepChild tb i with
  | some tb' =>
    match stepChild tb' j with
    | some tb'' => (checkGen 3 tb'' (decodeVarints cd.1 cd.2 0 0)).isSome
    | none => false
  | none => false

private abbrev BK (tb : Program 4) (i j : ℕ) (b : List (ℕ × ℕ)) :=
  PLift (checkBranchKid tb i j (b.getD j (0, 0)) = true)

private theorem moves4_len : (moves 4).length = 16 := by decide

private theorem bound_of_children {tb : Program 4} {k : Key 4}
    (hFirst : firstMissing tb 107 (start 4) = some k)
    (hkids : ∀ i : Fin 16, TreeBound (n := 4) 107 ((k, (moves 4)[i.1]'(by rw [moves4_len]; exact i.2)) :: tb)) :
    TreeBound (n := 4) 107 tb := by
  apply branch_bound hFirst
  intro m
  rcases List.getElem_of_mem (mem_moves m) with ⟨i, hi, rfl⟩
  exact hkids ⟨i, by rwa [← moves4_len]⟩

private theorem bound_of_rootLeaf {tb : Program 4} {k : Key 4} {i : ℕ} {cd : ℕ × ℕ}
    {hi : i < (moves 4).length}
    (hCount : (holes tb).card ≤ 5)
    (h : checkRootLeaf tb i cd = true)
    (hFirst : firstMissing tb 107 (start 4) = some k := by decide +kernel) :
    TreeBound (n := 4) 107 ((k, (moves 4)[i]'hi) :: tb) := by
  unfold checkRootLeaf stepChild at h
  rw [hFirst, List.getElem?_eq_getElem hi] at h
  simp only at h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  refine gen_bound ?_ hb
  rw [holes_add, Finset.card_erase_of_mem (missing_is_hole hFirst)]
  omega

private theorem bound_of_branch {tb : Program 4} {k : Key 4} {i : ℕ} {kids : List (ℕ × ℕ)}
    {hi : i < (moves 4).length}
    (hCount : (holes tb).card ≤ 5)
    (h : ∀ j : Fin 16, checkBranchKid tb i j.1 (kids.getD j.1 (0, 0)) = true)
    (hFirst : firstMissing tb 107 (start 4) = some k := by decide +kernel) :
    TreeBound (n := 4) 107 ((k, (moves 4)[i]'hi) :: tb) := by
  have h0 := h ⟨0, by decide⟩
  unfold checkBranchKid stepChild at h0
  rw [hFirst, List.getElem?_eq_getElem hi] at h0
  simp only at h0
  cases hSecond : firstMissing ((k, (moves 4)[i]'hi) :: tb) 107 (start 4) with
  | none => simp [hSecond] at h0
  | some k2 =>
    apply bound_of_children hSecond
    intro j
    have hj := h j
    unfold checkBranchKid stepChild at hj
    rw [hFirst, List.getElem?_eq_getElem hi] at hj
    simp only [hSecond] at hj
    have hj2 : j.1 < (moves 4).length := by rw [moves4_len]; exact j.2
    rw [List.getElem?_eq_getElem hj2] at hj
    simp only at hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hj
    refine gen_bound ?_ hb
    rw [holes_add, Finset.card_erase_of_mem (missing_is_hole hSecond),
        holes_add, Finset.card_erase_of_mem (missing_is_hole hFirst)]
    omega

private def tb101 : Program 4 := [((0,0),⟨1,1,false⟩),((1,0),⟨2,1,false⟩),((2,0),⟨1,0,true⟩)]
private def lv101 : List (ℕ × ℕ × ℕ) := [(0,1,0x1),(2,1,0x1),(4,1,0x1),(5,1,0x1),(6,1,0x1),(8,1,0x1),(9,355,0x740101010101010101010101010000001de600740101010101010101010101010c96001de61de6000c960101010101010101010101011ab6000000000c960c960101010101010101010101011ab6000000000c960c960c961ab6000000000c961e960c961e960c96000c961e960c96000c961d860002000200020202000202020200000000000c961e961e961e960c961e960c960c96001e960c961e960c96001e961d8600000101010101010101010101010c9600000000010101010101010101010101010c9601740100010101010101010101010101010001000100010101530101010c96000c96000c9601010100010101010116d5010001000174010c960101010101010153010101000100747474740c967474740101010101010101010101010c96011ab601007474740c960001010101010101010101011e9601740100747400740174015301010153010101530153010001010101010101010c9601740100),(10,1,0x1),(12,299,0x10101010c9601010101010101010101010100000000000c960101010101010101010101015300000000010101010101010101010101000000000001010101010101000000000dd2a6ba01010101010dd2a6ba01000101530100000000530101010101530100000000005400540000005400000000000001015301530053000001010101010001000001010101010c9601740101010101010101010101010100010001000101011e9601740100015301530101010101010101010101010100000000000101010101010101010101015301530100010101010101010101010101000100010053535353530101010101010101010101010201020100535353000000000053535300535353005353530053000000535353535300535353005353530053000101015301530100)]
private def l101_6 : PLift (checkRootLeaf tb101 (lv101.getD 6 (0,0,0)).1 (lv101.getD 6 (0,0,0)).2 = true) := ⟨by decide +kernel⟩
private def l101_8 : PLift (checkRootLeaf tb101 (lv101.getD 8 (0,0,0)).1 (lv101.getD 8 (0,0,0)).2 = true) := ⟨by decide +kernel⟩
private def b101_1 : List (ℕ × ℕ) := [(1,0x1),(1,0x1),(1,0x1),(1,0x53),(1,0x1),(1,0x1),(1,0x1),(91,0xc96020c9600020202020202020200001e96001e960001010116d50101010001010100000000000c96020c9653020202020202020200001e96001e96530101011e96010101530101010001010101010101010101010100),(1,0x1),(1,0x74),(1,0x1),(2,0xc96),(33,0x740174015301530100000053010101010101010100530153000101015301010100),(60,0x747474740c96747474000ad797001e96021e96021e96020002000c96000c9602007474740c965301010104bb98017401000101010101010100747400),(125,0x10101010c96000c960000530153530100010001010101010c96017401000101010101010100010c96000c960001010101010101010c9653015300010c9601740101010101010101010c9601010100010000000ce49701010101010101010000010ce49700010101530101010001000100010101010101010001010100),(163,0x7401010101001e96001e960001010153010c96010074010101010c961de61de61de60001010153011de601000c9600000000021e96021e96020002000c96000c9654000c960c961e960c961e96021e96020c96021e96021e960c96001e96540000000000020002000200020010a6001ab602000c960c961e961ab601010c96010c96000c960000010101530100010000000000020002000200020000000000000c9600)]
private def k101_1_7 : BK tb101 1 7 b101_1 := ⟨by decide +kernel⟩
private def k101_1_12 : BK tb101 1 12 b101_1 := ⟨by decide +kernel⟩
private def k101_1_13 : BK tb101 1 13 b101_1 := ⟨by decide +kernel⟩
private def k101_1_14 : BK tb101 1 14 b101_1 := ⟨by decide +kernel⟩
private def k101_1_15 : BK tb101 1 15 b101_1 := ⟨by decide +kernel⟩
private def ok101_1 : PLift (∀ j : Fin 16, checkBranchKid tb101 1 j.1 (b101_1.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k101_1_7.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k101_1_12.1, k101_1_13.1, k101_1_14.1, k101_1_15.1]⟩
private def b101_3 : List (ℕ × ℕ) := [(1,0x1),(96,0x20000020202020202020200000ce497000ce497000101010ce49701010116d5010101000000000000020053020202020202020200000ce497000ce497530101010ce49701010104dc970101010001010101010101010101010100),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(86,0x1bf5021bf500020202020202020200000000000101000153010101010116d50100000000001bf5021bf553020202020202020200000000000101530100010101010153010001010101010101010101010100),(91,0xc96000c96000c96000c965300535353535300530000010001000101010001010101010101000c96530c96530c96530c96530053535353535353001e96011e96015301010153010101010101010001010101010101010101010100),(2,0xc96),(85,0x10a60210a60002020202020202020000010001000101010001010101010101000000000010a6020c9653020202020202020200000100015301010153010101010101010001010101010101010101010100),(2,0xc96),(101,0x10101010c96000c96000001010101010001000101010100010001530101010101010100010101010c96010c960100010101010101010001010101530153010001010101010101005301530153005300010101010101010101530053000101010101530100),(151,0x7401010101000100010c96000100010101010074010101010c96010c9601001de6010ffd9701010101000c960c960c960c96000ad7970000020ffd97020ffd970200020010a60010a602000000000ce49702000200020002000000000ce497000c960000000fa798020ce497020ce597020002000c96000c960ce4970010a6530100010c96010c96010000010001010101000c960c9600),(134,0x10101011d85001d85000001010101010001000101010100010001530101010101010100010101011d85011d8501000101010101010100010101015301530100010101010101010000010001010101010101010101000000000100000000010101010101010101010c9601000153010101010100010101000100015301010101010101000100),(157,0x7401010101000000001ab6010101010110a6010074010101010c96000c96000001010101010001000c9600000000020002000200020010a60010a654000c9610a6000c9600020ce497020c96021d86021d861ab600005400000000000200020aa7980200020010a60010a602001ab60c961ab61ab601010c96010c96000c9600000101010101000100000000000200020002000200000000000010a600)]
private def k101_3_1 : BK tb101 3 1 b101_3 := ⟨by decide +kernel⟩
private def k101_3_7 : BK tb101 3 7 b101_3 := ⟨by decide +kernel⟩
private def k101_3_8 : BK tb101 3 8 b101_3 := ⟨by decide +kernel⟩
private def k101_3_10 : BK tb101 3 10 b101_3 := ⟨by decide +kernel⟩
private def k101_3_12 : BK tb101 3 12 b101_3 := ⟨by decide +kernel⟩
private def k101_3_13 : BK tb101 3 13 b101_3 := ⟨by decide +kernel⟩
private def k101_3_14 : BK tb101 3 14 b101_3 := ⟨by decide +kernel⟩
private def k101_3_15 : BK tb101 3 15 b101_3 := ⟨by decide +kernel⟩
private def ok101_3 : PLift (∀ j : Fin 16, checkBranchKid tb101 3 j.1 (b101_3.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, k101_3_1.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k101_3_7.1, k101_3_8.1, by decide +kernel, k101_3_10.1, by decide +kernel, k101_3_12.1, k101_3_13.1, k101_3_14.1, k101_3_15.1]⟩
private def b101_7 : List (ℕ × ℕ) := [(140,0x2020202020202020ea79800000200000ce497000ce4970ce4970ce4970ce4970ffc980ce497000ce4970ce49700000ce4970ce49700000ce497000ce497020202020202020206a7985306a7980200000ce497000ce4970ef395890ce4970ad7980ffc980ce4970ce4970ffc980ce4970ad798000ffc980ce4970001010101010101010101010100),(96,0x740074007474740ffd97741ab674741ab6000010a6000000000001010101010101010000010ce49700740074007474741ab6740c9674741ab6000c9600000c96000c960001010101010101015300010ce4970001010101010101010101010100),(104,0x2020202020202020002000000000ce497000ce4970ce4970000000000000000000ce4970ce497000000000002020202020202020002005300000ce497000ce4970ef39589000ad79800000ce49700000000000ce4970001010101010101010101010100),(90,0x740074007474741ab6741ab674741ab600001ab6000000000001010101010101010100000000740074007474740c967400747410a60c960c960c9600000000000101010101010101010053000001010101010101010101010100),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(235,0x101010101010101010101010000000000010101010101010101010101000100010001010101010101010101010100530053000101010101010101010101010201020100010101010101010101010101020002000001010101010101010101010102010201000101010101010101010101010204e497020ce497000101010101010101010101010201020100010101010101010101010101020102010002b50ffd9701010101010101010101010102010201000cc516d50016d50016d504e4970008a79716d516d5000016d516d513c983d79b16d50000530002020202020202020202530253000ce49700),(83,0x10101010101010101010101020002000001010101010101010101010100000000000101010101010101010101010201020100010101010101010101010101020002000074027453020202021ab6530c965300),(251,0x1010101010101010101010106d7970006d7970000010101010101010101010101000100010001010101010101010101010106d79716d506d7970cc5000101010101010101010101010cc50116d501000cc501010101010101010101010100010001000101010101010101010101010000000ce4970001010101010101010101010100010001000cc516d516d5010101010101010101010101000100010004d7970cc504d7970cc5000000000cc50cc500000cc516d516d50cc50016d50016d50016d50f9d97000016d516d50ce49702d79716d516d50ce49716d500000004d797000016d5000ea79716d50000000cc516d516d50cc5000ce49700),(149,0x1010101010101010101010102000200000101010101010101010101010053005300010101010101010101010101025302530001010101010101010101010102530253007402740101010101010101010101011ab600000000020202021ab602000200000200000202020202020202000000000002020253020202020202020200000cc5000cc50202020002020202020202020000)]
set_option maxHeartbeats 0 in
private def k101_7_0 : BK tb101 7 0 b101_7 := ⟨by decide +kernel⟩
private def k101_7_1 : BK tb101 7 1 b101_7 := ⟨by decide +kernel⟩
private def k101_7_2 : BK tb101 7 2 b101_7 := ⟨by decide +kernel⟩
private def k101_7_3 : BK tb101 7 3 b101_7 := ⟨by decide +kernel⟩
private def k101_7_12 : BK tb101 7 12 b101_7 := ⟨by decide +kernel⟩
private def k101_7_13 : BK tb101 7 13 b101_7 := ⟨by decide +kernel⟩
private def k101_7_14 : BK tb101 7 14 b101_7 := ⟨by decide +kernel⟩
private def k101_7_15 : BK tb101 7 15 b101_7 := ⟨by decide +kernel⟩
private def ok101_7 : PLift (∀ j : Fin 16, checkBranchKid tb101 7 j.1 (b101_7.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [k101_7_0.1, k101_7_1.1, k101_7_2.1, k101_7_3.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k101_7_12.1, k101_7_13.1, k101_7_14.1, k101_7_15.1]⟩
private def b101_11 : List (ℕ × ℕ) := [(101,0xc96000c960002020202020202020c96000fa79802000002b50002b502b501010116d501010100010101000c960cc50c960cc502020202020202020c96530c9602001e9602b51e9602b553010101530101010cc50101010001010101010101010101010100),(90,0x54005414000254540214020000000ce497000ce4970101010101010101000101010000000000545454540002540c960200025400000ce497000ce4970101010101010101530101010001010101010101010101010100),(90,0x2020202020202020c96020000000002b50002b50cc50101010001010100010101000000000002020202020202020c96020c9653000002b50002b553010101530101010cc50101010001010101010101010101010100),(2,0x1ab6),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(111,0x101010101010101010101011ab600000000010101010101010101010101000cc50002b5000101010101010101010101010c9616d50c9602b5000101010101010101010101010216d50202b500010153010101010101010101010101010216d50202b50002b5010ffd975301530100),(129,0x740101010101010101010101010001000100740101010101010101010101010c96011de601000c960c960c960c9601010101010101010101010110a6010c96010001010101010101010101010100010001000c960101010101010101010101010c96010c96010010a60000010001010101010101010c96010c9601000c960c9600),(145,0x101010101010101010101011d85001d8500000101010101010101010101010002b50002b5000101010101010101010101011d85531d8553000101010101010101010101015316d516d502b50001010101010101010101010101010001000100015316d50106f3980001000101000c9600010101010101000100010000000001010c9601000101015316d50102b5000100),(162,0x740101010101010101010101010000000000740101010101010101010101011ab6000000000c960101010101010101010101011ab6000000000c9610a60101010101010101010101011ab6000000001ab60c960c961ab6000000001ab60010a6000c96000c960ffcd71ab6000c961d860002000204d7980202020002020202000000000010a6000ce497000c96000c960c96001d860c960ffc971ab600001d860000)]
private def k101_11_0 : BK tb101 11 0 b101_11 := ⟨by decide +kernel⟩
private def k101_11_1 : BK tb101 11 1 b101_11 := ⟨by decide +kernel⟩
private def k101_11_2 : BK tb101 11 2 b101_11 := ⟨by decide +kernel⟩
private def k101_11_12 : BK tb101 11 12 b101_11 := ⟨by decide +kernel⟩
private def k101_11_13 : BK tb101 11 13 b101_11 := ⟨by decide +kernel⟩
private def k101_11_14 : BK tb101 11 14 b101_11 := ⟨by decide +kernel⟩
private def k101_11_15 : BK tb101 11 15 b101_11 := ⟨by decide +kernel⟩
private def ok101_11 : PLift (∀ j : Fin 16, checkBranchKid tb101 11 j.1 (b101_11.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [k101_11_0.1, k101_11_1.1, k101_11_2.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k101_11_12.1, k101_11_13.1, k101_11_14.1, k101_11_15.1]⟩
private def b101_13 : List (ℕ × ℕ) := [(1,0x74),(1,0x74),(1,0x74),(2,0xc96),(35,0x530101010c9601740101010101010101010101010100010001000101011e9601740100),(35,0x10101011d8501740101010101010101010101010100010001000101011d8501740100),(1,0x74),(194,0xc96010101010101010101010101000add98001e96000c960101010101010101010101010200021d860001010101010101010101010102010201000b8601010101010101010101010102010201001e960101010101010101010101010201020100010101010101010101010101020102010001010101010101010101010102010201000101010101010101010101010001000100000000540014000c960c960c9600001439981414000ebf9800000000000000000c960b86000014001414000cc500),(35,0x740101010c9601740101010101010101010101010100010001000101010c9601740100),(52,0x747474740c9674747401010101010101010101010100010001007474740c960001010101010101010101011e9601740100747400),(35,0x740101011d8501740101010101010101010101010100010001000101011d8501740100),(97,0xc9601010101010101010101010100000000000c960c960c960c960c960c960101010101010101010101010000001db6000c960c960c960c9604bb98010101010101010101010100000000000c960001010101010101010101010000001db60000),(37,0x10101010c960174010101010101010101010101010016d5000cc5000101010cc501740100),(35,0x10101011d8501740101010101010101010101010100010001000101011d8501740100),(102,0x10101010101010101010101010101010c9600000000010101010101010101010101010c9601740100010101010101010101010101010053005300010101010101010c96000c960000010101010100010001000101010c960174010001010153010101000100),(135,0x10101011d850101010101010101010101010000001db6001d8501010101010101010101010153001e961db600010101010101010101010101000000000053011e961d8501015301001e96001e965316d5000dd2a6b9530116d50100020002000202020002020200000000000001011e9601001e960cc51e96001e961e961e9653011e96010000)]
private def k101_13_4 : BK tb101 13 4 b101_13 := ⟨by decide +kernel⟩
private def k101_13_5 : BK tb101 13 5 b101_13 := ⟨by decide +kernel⟩
private def k101_13_7 : BK tb101 13 7 b101_13 := ⟨by decide +kernel⟩
private def k101_13_8 : BK tb101 13 8 b101_13 := ⟨by decide +kernel⟩
private def k101_13_9 : BK tb101 13 9 b101_13 := ⟨by decide +kernel⟩
private def k101_13_10 : BK tb101 13 10 b101_13 := ⟨by decide +kernel⟩
private def k101_13_11 : BK tb101 13 11 b101_13 := ⟨by decide +kernel⟩
private def k101_13_12 : BK tb101 13 12 b101_13 := ⟨by decide +kernel⟩
private def k101_13_13 : BK tb101 13 13 b101_13 := ⟨by decide +kernel⟩
private def k101_13_14 : BK tb101 13 14 b101_13 := ⟨by decide +kernel⟩
private def k101_13_15 : BK tb101 13 15 b101_13 := ⟨by decide +kernel⟩
private def ok101_13 : PLift (∀ j : Fin 16, checkBranchKid tb101 13 j.1 (b101_13.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k101_13_4.1, k101_13_5.1, by decide +kernel, k101_13_7.1, k101_13_8.1, k101_13_9.1, k101_13_10.1, k101_13_11.1, k101_13_12.1, k101_13_13.1, k101_13_14.1, k101_13_15.1]⟩
private def b101_14 : List (ℕ × ℕ) := [(1,0x1),(130,0x2b50c9616d5000000000002b500001ab602b500000001000101010c960174010001010153010101000100000c960001010101000101010001010100010001740101010101000101010101010100010002b50c9616d50002b5001e9602b516d50000000cc50002b500010101000153010000000053015301010153010001010100),(1,0x1),(197,0x1010101000000000001010101010001000101010100010001530101010101010100010101010ad797530ad79753000001000116d55302b5000101010153015301000101010101010100000009d79700535353530000530000535353000001000153010101000101010101010100005309d7970053535353005353535316d55302b50000015301530101010001010101010101001ab616d50c9616d50000000002b516d500000002b500000001530101010101000000005301010101015301000116d50100),(1,0x1),(1,0x1),(1,0x1),(133,0x1010101010101010101010100000000005301010101010101010101010100010001000101010101010101010101010001000100010101010101010101010101000000000053010101010101010101010101000100010053535353531ab65310a6530000000000535353535316d553005300530c9600005300530053535353535353005300),(1,0x1),(108,0x101010101010101010101010000000000010101010101010101010101011e9601740100010101010101010101010101010101010100010001000101010ffd97000ffd97000ffd970101011ab60101010001010100010c96017401010101010c960101011e96010101000100),(1,0x1),(172,0x10101010101010101010101000000000001010101010101010101010100530053000101010101010101010101010ffcd716d50c9602b500010101010101010101010101535353530001010101010101010101010101010101000000000053015300000000005400001ab60000000002b55402b5000053000001015301005301530001530100000100010101010110a60101010ad79753015300535353000101530153530153530153010000),(1,0x1),(88,0x10101010101010101010101010101010000000000010101010101010101010101011e96017401000102b5010101010101010ffd97000ffd970000010101010100010001740101010c960174010001010153010101000100),(1,0x1),(156,0x1010101010101010101010101010101000000000001010101010101010101010100530053000101010101010101010101010ffcd716d50c9602b500010101010101010101010101535353530002b5010101010101010000000000010101010100010001015301005300535301010101015301007400741ab6000000000000000016d516d516d502b500010153015353535300010101010153010000)]
private def k101_14_1 : BK tb101 14 1 b101_14 := ⟨by decide +kernel⟩
private def k101_14_3 : BK tb101 14 3 b101_14 := ⟨by decide +kernel⟩
private def k101_14_7 : BK tb101 14 7 b101_14 := ⟨by decide +kernel⟩
private def k101_14_9 : BK tb101 14 9 b101_14 := ⟨by decide +kernel⟩
private def k101_14_11 : BK tb101 14 11 b101_14 := ⟨by decide +kernel⟩
private def k101_14_13 : BK tb101 14 13 b101_14 := ⟨by decide +kernel⟩
private def k101_14_15 : BK tb101 14 15 b101_14 := ⟨by decide +kernel⟩
private def ok101_14 : PLift (∀ j : Fin 16, checkBranchKid tb101 14 j.1 (b101_14.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, k101_14_1.1, by decide +kernel, k101_14_3.1, by decide +kernel, by decide +kernel, by decide +kernel, k101_14_7.1, by decide +kernel, k101_14_9.1, by decide +kernel, k101_14_11.1, by decide +kernel, k101_14_13.1, by decide +kernel, k101_14_15.1]⟩
private def b101_15 : List (ℕ × ℕ) := [(248,0x1010c96010c96000c9600000101010101000100010102b5010002b500039500010101010102b50100530102b5010c96000c960000015301530116d50100010102b5010ffd97000ffd970000010101010116d5010053530c96530c96000c9600005353530c96000053001e96011e96010ffd97000ffd970000010101000100010053530c96530c96000c9600005353530c96000053001e96011e96010ffd97000ffd9700000101010001000100540054000054000da5005400000c96540c96540002b501010c96010c96000c960000010101010100010001011d86010ffd97000ffd970000010ffd970101010001000cc516d516d502b500),(268,0x1402000cc50202020200000ce497000ce49700001db6000000001db60000000ce497000000000000000000140200000202020200000ce497000ce49704dc981db61db61db60ce4970ce497001db60000000ce49700020002020202020202020202020002000000000000000000001db6020016d50202020200020002020202020202020202020002000000000000000000001db61db6000a87971db61db61db61db60002020002000202025400020016d50202020200020000000054540c9654020002020000000000020002000202020000020000020202020000000000140004bb980000021db616d5020202020002000200020202540002000002020202000ce49700),(162,0x2b501010cc5010016d5001d8602b5010101010102b5010016d5010116d5010ffb97000ffb970000010101010116d50100000cc50016d50054000000020000540254000002b50000000000000000000200005402545400039553531d85531d85001d8500005353531d855300000016d501011d85011d85001d850000010101010100010001010fbb970100000000000106f3980101010001000cc50cc516d502b500),(2,0x1ab6),(119,0x1010c96010c9601010101010101010101010100010001000c96010101010101010101010101530153010001010101010101010101010100000000000101010c9601010101000100015301010101010101000000000002000200020002000000000fa79800010101015301530100010101010101010000),(120,0x10101011d8501010101010101010101010100010001001d85010101010101010101010101530153010001010101010101010101010100000000000101011d850101530100010001530001000101010100020002020202021db602020200001d85000fbf9800010100015301530100000100010101010000),(2,0x2b5),(247,0x1ab604d79710a60101010101010101010101010200020cc50001010101010101010101010102000200000101010101010101010101010200020000010101010101010101010101020002000001010101010101010101010100000000000101010101010101010101010200020000010101010101010101010101020002000001010101010101010101010102000200000101010101010101010101010000000000000000540054001ab61ab61ab600005400545400000000000cc50004d797001d861d860ffd97001d860004d7970cc500000000000000000010a60000005400545400000000000000000054540ffd9700000000540000),(208,0x101010101010101010101011ab600000000010101010101010101010101000cc50002b50001010101010101010101010154545454000101010101010101010101010cc516d516d502b50001010101010101010101010102000200000101010101010101010101010ffd970000000001010101010101010101010102000200000101010101010101010101011ab60000000001010101010101010101010102000200005401010101010101010101010102000200000101010101010101010101011d86000000000cc516d516d502b500),(175,0xc960101010101010101010101010c96010c9601000c960c960c9601010101010101010101010100010001000c960101010101010101010101010c96010ffd97010001010101010101010101010100000000000c960c960c960c960c96000c9600000ffd97000ffd970c96000c96000c96000c960000020002020202021a8602020200001d85001db6000c960ffc970ffc970ffc970c960ffc970c960ffc97000ffc970c96000c96000ffd97000000),(188,0x540101010101010101010101010002b50002b50001010101010101010101010102000200000101010101010101010101010cc516d516d502b500010101010101010101010101020002000054010101010101010101010101020002000003950101010101010101010101010200020000540101010101010101010101010200020000010101010101010101010101000000000000540000005400540c9654000054545454000cc500000000000000000c96540000545454540002b500),(176,0xc960101010101010101010101010c96000000000c960c960c9601010101010101010101010100000006dc98000c960101010101010101010101010c96000ffd970ffc970001010101010101010101010100000000000c960c960c960c960c96000c9600000ffd97000ffd970c96000c96000c96000c9606e398000200020202020204bc98020202000000000286000c9600000ffc970c960ffc970c960ffc9700000c96000c96000ffd970ffc970000),(73,0x10101010c9601010101010101010101010100010001000c9601010101010101010101010153015301000101010101010101010101010016d50002b5000101010cc516d516d502b500),(130,0x10101011d8501010101010101010101010100010001001d850101010101010101010101015301530100010101010101010101010101001db600000001010101010101010101010100010001000101010101010101010101010100010001001d855422efcdcef0ad5403bc86f90054001db6545454000016d50016d5000c9602b500),(98,0x1010101010101010101010101010101000000000016d501010101010101010101010100010001001d8616d501010101010101000000000c96010101010116d5010002b502b57416d516d50002b5000c960016d500000cc50cc516d502b50002b500),(117,0x10101011d8501010101010101010101010100000000001d85010101010101010101010101530000000001010101010101010101010100000000000101011d850101530100000000530101010101530100020da6020002020200020202000000000000010113015300530000010101010100010000)]
private def k101_15_0 : BK tb101 15 0 b101_15 := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def k101_15_1 : BK tb101 15 1 b101_15 := ⟨by decide +kernel⟩
private def k101_15_2 : BK tb101 15 2 b101_15 := ⟨by decide +kernel⟩
private def k101_15_4 : BK tb101 15 4 b101_15 := ⟨by decide +kernel⟩
private def k101_15_5 : BK tb101 15 5 b101_15 := ⟨by decide +kernel⟩
private def k101_15_7 : BK tb101 15 7 b101_15 := ⟨by decide +kernel⟩
private def k101_15_8 : BK tb101 15 8 b101_15 := ⟨by decide +kernel⟩
private def k101_15_9 : BK tb101 15 9 b101_15 := ⟨by decide +kernel⟩
private def k101_15_10 : BK tb101 15 10 b101_15 := ⟨by decide +kernel⟩
private def k101_15_11 : BK tb101 15 11 b101_15 := ⟨by decide +kernel⟩
private def k101_15_12 : BK tb101 15 12 b101_15 := ⟨by decide +kernel⟩
private def k101_15_13 : BK tb101 15 13 b101_15 := ⟨by decide +kernel⟩
private def k101_15_14 : BK tb101 15 14 b101_15 := ⟨by decide +kernel⟩
private def k101_15_15 : BK tb101 15 15 b101_15 := ⟨by decide +kernel⟩
private def ok101_15 : PLift (∀ j : Fin 16, checkBranchKid tb101 15 j.1 (b101_15.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [k101_15_0.1, k101_15_1.1, k101_15_2.1, by decide +kernel, k101_15_4.1, k101_15_5.1, by decide +kernel, k101_15_7.1, k101_15_8.1, k101_15_9.1, k101_15_10.1, k101_15_11.1, k101_15_12.1, k101_15_13.1, k101_15_14.1, k101_15_15.1]⟩
theorem partitioned101 : TreeBound (n := 4) 107 tb101 := by
  refine bound_of_children (tb := tb101) (k := (1, 1)) (by decide +kernel) fun i => ?_
  fin_cases i
  exacts [bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 0 (0,0,0)).1 (lv101.getD 0 (0,0,0)).2 = true), bound_of_branch (by decide) ok101_1.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 1 (0,0,0)).1 (lv101.getD 1 (0,0,0)).2 = true), bound_of_branch (by decide) ok101_3.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 2 (0,0,0)).1 (lv101.getD 2 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 3 (0,0,0)).1 (lv101.getD 3 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 4 (0,0,0)).1 (lv101.getD 4 (0,0,0)).2 = true), bound_of_branch (by decide) ok101_7.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 5 (0,0,0)).1 (lv101.getD 5 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) l101_6.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb101 (lv101.getD 7 (0,0,0)).1 (lv101.getD 7 (0,0,0)).2 = true), bound_of_branch (by decide) ok101_11.1, bound_of_rootLeaf (by decide) l101_8.1, bound_of_branch (by decide) ok101_13.1, bound_of_branch (by decide) ok101_14.1, bound_of_branch (by decide) ok101_15.1]

private def tb102 : Program 4 := [((0,0),⟨1,1,false⟩),((1,0),⟨2,1,false⟩),((2,0),⟨2,0,true⟩)]
private def lv102 : List (ℕ × ℕ × ℕ) := [(0,1,0x1),(2,1,0x1),(4,1,0x1),(6,1,0x1),(8,1,0x1),(9,1,0x1),(10,1,0x1),(11,1,0x1),(12,337,0x101010101010101010101010101010101010101000000000001010101010101010101010100000000001ab601010101010101010101010100005300001ab6001ab6001ab6000c9613e2a2e99c0c96000c961d860000000000010100015301010100000000000153010001010101010101010001000100000100000101530153010101530053000001530100000101010101010101011ab60174010c96000c961e960c961e960c961e960c96000c961d860000001e9600017401000153010101530153010c96000c96020202020202020200000000000000000000000100010001000100010dd2a6b901000c96000c960202020202020202530053005300530000000202020202020202020253025300535353000000020202020202020202020002000053535300000000000101010001010101010c960100530000005300015301530153015301530100530001530100)]
private def l102_8 : PLift (checkRootLeaf tb102 (lv102.getD 8 (0,0,0)).1 (lv102.getD 8 (0,0,0)).2 = true) := ⟨by decide +kernel⟩
private def b102_1 : List (ℕ × ℕ) := [(1,0x1),(1,0x1),(1,0x1),(100,0x2020202020202000202020200001e96001e960ff597001e961e9600001e96000000001e96000000000002020202020202530202020200001e96001e960ff597001e961e96001e961e961e961e9600001e960001010101010101010101010100),(1,0x1),(1,0x74),(1,0x1),(2,0xc96),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(33,0x740174010101010153015301000000535353535353535353005353530001010100),(61,0x74747474747474740c967474740000001e96001e960c961e960c96000c96000c96000c960fbd980053010101010101011e960174010001010100747400),(103,0x1010101010101010c96000c960000010101000101010101010101010c96017401000101010001010101010c96000c960001010101010101010001010100010c960174010101010101010101000101010001005300005353535300530053535353530001010100),(168,0x740101010101010101000000001bf501010100740101010101010101541de6541de60001010100740c96741ab61ab60000001e96001e960c961e960c96000c96000c96000c961d86000c960c96000c961e960c960c960c961e960c961e960c960c960c96001e961d86000000000000000c96001ab6000c9606d79810a6001ab61d8600010100010101010154005400000101010001010101010101015400540000010101000c9600)]
private def k102_1_3 : BK tb102 1 3 b102_1 := ⟨by decide +kernel⟩
private def k102_1_12 : BK tb102 1 12 b102_1 := ⟨by decide +kernel⟩
private def k102_1_13 : BK tb102 1 13 b102_1 := ⟨by decide +kernel⟩
private def k102_1_14 : BK tb102 1 14 b102_1 := ⟨by decide +kernel⟩
private def k102_1_15 : BK tb102 1 15 b102_1 := ⟨by decide +kernel⟩
private def ok102_1 : PLift (∀ j : Fin 16, checkBranchKid tb102 1 j.1 (b102_1.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, by decide +kernel, by decide +kernel, k102_1_3.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k102_1_12.1, k102_1_13.1, k102_1_14.1, k102_1_15.1]⟩
private def b102_3 : List (ℕ × ℕ) := [(2,0x2b5),(1,0x54),(2,0xcc5),(97,0x2020202020202000202020200000000000cc516d516d51bf50cc51bf500000cc516d516d50cc500000000000202020202020253020202020000000000000000000cc50cc516d6000016d516d50cc50001010101010101010101010100),(98,0xc96000c96000c96540c96005400005400000cc5000000010001000101010001010101010101000c960cc50c960cc50c96000c960c96545400000016d50c960cc5001e96011e96015301010153010101010101010001010101010101010101010100),(106,0x10a610a610a610a610a610a610a6001ab6000010a600000000000ff5970101010001010153010101000000000010a610a610a60c9610a60ff59710a60c9610a603b7a1990c960000000000001301010153010101000101010001010101010101010101010100),(85,0x20202021bf5020c96000202020200000100010001010100010101010101010000000000020202021bf5020c96530202020200000100015301010153010101010101010001010101010101010101010100),(2,0x1ab6),(85,0x20202020c96020c96000202020200000100010001010100010101010101010000000000020202020c96020c96530202020200000100015301010153010101010101010001010101010101010101010100),(1,0x74),(1,0x54),(1,0x74),(165,0x54545454745474001ab60000000016d55402b50054545454005400000016d50000540cc55402b500545454547400741bf50c965400000016d55402b500545454547400741bf55402b500000016d55402b5001bf553005300010101010101010101010001001bf51bf55402b554005400010101010101010101010001000000530001010101010101010101000100530053000101010101010101010100010016d55402b500),(231,0x74545454540c96000c9603d7970016d500000000541de60074545454545400541db65402b500000000541de6007400000006e3981ab60ff59710a60ff49710a60010a606e39810a60010a60faf9800740c9610a600005400540054545454000cc50000540000000ffd97000ffd971ab60ff59710a60ff49710a60010a6148610a60010a600000c96000000001ab60ff59710a60ff49710a60010a606e39810a60010a60fbd9800000000000c96000c960ff4d70c96000c960c960000000ce497000c96000ce497000ce4970c960ce4970c960ff4970c96000c960c960c96000ce4970ce4970000),(213,0x545454545454540054000000000cc55402b500545454545454540995000cc500005402b55402b5005454545454005454545400000016d55402b50054545454000000005402b51db6000016d55402b500530cc55300010101010101010101000000005453005300010101010101010101010001005300530001010101010101010101000100005400540101010101010101010000000016d500000000010101010101010101010c9601000000530001010101010101010101000100540cc554545454005400000016d50000540cc55402b50002b500),(231,0x745454545400540000000000001bf50cc55402b5007454545454540cc55400540000000002b55402b500741ab674000000001ab60010a60ff4d710a60010a60c961ab60010a61d86001ab6000000001ab60010a60ff4d710a60010a60c961ab60010a61d8600000ffd97000ffd971ab60ff59710a60ff49710a60010a6148610a60010a60fbb980010a6000ce4970010a60ce49710a60ff49710a60010a60c961ab600001d8600000000001ab6001ab6001ab6001ab61d861ab6001ab61d86005416d50016d554545400540000000054545400545454545454540054000000005454540010a600)]
private def k102_3_3 : BK tb102 3 3 b102_3 := ⟨by decide +kernel⟩
private def k102_3_4 : BK tb102 3 4 b102_3 := ⟨by decide +kernel⟩
private def k102_3_5 : BK tb102 3 5 b102_3 := ⟨by decide +kernel⟩
private def k102_3_6 : BK tb102 3 6 b102_3 := ⟨by decide +kernel⟩
private def k102_3_8 : BK tb102 3 8 b102_3 := ⟨by decide +kernel⟩
private def k102_3_12 : BK tb102 3 12 b102_3 := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def k102_3_13 : BK tb102 3 13 b102_3 := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def k102_3_14 : BK tb102 3 14 b102_3 := ⟨by decide +kernel⟩
private def k102_3_15 : BK tb102 3 15 b102_3 := ⟨by decide +kernel⟩
private def ok102_3 : PLift (∀ j : Fin 16, checkBranchKid tb102 3 j.1 (b102_3.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, by decide +kernel, by decide +kernel, k102_3_3.1, k102_3_4.1, k102_3_5.1, k102_3_6.1, by decide +kernel, k102_3_8.1, by decide +kernel, by decide +kernel, by decide +kernel, k102_3_12.1, k102_3_13.1, k102_3_14.1, k102_3_15.1]⟩
private def b102_5 : List (ℕ × ℕ) := [(1,0x1),(1,0x74),(1,0x1),(81,0x20002000202020202020202020002020000000000010101010101010101010001000200020002020202020202020200020200000000000101010101010101010153010001010101010101010101010100),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(17,0x7401740101010101530101015301530100),(50,0x747474747474747474747474020002020202020202020202025402540000010101010101010101010112f601740100747400),(99,0x1010101010101010101010100000000000101010101010101010101010100017401000101010101010101010101010101010101000100010001010100000000530153010c9601530100015301000100017401010101011ab601010100010101000100),(154,0x740101010101010101010101010000001de600740101010101010101010101010200021de6007474747474010101010101010101010101020002000074740200020202020202020202020200020000000000000c961e960c960c960c96000c961e9600000c961d860002000202020202020202020202000200000c961e961e961e960c960c960c960c960c961e960c960c9600001e961d860000)]
private def k102_5_3 : BK tb102 5 3 b102_5 := ⟨by decide +kernel⟩
private def k102_5_12 : BK tb102 5 12 b102_5 := ⟨by decide +kernel⟩
private def k102_5_13 : BK tb102 5 13 b102_5 := ⟨by decide +kernel⟩
private def k102_5_14 : BK tb102 5 14 b102_5 := ⟨by decide +kernel⟩
private def k102_5_15 : BK tb102 5 15 b102_5 := ⟨by decide +kernel⟩
private def ok102_5 : PLift (∀ j : Fin 16, checkBranchKid tb102 5 j.1 (b102_5.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, by decide +kernel, by decide +kernel, k102_5_3.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k102_5_12.1, k102_5_13.1, k102_5_14.1, k102_5_15.1]⟩
private def b102_7 : List (ℕ × ℕ) := [(89,0xc96000c9600020202020202020216d60054020000010001000101010101010100010101000c96530c965302020202020202021e96535402001e96011e96015301010101010101530101010001010101010101010101010100),(81,0x20002000202020202020202020002020000000000010101010101010100010101000200020002020202020202020200020200540054000101010101010101530101010001010101010101010101010100),(83,0x202020202020202000200000000010001000101010101010100010101000000000002020202020202021bf5021bf55300000100015301010101010101530101010001010101010101010101010100),(81,0x20002000202020202020202020002020000000000010101010101010101000000000200020002020202020202020200020200000000000101010101010101010053000001010101010101010101010100),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(1,0x1),(100,0x10101010101010101010101000000000001010101010101010101010100010001000101010101010101010101011e96010c9601000101010101010101010101010201020100010101010101530100531e96020202020202020202025302530001530100),(118,0x740101010101010101010101010001000100740101010101010101010101010201020100747474747401010101010101010101010102010201007474020002020202020202020202025402540000000100010101010101010100010001000c96000ce497010ce4970101010101010101540154010000),(132,0x101010101010101010101011d8500540000010101010101010101010101000100010001010101010101010101010100015401000101010101010101010101010001530100010101010101010101010101010101010101000100010001005300005353535353000c9600535353530001000000000101010101010c960100010101000100),(144,0x7401010101010101010101010100000000007401010101010101010101010102000200007474747474010101010101010101010101020002000074740200020202020202020202020200020000000000001ab6001ab6001ab60010a60000000c961d8600020002020202020202020202020002000010a600000010a61ab610a61ab61ab6001ab60c960000001d860000)]
private def k102_7_0 : BK tb102 7 0 b102_7 := ⟨by decide +kernel⟩
private def k102_7_1 : BK tb102 7 1 b102_7 := ⟨by decide +kernel⟩
private def k102_7_2 : BK tb102 7 2 b102_7 := ⟨by decide +kernel⟩
private def k102_7_3 : BK tb102 7 3 b102_7 := ⟨by decide +kernel⟩
private def k102_7_12 : BK tb102 7 12 b102_7 := ⟨by decide +kernel⟩
private def k102_7_13 : BK tb102 7 13 b102_7 := ⟨by decide +kernel⟩
private def k102_7_14 : BK tb102 7 14 b102_7 := ⟨by decide +kernel⟩
private def k102_7_15 : BK tb102 7 15 b102_7 := ⟨by decide +kernel⟩
private def ok102_7 : PLift (∀ j : Fin 16, checkBranchKid tb102 7 j.1 (b102_7.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [k102_7_0.1, k102_7_1.1, k102_7_2.1, k102_7_3.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k102_7_12.1, k102_7_13.1, k102_7_14.1, k102_7_15.1]⟩
private def b102_13 : List (ℕ × ℕ) := [(1,0x74),(1,0x74),(1,0x74),(298,0xc96001e96001e960fecd7001e961e9600001e961e960000001e96000c96001d861e960c961e961e961e961e96001d861e960c960c9600001d86000c96000c960c960c960c960c960c960c96000c960c960c960c960c960c96001e960c961e960c960c960c960c960c960c960c960c960c960c960c96000c961e96000c961e960c960c960c960c960c960c960c961e960c961e961e96001e961e96000c96001400141e96141e96005402001402020202000c961e960c960c960c960c960c960c960c960c960c960c960c96000c961e96001d861d861d860c961d861d861d861d861e96001d860c960000001d860000540054025402005402005402020202000016d51bf516d50014000054020c9616d50202020200000000000200020c965402000002020202001e9600),(44,0x74010101010101010c960174010c96000c960c960b861e960b861e960c96000c96000000001e960001740100),(52,0x7474747474747474747474740200020202020216d602020200001d85001e96000001010101010101010101010001740100747400),(1,0x54),(2,0xc96),(1,0x74),(1,0x74),(36,0x101010101010101540154010200021e9602020216d602020200001d8500000001540100),(1,0x74),(36,0x10101010101010154015401020002021402141e96540254000016d5000cc50001540100),(36,0x101010101010101540154010200021e9602020216d602020200001d8500000001540100),(85,0x10101010101010101010101010101010101010100000000000101010101010101010101010100017401000100540054745474000c96000000000cc55402b5000101010101010101010c9601740100010101000100),(104,0x101010101010101540101010101010101010101010000001e9600540101010101010101010101010000531de6000216d602000202020002020200000000000001015301005353000000000000015301005401011e96015353131e96531e96531e96000153010000)]
set_option maxHeartbeats 0 in
private def k102_13_3 : BK tb102 13 3 b102_13 := ⟨by decide +kernel⟩
private def k102_13_4 : BK tb102 13 4 b102_13 := ⟨by decide +kernel⟩
private def k102_13_5 : BK tb102 13 5 b102_13 := ⟨by decide +kernel⟩
private def k102_13_10 : BK tb102 13 10 b102_13 := ⟨by decide +kernel⟩
private def k102_13_12 : BK tb102 13 12 b102_13 := ⟨by decide +kernel⟩
private def k102_13_13 : BK tb102 13 13 b102_13 := ⟨by decide +kernel⟩
private def k102_13_14 : BK tb102 13 14 b102_13 := ⟨by decide +kernel⟩
private def k102_13_15 : BK tb102 13 15 b102_13 := ⟨by decide +kernel⟩
private def ok102_13 : PLift (∀ j : Fin 16, checkBranchKid tb102 13 j.1 (b102_13.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, by decide +kernel, by decide +kernel, k102_13_3.1, k102_13_4.1, k102_13_5.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, k102_13_10.1, by decide +kernel, k102_13_12.1, k102_13_13.1, k102_13_14.1, k102_13_15.1]⟩
private def b102_14 : List (ℕ × ℕ) := [(1,0x1),(120,0x1010101010101010000000000010101000101010101010101011e96017401000101010001010101010101010100010001530cc50102b50001010100000c9600740101010001010100010101000100017401740101011e96010101010101010001000000000000530ad79800015301010153010001010100),(1,0x1),(192,0x54000054547400000000000002b50000000053000053535353005300535353535300000000005400740c9609d79716d50002b500000c96000000530000535353535353535300535353000053000053535353000000005302b55353005353530000000074007400000cc500000002b5000000000100010001010100010101010101010000530000745301530ffcd716d50102b50153535300000100015301010153010101010101010000000000000001000001010101015301005316d55300),(1,0x1),(120,0x101010101010101010101011ab600000000010101010101010101010101010c96017401000101010101010101010101010100010001000101010101010101010101010101010000000ce497000101010c96000c960074010101000101010101010100010c96017401740101010101010153010101000100),(1,0x1),(190,0x101010101010101010101011ab600000000010101010101010101010101000100010001010101010101010101010110a60cc50c9602b50001010101010101010101010153015301000101010101010101010101010000000000015301010101010101010101010101000000000001530100000ad7970074005300000153010101000100000100010001010101010101010101010000000ad7970074007416d516d50116d501530116d50100000153015301010101010101010101010000),(1,0x1),(1,0x1),(1,0x1),(81,0x10101010101010101010101010101010101010100000000005301010101010101010101010100530053005300530000535353530000000000535353005301010101010101010001000100530153005300),(1,0x1),(84,0x101010101010101010101010101010101010101000000000001010101010101010101010101000174010001745474005454740000000000000cc55402b5000101010101010101011e9601740100010101000100),(1,0x1),(152,0x101010101010101010101010101010101010101000000000001010101010101010101010100530053000101010101010101010101010002b50c9602b50001010101010101010101010100535353007454740054547400000000000002b55402b500010153015301010100530053000153010001010101010101010ad7970100010000010000010153015301010153535353000153010000)]
private def k102_14_1 : BK tb102 14 1 b102_14 := ⟨by decide +kernel⟩
private def k102_14_3 : BK tb102 14 3 b102_14 := ⟨by decide +kernel⟩
private def k102_14_5 : BK tb102 14 5 b102_14 := ⟨by decide +kernel⟩
private def k102_14_7 : BK tb102 14 7 b102_14 := ⟨by decide +kernel⟩
private def k102_14_11 : BK tb102 14 11 b102_14 := ⟨by decide +kernel⟩
private def k102_14_13 : BK tb102 14 13 b102_14 := ⟨by decide +kernel⟩
private def k102_14_15 : BK tb102 14 15 b102_14 := ⟨by decide +kernel⟩
private def ok102_14 : PLift (∀ j : Fin 16, checkBranchKid tb102 14 j.1 (b102_14.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [by decide +kernel, k102_14_1.1, by decide +kernel, k102_14_3.1, by decide +kernel, k102_14_5.1, by decide +kernel, k102_14_7.1, by decide +kernel, by decide +kernel, by decide +kernel, k102_14_11.1, by decide +kernel, k102_14_13.1, by decide +kernel, k102_14_15.1]⟩
private def b102_15 : List (ℕ × ℕ) := [(173,0x1010c9601010101010c96000c96000001010100010102b50113a60101010016d5000002b501010100530102b501530101010c96540c96000001010100010102b501530101010cc502b50ff5970000010101001bf501010c9601010101010c96000c960000010101001bf51bf55402b553535453535353535400540000005453001e96011e96011db601010100001db6000001010100020002000002000054020000020202020016d55402b500),(164,0x1010101010101015400540000010101000101010101010101000000005401010100010101010101010154545400000101010001010101010101015400540000010101005401010101010101015400540000010101005454545454545454545454545400540000005454000cc502000200000200005402000cc50202020200020002005402541db654020000020202020054020002000002000054020000020202020000),(186,0x5401010cc50102b5010101000cc5000002b50101010016d5010116d501530101010cc502b50eb5000001010100015354530101010154005400000101010054010154010101010154005400000101010001011db6010101010100001db6000001010100000cc50016d51bf5141bf50054020000540214140016d5000000001bf5001bf51bf55402000000021bf55400000100011e960101010000000000010101000216d50216d5000200005402000002020202000cc55402b500),(324,0x1ab604d7970cc50000000cc500000cc50000000cc516d5140cc50010a6001d86000c960dd2a6ba000ad7980ad798001d86000c960c9600001d860010a60010a61ab610a61ab610a610a61ab61ab610a61ab610a60000000000540054025402005402000cc5020202020010a60010a610a610a61ab610a610a610a610a610a610a61ab6000000001ab60010a60ad79810a60010a610a610a60ff4d710a60c9600000000001ab61bf5540acfcab9540054000054020054020202020010a60010a610a610a61ab610a610a610a610a610a610a61ab6000000001d8600000c961d860ea7981d860c96000c9604db888a1ab60da7980000000000540054025402005402005402020202000000000016d654140bd79754020c96000202020200000000000200020c965402000cc50202020200000000000000000054020ff99700020202020000),(162,0x101010101010101010101011ab600000000010101010101010101010101000cc50002b5000101010101010101010101010c9616d50c960cc5000101010101010101010101015416d55402b5001bf501010101010101010101010100000000001bf51bf5545401010101010101010101010154005400000101010101010101010101010cc600540000000000000c96540c960054540054545454540016d55402b500),(158,0x740101010101010101010101010001540100747474747474740101010101010101010101010001000100740101010101010101010101010001540100020002020202020002020200000000000010a60010a6001ab60ff59710a60ff49700000006e39800000c960000020002020202025402020254001d85540fbf980010a60ffc97000ffc9710a610a610a60c9610a60010a60fec9700000ff597000000),(173,0x20101010101010101010101010002b50002b500020101010101010101010101010216d50202b500010101010101010101010101020002000002010101010101010101010101020002000001010101010101010101010100001db60000540201010101010101010101010102000200000101010101010101010101010000000000005400541bf5541bf5005402005402020202000cc5000000001bf5001bf51bf514020000020202020002b500),(2,0x1ab6),(125,0x1010101010101017401010101010101010101010100010001007401010101010101010101010100015301001ab60ff59710a60ff59710a6001ab6001ab6001ab60ea798000000000001010101010101010001000100010101000101010101010101540154010000010000010101010101010153015301000101010000),(1,0x74),(1,0x54),(1,0x74),(57,0x1010101010101015402b5740101010101010101010101010001530100020002021bf6020c960054020c96000016d5000cc50016d55402b500),(78,0x1010101010101015454540c96020002000202020002020200001db6000000540ce497540ce4975454541db6545400000016d50016d500545402b55402b50054000054540000000cc50002b50000),(104,0x10101010101010101010101010101010101010100000000000cc5010101010101010101010101000100010001010101010101010101010100015301005454005400540000000000000002b55402b50002b5010101010101010100010001000cc50102b50002b500),(99,0x101010101010101540101010101010101010101010000000000540101010101010101010101010000530000021d8502000202020002020216d60000000000010153010101010100000000000101010054010100010101010153005300000101010000)]
private def k102_15_0 : BK tb102 15 0 b102_15 := ⟨by decide +kernel⟩
private def k102_15_1 : BK tb102 15 1 b102_15 := ⟨by decide +kernel⟩
private def k102_15_2 : BK tb102 15 2 b102_15 := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def k102_15_3 : BK tb102 15 3 b102_15 := ⟨by decide +kernel⟩
private def k102_15_4 : BK tb102 15 4 b102_15 := ⟨by decide +kernel⟩
private def k102_15_5 : BK tb102 15 5 b102_15 := ⟨by decide +kernel⟩
private def k102_15_6 : BK tb102 15 6 b102_15 := ⟨by decide +kernel⟩
private def k102_15_8 : BK tb102 15 8 b102_15 := ⟨by decide +kernel⟩
private def k102_15_12 : BK tb102 15 12 b102_15 := ⟨by decide +kernel⟩
private def k102_15_13 : BK tb102 15 13 b102_15 := ⟨by decide +kernel⟩
private def k102_15_14 : BK tb102 15 14 b102_15 := ⟨by decide +kernel⟩
private def k102_15_15 : BK tb102 15 15 b102_15 := ⟨by decide +kernel⟩
private def ok102_15 : PLift (∀ j : Fin 16, checkBranchKid tb102 15 j.1 (b102_15.getD j.1 (0,0)) = true) :=
  ⟨fun j => by fin_cases j; exacts [k102_15_0.1, k102_15_1.1, k102_15_2.1, k102_15_3.1, k102_15_4.1, k102_15_5.1, k102_15_6.1, by decide +kernel, k102_15_8.1, by decide +kernel, by decide +kernel, by decide +kernel, k102_15_12.1, k102_15_13.1, k102_15_14.1, k102_15_15.1]⟩
theorem partitioned102 : TreeBound (n := 4) 107 tb102 := by
  refine bound_of_children (tb := tb102) (k := (2, 1)) (by decide +kernel) fun i => ?_
  fin_cases i
  exacts [bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 0 (0,0,0)).1 (lv102.getD 0 (0,0,0)).2 = true), bound_of_branch (by decide) ok102_1.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 1 (0,0,0)).1 (lv102.getD 1 (0,0,0)).2 = true), bound_of_branch (by decide) ok102_3.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 2 (0,0,0)).1 (lv102.getD 2 (0,0,0)).2 = true), bound_of_branch (by decide) ok102_5.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 3 (0,0,0)).1 (lv102.getD 3 (0,0,0)).2 = true), bound_of_branch (by decide) ok102_7.1, bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 4 (0,0,0)).1 (lv102.getD 4 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 5 (0,0,0)).1 (lv102.getD 5 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 6 (0,0,0)).1 (lv102.getD 6 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) (by decide +kernel : checkRootLeaf tb102 (lv102.getD 7 (0,0,0)).1 (lv102.getD 7 (0,0,0)).2 = true), bound_of_rootLeaf (by decide) l102_8.1, bound_of_branch (by decide) ok102_13.1, bound_of_branch (by decide) ok102_14.1, bound_of_branch (by decide) ok102_15.1]

open Turing Turing.BusyBeaver in
private theorem matches_three (M : Machine (Fin 2) (Fin 4)) (q : Fin 4)
    (h0 : M 0 0 = some (some 1, Stmt.write 1 .right))
    (h1 : M 1 0 = some (some 2, Stmt.write 1 .right))
    (h2 : M 2 0 = some (some q, Stmt.write 0 .left)) :
    Matches M [((0,0), ⟨1,1,false⟩),((1,0), ⟨2,1,false⟩),((2,0), ⟨q,0,true⟩)] := by
  intro k m h
  simp only [Program.get] at h
  split at h
  · subst k; cases Option.some.inj h; simp [ongoing, h0]
  · split at h
    · subst k; cases Option.some.inj h; simp [ongoing, h1]
    · split at h
      · subst k; cases Option.some.inj h; simp [ongoing, h2]
      · contradiction

open Turing Turing.BusyBeaver in
theorem one_zero_middle_machine (M : Machine (Fin 2) (Fin 4)) (q : Fin 4)
    (hq : q = 1 ∨ q = 2)
    (h0 : M 0 0 = some (some 1, Stmt.write 1 .right))
    (h1 : M 1 0 = some (some 2, Stmt.write 1 .right))
    (h2 : M 2 0 = some (some q, Stmt.write 0 .left))
    (halts : M.IsHalting) : M.HaltsAfter (Machine.init []) 107 := by
  rcases hq with rfl | rfl
  · rcases partitioned101 M (matches_three M 1 h0 h1 h2) with h | h
    · exact h
    · exact (h halts).elim
  · rcases partitioned102 M (matches_three M 2 h0 h1 h2) with h | h
    · exact h
    · exact (h halts).elim

end BeaverBound

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := BeaverBound.one_zero_middle_machine
