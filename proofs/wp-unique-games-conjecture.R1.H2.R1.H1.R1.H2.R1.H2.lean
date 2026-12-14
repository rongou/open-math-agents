import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @dzako

/- Proof of wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2
(polynomial-time gap amplification from binary-translation multigraph Unique Games
with soundness 99/100 to simple-graph Unique Games with soundness ε and completeness 1 - δ,
via four-edge subdivision, Dinur-Steurer analytic parallel repetition, and word-stream FinTM2 compilation).
Includes code adapted from OpenAI/math commit 3344da59991ed94f9ba711217b29c1d760badfa6
(The Unique Games Theorem), used under the Apache License 2.0. -/

-- Compact
section
namespace Compact
open Turing
variable {K : Type} [DecidableEq K]
abbrev Store (K : Type) := K → List Bool
inductive Cmd (K : Type) where
 | push (k : K) (b : Bool)
 | pop (k : K)
 | seq (p q : Cmd K)
 | test (k : K) (f : Option Bool → Bool) (p q : Cmd K)
 | loop (k : K) (f : Option Bool → Bool) (p : Cmd K)
namespace Cmd
inductive Run : Cmd K → Store K → Store K → Nat → Type where
 | push : Run (.push k b) s (Function.update s k (b :: s k)) 1
 | pop : Run (.pop k) s (Function.update s k (s k).tail) 1
 | seq : Run p s t n → Run q t u m → Run (.seq p q) s u (m+n)
 | yes : f (s k).head? = true → Run p s t n → Run (.test k f p q) s t (n+1)
 | no : f (s k).head? = false → Run q s t n → Run (.test k f p q) s t (n+1)
 | stop : f (s k).head? = false → Run (.loop k f p) s s 1
 | more : f (s k).head? = true → Run p s t n → Run (.loop k f p) t u m → Run (.loop k f p) s u (m+n+1)

def Lab : Cmd K → Type
 | .push .. | .pop .. => Unit
 | .seq p q => Lab p ⊕ Lab q
 | .test _ _ p q => Option (Lab p ⊕ Lab q)
 | .loop _ _ p => Option (Lab p)
noncomputable instance fintypeLab (p : Cmd K) : Fintype p.Lab := by
 induction p <;> dsimp [Lab] <;> infer_instance

def entry : (p : Cmd K) → p.Lab
 | .push .. | .pop .. => ()
 | .seq p _ => .inl p.entry
 | .test .. | .loop .. => none
abbrev St (L : Type) := TM2.Stmt (fun _ : K => Bool) L Bool
private def jump {L : Type} : Option L → St (K := K) L
 | none => .halt
 | some l => .goto (fun _ => l)
private def condAt {L : Type} (k : K) (f : Option Bool → Bool) (yes no : Option L) : St (K := K) L :=
 .peek k (fun _ b => f b) (.branch id (.load (fun _ => false) (jump yes)) (.load (fun _ => false) (jump no)))

def code {L : Type} : (p : Cmd K) → (p.Lab → L) → Option L → p.Lab → St (K := K) L
 | .push k b, _, out, _ => .push k (fun _ => b) (jump out)
 | .pop k, _, out, _ => .pop k (fun s _ => s) (jump out)
 | .seq p q, e, out, .inl i => code p (e ∘ Sum.inl) (some (e (.inr q.entry))) i
 | .seq _ q, e, out, .inr i => code q (e ∘ Sum.inr) out i
 | .test k f p q, e, _, none => condAt k f (some (e (some (.inl p.entry)))) (some (e (some (.inr q.entry))))
 | .test _ _ p _, e, out, some (.inl i) => code p (fun i => e (some (.inl i))) out i
 | .test _ _ _ q, e, out, some (.inr i) => code q (fun i => e (some (.inr i))) out i
 | .loop k f p, e, out, none => condAt k f (some (e (some p.entry))) out
 | .loop _ _ p, e, _, some i => code p (fun i => e (some i)) (some (e none)) i

private theorem jump_step {L : Type} (o : Option L) (s : Store K) : TM2.stepAux (jump o) false s = ⟨o,false,s⟩ := by cases o <;> rfl
private theorem cond_step {L : Type} (a b : Option L) (s : Store K) (k : K) (f : Option Bool → Bool) :
 TM2.stepAux (condAt k f a b) false s = ⟨if f (s k).head? then a else b,false,s⟩ := by
 cases h : f (s k).head? <;> simp [condAt,TM2.stepAux,h,jump_step]
private def once {L : Type} (M : L → St (K := K) L) {a b : TM2.Cfg (fun _ : K => Bool) L Bool} (h : TM2.step M a = some b) : StateTransition.EvalsToInTime (TM2.step M) a (some b) 1 := ⟨⟨1,h⟩,le_rfl⟩

private abbrev Cfg (K L : Type) := TM2.Cfg (fun _ : K => Bool) L Bool
private def cf {L : Type} (l : Option L) (s : Store K) : Cfg K L := ⟨l,false,s⟩
noncomputable def Run.sound {p : Cmd K} {s t : Store K} {n : Nat} (r : Run p s t n) {L : Type} (M : L → St (K := K) L) (e : p.Lab → L) (o : Option L) (h : ∀ i, M (e i) = p.code e o i) : StateTransition.EvalsToInTime (TM2.step M) (cf (some (e p.entry)) s) (some (cf o t)) n := by
 induction r generalizing o with
 | push | pop => apply once; simp only [cf,TM2.step,h,code,TM2.stepAux,jump_step]
 | seq _ _ ih jh => exact StateTransition.EvalsToInTime.trans _ _ _ _ _ _ (ih (e ∘ Sum.inl) _ (fun i => h (.inl i))) (jh (e ∘ Sum.inr) o (fun i => h (.inr i)))
 | yes hit _ ih =>
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (ih (fun i => e (some (.inl i))) o (fun i => h (some (.inl i))))
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | no hit _ ih =>
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (ih (fun i => e (some (.inr i))) o (fun i => h (some (.inr i))))
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | stop hit => apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | more hit _ _ ih jh =>
   have body := ih (fun i => e (some i)) (some (e none)) (fun i => h (some i))
   have rest := jh e o h
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ body rest)
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]

noncomputable def machine [Fintype K] (p : Cmd K) (i o : K) : FinTM2 where
 K := K
 k₀ := i
 k₁ := o
 Γ := fun _ => Bool
 Λ := p.Lab
 main := p.entry
 σ := Bool
 initialState := false
 m := p.code id none

def singleStack (k : K) (xs : List Bool) : Store K := fun j => if j = k then xs else []
noncomputable def realizes [Fintype K] (p : Cmd K) (i o : K) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B) (time : Polynomial Nat)
 (runs : ∀ a, Σ n, Run p (singleStack i (ea a)) (singleStack o (eb (f a))) n ×' (n ≤ time.eval (ea a).length)) : TM2ComputableInPolyTime ea eb f where
 tm := machine p i o
 inputAlphabet := Equiv.refl _
 outputAlphabet := Equiv.refl _
 time := time
 outputsFun a := by
   obtain ⟨n,r,hn⟩ := runs a
   have ex := r.sound (p.code id none) id none (fun _ => rfl)
   have start : initList (machine p i o) (ea a) = cf (some p.entry) (singleStack i (ea a)) := by
     rfl
   have done : haltList (machine p i o) (eb (f a)) = cf (none : Option p.Lab) (singleStack o (eb (f a))) := by
     rfl
   change StateTransition.EvalsToInTime _ (initList (machine p i o) ((ea a).map id)) (some (haltList (machine p i o) ((eb (f a)).map id))) _
   erw [show ((ea a).map (id : Bool → Bool)) = ea a from List.map_id _, show ((eb (f a)).map (id : Bool → Bool)) = eb (f a) from List.map_id _,start,done]
   exact ⟨ex.toEvalsTo,ex.steps_le_m.trans hn⟩
end Cmd
end Compact
end

-- Countdown
section
namespace Compact.Reg
open Compact.Cmd
variable {J S : Type} [DecidableEq J]
-- Loop counter is snapshotted before entry; the body preserves this counter.
-- 'repr n s' includes all live outer counters and the caller's frame.
noncomputable def countdown (k : J) (body : Cmd J) (step : S → S) (work : S → Nat)
 (repr : Nat → S → Store J) (C : Nat) (hC : 2 ≤ C)
 (count : ∀ n s, repr n s k = List.replicate n true)
 (frame : ∀ n s, Function.update (repr (n+1) s) k (List.replicate n true) = repr n s)
 (iter : ∀ n s, Σ m, Run body (repr n s) (repr n (step s)) m ×' (work s*C+m+2 ≤ work (step s)*C))
 (n : Nat) (s : S) : Σ m, Run (.loop k Option.isSome (.seq (.pop k) body)) (repr n s) (repr 0 (step^[n] s)) m ×' (work s*C+m ≤ work (step^[n] s)*C+1) := by
 induction n generalizing s with
 | zero => exact ⟨1,Run.stop (by simp [count]),by simp⟩
 | succ n ih =>
   have pop : Run (.pop k) (repr (n+1) s) (repr n s) 1 := by
     have h := Run.pop (k := k) (s := repr (n+1) s)
     simpa [count,List.replicate_succ,frame] using h
   obtain ⟨a,ra,ha⟩ := iter n s
   obtain ⟨b,rb,hb⟩ := ih (step s)
   refine ⟨_,Run.more (by simp [count,List.replicate_succ]) (Run.seq pop ra) rb,?_⟩
   rw [Function.iterate_succ_apply]; omega
end Compact.Reg
end

-- Registers
section
namespace Compact.Reg
inductive P (K : Type) where
 | zero (r : K) | inc (r : K) | dec (r : K) | len (r : K) | read (dst idx : K) | emit (r : K)
 | seq (a b : P K) | branch (r : K) (yes no : P K) | repeatN (r : K) (body : P K)
structure S (K : Type) where
 reg : K → Nat
 words : List Nat
 work : Nat
namespace S
def init : S K := ⟨fun _ => 0, [], 0⟩
def tick (s : S K) (n : Nat) : S K := {s with work := s.work+n}
def put [DecidableEq K] (s : S K) (r : K) (v cost : Nat) : S K := ⟨Function.update s.reg r v,s.words,s.work+cost⟩
end S
variable {K : Type} [DecidableEq K]
def P.exec (x : List Bool) : P K → S K → S K
 | .zero r,s => s.put r 0 (1+s.reg r)
 | .inc r,s => s.put r (s.reg r+1) 1
 | .dec r,s => s.put r (s.reg r-1) 1
 | .len r,s => s.put r x.length (1+s.reg r+x.length)
 | .read d i,s => s.put d (if x[s.reg i]?.getD false then 1 else 0) (1+s.reg d+s.reg i+x.length)
 | .emit r,s => ⟨s.reg,s.words++[s.reg r],s.work+(1+s.reg r)⟩
 | .seq a b,s => b.exec x (a.exec x s)
 | .branch r a b,s => if s.reg r ≠ 0 then a.exec x (s.tick 1) else b.exec x (s.tick 1)
 | .repeatN r b,s => (fun t => (b.exec x t).tick 1)^[s.reg r] (s.tick (1+s.reg r))
end Compact.Reg
end

-- RegCompiler
section
namespace Compact.Reg
open Cmd
variable {K J : Type} [DecidableEq K] [DecidableEq J]
-- The counter bank holds snapshots of outer loops. A program at level d
-- may use slots < d, provided those slots are initially empty.
abbrev Bank (N : Nat) := Fin N → Nat
structure Layout (K J : Type) [DecidableEq K] [DecidableEq J] (N : Nat) where
 C : Nat
 scale : 2 ≤ C
 reg : K → J
 slot : Fin N → J
 repr : List Bool → Bank N → S K → Store J
 headR : ∀ x f s k, repr x f s (reg k) = List.replicate (s.reg k) true
 headL : ∀ x f s i, repr x f s (slot i) = List.replicate (f i) true
 updateL : ∀ x f s i n, Function.update (repr x f s) (slot i) (List.replicate n true) = repr x (Function.update f i n) s
 tick : ∀ x f s n, repr x f (s.tick n) = repr x f s
 snapshot : Fin N → K → Cmd J
 snapRun : ∀ x f s i k, f i = 0 → Σ n, Run (snapshot i k) (repr x f s) (repr x (Function.update f i (s.reg k)) s) n ×' (n+1 ≤ (1+s.reg k)*C)
structure Sim {N : Nat} (L : Layout K J N) (d : Nat) (p : P K) where
 code : Cmd J
 sound : ∀ x f s, (∀ i : Fin N, i.val < d → f i = 0) → Σ n, Run code (L.repr x f s) (L.repr x f (p.exec x s)) n ×' (s.work*L.C+n ≤ (p.exec x s).work*L.C)
namespace Sim
variable {N d : Nat} {L : Layout K J N} {a b : P K}
def seq (A : Sim L d a) (B : Sim L d b) : Sim L d (.seq a b) where
 code := .seq A.code B.code
 sound x f s h := by
   obtain ⟨n,r,u⟩ := A.sound x f s h
   obtain ⟨m,t,v⟩ := B.sound x f _ h
   exact ⟨_,Run.seq r t,by change _ ≤ (b.exec x (a.exec x s)).work*L.C; omega⟩
def branch (k : K) (A : Sim L d a) (B : Sim L d b) : Sim L d (.branch k a b) where
 code := .test (L.reg k) Option.isSome A.code B.code
 sound x f s h := by
   have C := L.scale
   by_cases hk : s.reg k = 0
   · obtain ⟨m,t,v⟩ := B.sound x f (s.tick 1) h
     rw [L.tick] at t
     simp only [P.exec,hk,ne_eq,not_true_eq_false,if_false]
     exact ⟨_,Run.no (by simp [L.headR,hk]) t,by change (s.work+1)*L.C+m ≤ _ at v; rw [Nat.add_mul,one_mul] at v; omega⟩
   · obtain ⟨m,t,v⟩ := A.sound x f (s.tick 1) h
     rw [L.tick] at t
     simp only [P.exec,hk,ne_eq,not_false_eq_true,if_true]
     exact ⟨_,Run.yes (by obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp [L.headR,hz,List.replicate_succ]) t,by change (s.work+1)*L.C+m ≤ _ at v; rw [Nat.add_mul,one_mul] at v; omega⟩
noncomputable def repeatN (k : K) (hd : d < N) (B : Sim L d b) : Sim L (d+1) (.repeatN k b) where
 code := .seq (L.snapshot ⟨d,hd⟩ k) (.loop (L.slot ⟨d,hd⟩) Option.isSome (.seq (.pop (L.slot ⟨d,hd⟩)) B.code))
 sound x f s h := by
   let i : Fin N := ⟨d,hd⟩
   let R := fun n t => L.repr x (Function.update f i n) t
   let step := fun t => (b.exec x t).tick 1
   have hi : f i = 0 := h i (by simp [i])
   have upd0 : Function.update f i 0 = f := by rw [← hi,Function.update_eq_self]
   have iter n t : Σ m, Run B.code (R n t) (R n (step t)) m ×' (t.work*L.C+m+2 ≤ (step t).work*L.C) := by
     obtain ⟨m,r,v⟩ := B.sound x (Function.update f i n) t (by intro j hj; rw [Function.update_of_ne (show j ≠ i by intro e; subst j; exact (Nat.lt_irrefl d) hj)]; exact h j (by omega))
     have C := L.scale
     exact ⟨m,by simpa [R,step,L.tick] using r,by simp only [step,S.tick,Nat.add_mul,one_mul]; omega⟩
   let s' := s.tick (1+s.reg k)
   obtain ⟨m,r,hm⟩ := countdown (L.slot i) B.code step S.work R L.C L.scale (by simp [R,L.headL]) (by simp [R,L.updateL,Function.update_idem]) iter (s.reg k) s'
   obtain ⟨n,t,hn⟩ := L.snapRun x f s i k hi
   simp only [R,s',L.tick,upd0] at r
   refine ⟨_,Run.seq t r,?_⟩
   change _ ≤ (step^[s.reg k] s').work*L.C
   simp only [s',S.tick,Nat.add_mul] at hm hn ⊢
   omega
end Sim
structure Base {N : Nat} (L : Layout K J N) where
 zero : ∀ d k, Sim L d (.zero k)
 inc : ∀ d k, Sim L d (.inc k)
 dec : ∀ d k, Sim L d (.dec k)
 len : ∀ d k, Sim L d (.len k)
 read : ∀ d k i, Sim L d (.read k i)
 emit : ∀ d k, Sim L d (.emit k)
def P.depth : P K → Nat
 | .seq a b | .branch _ a b => max a.depth b.depth
 | .repeatN _ b => b.depth + 1
 | _ => 0
noncomputable def compile {N : Nat} {L : Layout K J N} (B : Base L) (p : P K) : ∀ d, p.depth ≤ d → d ≤ N → Sim L d p := by
 induction p with
 | zero k => exact fun d _ _ => B.zero d k
 | inc k => exact fun d _ _ => B.inc d k
 | dec k => exact fun d _ _ => B.dec d k
 | len k => exact fun d _ _ => B.len d k
 | read k i => exact fun d _ _ => B.read d k i
 | emit k => exact fun d _ _ => B.emit d k
 | seq a b A B => exact fun d h H => (A d ((le_max_left ..).trans h) H).seq (B d ((le_max_right ..).trans h) H)
 | branch k a b A B => exact fun d h H => Sim.branch k (A d ((le_max_left ..).trans h) H) (B d ((le_max_right ..).trans h) H)
 | repeatN k b B =>
   rintro (_|d) h H <;> simp only [P.depth] at h
   · omega
   · exact Sim.repeatN k (by omega) (B d (by omega) (by omega))
end Compact.Reg
end

-- OAI.Computability.BinPacking.Model
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

end BinPackingGames.Foundations.Complexity

namespace BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

open Turing

def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

namespace BinPackingGames.Foundations.Complexity.CookLevin

def pairBits (input : List Bool × List Bool) : List Bool :=
  encodeWord input.1.length ++ input.1 ++ input.2

structure NPVerifier where
  witnessBound : Polynomial Nat
  verify : (List Bool × List Bool) → Bool
  computation : Turing.TM2ComputableInPolyTime pairBits (fun bit => [bit]) verify
  finiteAlphabet : (k : computation.tm.K) → Fintype (computation.tm.Γ k)

def NPVerifier.Accepts (verifier : NPVerifier) (input : List Bool) : Prop :=
  ∃ witness : List Bool,
    witness.length ≤ verifier.witnessBound.eval input.length ∧
    verifier.verify (input, witness) = true

def InNP (language : List Bool → Prop) : Prop :=
  ∃ verifier : NPVerifier, ∀ input, language input ↔ verifier.Accepts input

end BinPackingGames.Foundations.Complexity.CookLevin

end
end OAI
end

-- OAI.Computability.BinPacking.Reductions.Target
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace BinPackingGames.Foundations.Target

structure Literal («variables» : Nat) where
  variableIndex : Fin «variables»
  positive : Bool
  deriving DecidableEq

def Literal.eval {n : Nat} (literal : Literal n) (assignment : Fin n → Bool) : Bool :=
  if literal.positive then assignment literal.variableIndex else !(assignment literal.variableIndex)

abbrev Clause («variables» : Nat) := Vector (Literal «variables») 3

def Clause.eval {n : Nat} (clause : Clause n) (assignment : Fin n → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

structure Formula where
  «variables» : Nat
  clauses : List (Clause «variables»)

def Formula.Satisfiable (formula : Formula) : Prop :=
  ∃ assignment : Fin formula.variables → Bool,
    ∀ clause ∈ formula.clauses, clause.eval assignment = true

end BinPackingGames.Foundations.Target
end OAI
end

-- OAI.Computability.BinPacking.Computation.Machine
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace BinPackingGames.Foundations.Complexity

section

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

open Target

def literalWords {n : Nat} (literal : Literal n) : List Nat :=
  [literal.variableIndex.val, if literal.positive then 1 else 0]

def clauseWords {n : Nat} (clause : Clause n) : List Nat :=
  literalWords clause[0] ++ literalWords clause[1] ++ literalWords clause[2]

def formulaWords (formula : Formula) : List Nat :=
  [formula.variables, formula.clauses.length] ++ formula.clauses.flatMap clauseWords

def formulaBits (formula : Formula) : List Bool := encodeWords (formulaWords formula)

end
end BinPackingGames.Foundations.Complexity
end OAI
end

-- Emit
section
namespace Compact.Emit
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K]
-- Move one bit selected by the source head, and advance the source stack.
def moveOne (i o : K) : Cmd K := .seq (.test i (· == some true) (.push o true) (.push o false)) (.pop i)
def reverseOnto (i o : K) : Cmd K := .loop i Option.isSome (moveOne i o)
private abbrev upd (s : Store K) (k : K) (xs : List Bool) := Function.update s k xs
noncomputable def moveRun {i o : K} (h : i ≠ o) (b : Bool) (xs : List Bool) (s : Store K) (hin : s i = b :: xs) :
 Run (moveOne i o) s (upd (upd s o (b :: s o)) i xs) 3 := by
 have a : Run (.test i (· == some true) (.push o true) (.push o false)) s (upd s o (b :: s o)) 2 := by
   cases b
   · exact Run.no (by simp [hin]) Run.push
   · exact Run.yes (by simp [hin]) Run.push
 have z := Run.seq a (Run.pop (k := i))
 simpa [moveOne,upd,Function.update_of_ne h,hin] using z

noncomputable def reverseRun {i o : K} (h : i ≠ o) (s : Store K) (xs ys : List Bool) :
 Run (reverseOnto i o) (upd (upd s o ys) i xs) (upd (upd s o (xs.reverse ++ ys)) i []) (4*xs.length+1) := by
 induction xs generalizing ys with
 | nil => exact Run.stop (by simp [upd])
 | cons b xs ih =>
   let t := upd (upd s o ys) i (b :: xs)
   have m := moveRun h b xs t (by simp [t,upd])
   have E : upd (upd t o (b :: t o)) i xs = upd (upd s o (b :: ys)) i xs := by
     funext j; by_cases a : j = i <;> by_cases c : j = o <;> simp_all [upd,t,Function.update]
   rw [E] at m
   have r := Run.more (k := i) (f := Option.isSome) (by simp [t,upd]) m (ih (b::ys))
   simpa [reverseOnto,t,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc] using r

-- Emit a unary word without consuming the counter that supplied its length.
def spread (i o w : K) : Cmd K := .loop i Option.isSome (.seq (.pop i) (.seq (.push o true) (.push w true)))
private def at3 (s : Store K) (i o w : K) (xs ys zs : List Bool) := upd (upd (upd s i xs) o ys) w zs
noncomputable def spreadRun {i o w : K} (hi : i ≠ o) (hw : i ≠ w) (ho : o ≠ w) (s : Store K) (xs ys zs : List Bool) :
 Run (spread i o w) (at3 s i o w xs ys zs) (at3 s i o w [] (List.replicate xs.length true ++ ys) (List.replicate xs.length true ++ zs)) (4*xs.length+1) := by
 induction xs generalizing ys zs with
 | nil => exact Run.stop (by simp [at3,upd,hi,hw])
 | cons b xs ih =>
   let t := at3 s i o w (b::xs) ys zs
   have m := Run.seq (Run.pop (s := t) (k := i)) (Run.seq (Run.push (k := o) (b := true)) (Run.push (k := w) (b := true)))
   have e : ∀ {n} {u : Store K}, Run (.seq (.pop i) (.seq (.push o true) (.push w true))) t u n → u = at3 s i o w xs (true::ys) (true::zs) := by
     intro n u r; cases r with | seq a d => cases a; cases d with | seq b c => cases b; cases c; funext j; by_cases H : j = i <;> by_cases J : j = o <;> by_cases T : j = w <;> simp_all [upd,at3,t,Function.update]
   have m' : Run (.seq (.pop i) (.seq (.push o true) (.push w true))) t (at3 s i o w xs (true::ys) (true::zs)) 3 := e m ▸ m
   have r := Run.more (k := i) (f := Option.isSome) (by simp [t,at3,upd,hi,hw]) m' (ih (true::ys) (true::zs))
   simpa [spread,t,Nat.mul_add,Nat.add_assoc,List.replicate_succ',List.append_assoc] using r

def word (i o w : K) : Cmd K := .seq (.push o false) (.seq (spread i o w) (reverseOnto w i))
noncomputable def wordRun {i o w : K} (hi : i ≠ o) (hw : i ≠ w) (ho : o ≠ w) (s : Store K) (n : Nat) (ys : List Bool) :
 Run (word i o w) (at3 s i o w (List.replicate n true) ys []) (at3 s i o w (List.replicate n true) (encodeWord n ++ ys) []) (8*n+3) := by
   let xs := List.replicate n true
   have swap (j : K) (a b c : List Bool) : at3 s i o w a b c j = (upd (upd (upd s o b) i a) w c) j := by
     by_cases I : j = i <;> by_cases O : j = o <;> by_cases W : j = w <;> simp_all [at3,upd,Function.update]
   have hpush : upd (at3 s i o w xs ys []) o (false :: at3 s i o w xs ys [] o) = at3 s i o w xs (false::ys) [] := by
     funext j; by_cases I : j = i <;> by_cases O : j = o <;> by_cases W : j = w <;> simp_all [at3,upd,Function.update]
   have a := Run.push (s := at3 s i o w xs ys []) (k := o) (b := false)
   change Run _ _ (upd _ _ _) _ at a; rw [hpush] at a
   have b := spreadRun hi hw ho s xs (false::ys) []
   let out := encodeWord n ++ ys
   have c := reverseRun hw.symm (upd s o out) xs []
   have ec (a c : List Bool) : upd (upd (upd s o out) i a) w c = at3 s i o w a out c := (funext (fun j => swap j a out c)).symm
   simp only [ec,List.reverse_replicate,List.append_nil,xs,List.length_replicate] at c
   simp only [xs,List.length_replicate,List.append_nil] at b
   have outEq : out = List.replicate n true ++ false :: ys := by simp [out,encodeWord,List.append_assoc]
   rw [outEq] at c
   have d := Run.seq a (Run.seq b c)
   convert d using 1 <;> simp [out,word,xs,encodeWord,List.append_assoc] <;> omega
end Compact.Emit
end

-- Cleanup
section
open Compact.Cmd
namespace Compact.Cleanup
variable {K : Type} [DecidableEq K]
theorem growth {s t : Store K} {p : Cmd K} {n : Nat} (r : Run p s t n) (i : K) : (t i).length ≤ (s i).length+n := by
 induction r with
 | push => simp [Function.update]; split <;> simp_all
 | pop => simp [Function.update]; split <;> simp_all <;> omega
 | seq _ _ a b => omega
 | stop _ => omega
 | yes _ _ h | no _ _ h => omega
 | more _ _ _ h g => omega

def clear (k : K) : Cmd K := .loop k Option.isSome (.pop k)
noncomputable def clearRun (k : K) (s : Store K) (xs : List Bool) : Run (clear k) (Function.update s k xs) (Function.update s k []) (2*xs.length+1) := by
 induction xs with
 | nil => exact Run.stop (by simp)
 | cons b xs ih =>
   have p := Run.pop (k := k) (s := Function.update s k (b::xs))
   simp only [Function.update_self,List.tail_cons,Function.update_idem] at p
   have r := Run.more (k := k) (f := Option.isSome) (by simp) p ih
   convert r using 1 <;> first | omega | rfl | (simp; omega)

def wipe (idle : K) : List K → Cmd K
 | [] => clear idle
 | i :: is => .seq (clear i) (wipe idle is)
noncomputable def wipeRun (idle : K) (ks : List K) (s : Store K) (B : Nat) (bound : ∀ i, (s i).length ≤ B) :
 Σ n, Run (wipe idle ks) s (fun i => if i ∈ idle::ks then [] else s i) n ×' (n ≤ (ks.length+1)*(2*B+1)) := by
 induction ks generalizing s with
 | nil =>
   have r := clearRun idle s (s idle)
   rw [Function.update_eq_self] at r
   exact ⟨2*(s idle).length+1,by change Run (clear idle) _ _ _; convert r using 1; funext j; by_cases h : j = idle <;> simp [Function.update,h],by simpa using Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound idle)) 1⟩
 | cons k ks ih =>
   have r := clearRun k s (s k); rw [Function.update_eq_self] at r
   obtain ⟨n,t,h⟩ := ih (Function.update s k []) (fun i => by by_cases H : i = k <;> simp_all [Function.update])
   refine ⟨n+(2*(s k).length+1),?_,?_⟩
   · change Run (.seq _ _) _ _ _; convert Run.seq r t using 1
     funext j; by_cases A : j = idle <;> by_cases B : j = k <;> by_cases C : j ∈ ks <;> simp_all [Function.update]
   · change _ ≤ ((ks.length+1)+1)*(2*B+1); rw [Nat.succ_mul (ks.length+1) (2*B+1)]; exact Nat.add_le_add h (by have := bound k; omega)
noncomputable def others [Fintype K] (a : K) : List K := (Finset.univ.erase a).toList
@[simp] theorem mem_others [Fintype K] {i a : K} : i ∈ others a ↔ i ≠ a := by simp [others]
noncomputable def finish [Fintype K] (p : Cmd K) (a o : K) : Cmd K := .seq p (.seq (wipe o (others a)) (Emit.reverseOnto a o))
noncomputable def finishRun [Fintype K] {p : Cmd K} {i a o : K} (ha : a ≠ o) {x y : List Bool} {s : Store K} {n : Nat}
 (r : Run p (singleStack i x) s n) (out : s a = y.reverse) :
 Σ m, Run (finish p a o) (singleStack i x) (singleStack o y) m ×' (m ≤ n+((others a).length+1)*(2*(x.length+n)+1)+(4*(x.length+n)+1)) := by
 have bound j : (s j).length ≤ x.length+n := (growth r j).trans (by by_cases h : j = i <;> simp [singleStack,h])
 obtain ⟨b,w,hb⟩ := wipeRun o (others a) s _ bound
 let nils : Store K := fun _ => []
 have rev := Emit.reverseRun ha nils y.reverse []
 have start : (fun j => if j ∈ o :: others a then [] else s j) = Function.update (Function.update nils o []) a y.reverse := by
   funext j; by_cases H : j = a <;> by_cases G : j = o <;> simp_all [Function.update,nils]
 have done : Function.update (Function.update nils o y) a [] = singleStack o y := by
   funext j; by_cases H : j = a <;> by_cases G : j = o <;> simp_all [singleStack,Function.update,nils]
 rw [start] at w
 simp only [List.reverse_reverse,List.append_nil,done,List.length_reverse] at rev
 have hlen := bound a; rw [out,List.length_reverse] at hlen
 exact ⟨_,Run.seq r (Run.seq w rev),by omega⟩
end Compact.Cleanup
end

-- Prim
section
namespace Compact.Prim
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {J : Type} [DecidableEq J]
private abbrev U (s : Store J) (k : J) (v : List Bool) := Function.update s k v
def clear (d : J) : Cmd J := .loop d Option.isSome (.pop d)
noncomputable def clearRun (d : J) (s : Store J) : Run (clear d) s (U s d []) (2*(s d).length+1) := by
 suffices H : ∀ xs : List Bool, Run (clear d) (U s d xs) (U s d []) (2*xs.length+1) by simpa using H (s d)
 intro xs; induction xs with
 | nil => exact Run.stop (by simp [U])
 | cons b xs ih =>
   have p := Run.pop (s := U s d (b::xs)) (k := d)
   simp [U] at p
   have r := Run.more (k:=d) (f:=Option.isSome) (by simp) p ih
   convert r using 1 <;> rfl

def splitBit (f : Bool → Bool) (w i d : J) : Cmd J := .test w (· == some true)
 (.seq (.push i true) (.seq (.push d (f true)) (.pop w)))
 (.seq (.push i false) (.seq (.push d (f false)) (.pop w)))
def splitBack (f : Bool → Bool) (w i d : J) : Cmd J := .loop w Option.isSome (splitBit f w i d)
private abbrev A (s : Store J) (w i d : J) (xs ys zs : List Bool) := U (U (U s d zs) i ys) w xs
private noncomputable def splitRun (f : Bool → Bool) {w i d : J} (wi : w ≠ i) (wd : w ≠ d) (id' : i ≠ d) (s : Store J) (xs ys zs : List Bool) :
 Run (splitBack f w i d) (A s w i d xs ys zs) (A s w i d [] (xs.reverse ++ ys) (xs.reverse.map f ++ zs)) (5*xs.length+1) := by
 induction xs generalizing ys zs with
 | nil => exact Run.stop (by simp [A,U])
 | cons b xs ih =>
   let t := A s w i d (b::xs) ys zs
   have p := Run.seq (Run.push (s:=t) (k:=i) (b:=b)) (Run.seq (Run.push (k:=d) (b:=f b)) (Run.pop (k:=w)))
   have E : Function.update (Function.update (Function.update t i (b::t i)) d (f b :: (Function.update t i (b::t i)) d)) w (((Function.update (Function.update t i (b::t i)) d (f b :: (Function.update t i (b::t i)) d)) w).tail) = A s w i d xs (b::ys) (f b::zs) := by
     dsimp [t,A,U]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   rw [E] at p
   have q : Run (splitBit f w i d) t (A s w i d xs (b::ys) (f b::zs)) 4 := by
     cases b
     · exact Run.no (by simp [t,A,U]) p
     · exact Run.yes (by simp [t,A,U]) p
   have r := Run.more (k:=w) (f:=Option.isSome) (by simp [t,A,U]) q (ih (b::ys) (f b::zs))
   convert r using 1 <;> first | rfl | simp [List.reverse_cons,List.append_assoc]

def clone (f : Bool → Bool) (d i w : J) : Cmd J := .seq (clear d) (.seq (Emit.reverseOnto i w) (splitBack f w i d))
noncomputable def cloneRun (f : Bool → Bool) {d i w : J} (di : d ≠ i) (dw : d ≠ w) (iw : i ≠ w) (s : Store J) (empty : s w = []) :
 Run (clone f d i w) s (U s d ((s i).map f)) (2*(s d).length+9*(s i).length+3) := by
 have a := clearRun d s
 have b := Emit.reverseRun iw (U s d []) (s i) []
 have c := splitRun f iw.symm dw.symm di.symm s (s i).reverse [] []
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b c
 convert Run.seq a (Run.seq (p:=Emit.reverseOnto i w) (q:=splitBack f w i d) (s:=U s d []) (t:=A s w i d (s i).reverse [] []) (by convert b using 1 <;> (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))) c) using 1
 · rfl
 · (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 · omega

def len (d i w : J) := clone (fun _ => true) d i w
abbrev copyLen (d src w : J) := len d src w
noncomputable def lenRun {d i w : J} (di : d ≠ i) (dw : d ≠ w) (iw : i ≠ w) (s : Store J) (empty : s w = []) :
 Run (len d i w) s (U s d (List.replicate (s i).length true)) (2*(s d).length+9*(s i).length+3) := by
 simpa [len,List.map_const'] using cloneRun (fun _ => true) di dw iw s empty

def emit (r out w : J) : Cmd J := .seq (Emit.reverseOnto r w) (.seq (splitBack (fun _ => true) w r out) (.push out false))
noncomputable def emitRun {r out w : J} (ro : r ≠ out) (rw' : r ≠ w) (ow : out ≠ w) (s : Store J) (empty : s w = []) :
 Run (emit r out w) s (U s out ((encodeWord (s r).length).reverse ++ s out)) (9*(s r).length+3) := by
 have a := Emit.reverseRun rw' s (s r) []
 have b := splitRun (fun _ => true) rw'.symm ow.symm ro s (s r).reverse [] (s out)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.map_const'] at a b
 let t := A s w r out [] (s r) (List.replicate (s r).length true ++ s out)
 have p := Run.push (s:=t) (k:=out) (b:=false)
 have a' : Run (Emit.reverseOnto r w) s (A s w r out (s r).reverse [] (s out)) (4*(s r).length+1) := by convert a using 1 <;> (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 convert Run.seq a' (Run.seq b p) using 1
 · rfl
 · simp only [encodeWord,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]; dsimp [t,A]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 · omega

private def skipN (n x : J) : Cmd J := .loop n Option.isSome (.seq (.pop n) (.pop x))
private noncomputable def skipRun {n x : J} (nx : n ≠ x) (s : Store J) (ns xs : List Bool) :
 Run (skipN n x) (U (U s x xs) n ns) (U (U s x (xs.drop ns.length)) n []) (3*ns.length+1) := by
 induction ns generalizing xs with
 | nil => simpa [skipN] using (Run.stop (p:=Cmd.seq (.pop n) (.pop x)) (k:=n) (f:=Option.isSome) (s:=U (U s x xs) n []) (by simp [U]))
 | cons b ns ih =>
   let t := U (U s x xs) n (b::ns)
   have a := Run.seq (Run.pop (s:=t) (k:=n)) (Run.pop (k:=x))
   have a' : Run (.seq (.pop n) (.pop x)) t (U (U s x xs.tail) n ns) 2 := by convert a using 1; dsimp [t]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   have r := Run.more (k:=n) (f:=Option.isSome) (by simp [t,U]) a' (ih xs.tail)
   convert r using 1
   · rfl
   · cases xs <;> simp [List.drop_succ_cons]
   · simp; omega

def read (d idx input : J) (w : Fin 3 → J) : Cmd J :=
 .seq (len (w 0) idx (w 2)) (.seq (clone id (w 1) input (w 2)) (.seq (skipN (w 0) (w 1)) (.seq (clear d) (.seq (.test (w 1) (· == some true) (.push d true) (.pop d)) (clear (w 1))))))

private noncomputable def bitRun (x d : J) (s : Store J) (e : s d = []) :
 Run (.test x (· == some true) (.push d true) (.pop d)) s (U s d (List.replicate (if (s x).head?.getD false then 1 else 0) true)) 2 := by
 cases h : (s x).head? with
 | none => exact Run.no (by simp [h]) (by simpa [h,e,U] using (Run.pop (k:=d) (s:=s)))
 | some b => cases b with
   | false => exact Run.no (by simp [h]) (by simpa [h,e,U] using (Run.pop (k:=d) (s:=s)))
   | true => exact Run.yes (by simp [h]) (by simpa [h,e,U] using (Run.push (k:=d) (b:=true) (s:=s)))

noncomputable def readRun {d idx input : J} {w : Fin 3 → J} (inj : Function.Injective w)
 (hd : ∀ j, w j ≠ d) (hi : ∀ j, w j ≠ idx) (hx : ∀ j, w j ≠ input) (s : Store J) (empty : ∀ j, s (w j) = []) :
 Run (read d idx input w) s (U s d (List.replicate (if (s input)[(s idx).length]?.getD false then 1 else 0) true))
 (12*(s idx).length+9*(s input).length+2*(s d).length+2*((s input).length-(s idx).length)+11) := by
 have hn : w 0 ≠ w 1 := fun h => (by decide : (0:Fin 3) ≠ 1) (inj h)
 have hn2 : w 0 ≠ w 2 := fun h => (by decide : (0:Fin 3) ≠ 2) (inj h)
 have hx2 : w 1 ≠ w 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (inj h)
 let ns := List.replicate (s idx).length true
 let xs := s input
 let ys := xs.drop ns.length
 let result := List.replicate (if ys.head?.getD false then 1 else 0) true
 let t := U s (w 0) ns
 let u := U s (w 1) ys
 let v := U u d []
 have a := lenRun (hi 0) hn2 (hi 2).symm s (empty 2)
 have b := cloneRun id (hx 1) hx2 (hx 2).symm t (by simp [t,U,hn2.symm,empty])
 simp only [List.map_id] at b
 have c := skipRun hn s ns xs
 have c' : Run (skipN (w 0) (w 1)) (U t (w 1) (t input)) u (3*ns.length+1) := by
   convert c using 1
   · dsimp [xs,t]; have := hx 0; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   · dsimp [ys,u]; have := empty 0; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 have f := clearRun d u
 have g := bitRun (w 1) d v (by simp [v,U])
 have gv : v (w 1) = ys := by simp [v,u,U,hd 1]
 rw [gv] at g
 have z := clearRun (w 1) (U v d result)
 have allr := Run.seq a (Run.seq b (Run.seq c' (Run.seq f (Run.seq g z))))
 have res : result = List.replicate (if (s input)[(s idx).length]?.getD false then 1 else 0) true := by simp [result,ys,xs,ns]
 have finalE : U (U v d result) (w 1) [] = U s d result := by dsimp only [v,u]; have := hd 1; have := empty 1; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 change Run _ _ (U (U v d result) (w 1) []) _ at allr
 rw [finalE,res] at allr
 convert allr using 1
 · rfl
 · simp [t,u,v,U,hn.symm,(hd 1).symm,hd 1,(hx 0).symm,empty,ys,xs,ns]; omega

noncomputable def copyLenRun {d src w : J} (ds : d ≠ src) (dw : d ≠ w) (sw : src ≠ w) (s : Store J) (empty : s w = []) :
 Run (copyLen d src w) s (U s d (List.replicate (s src).length true)) (2*(s d).length+9*(s src).length+3) := lenRun ds dw sw s empty

theorem readCost_le (d i x : Nat) : 12*i+9*x+2*d+2*(x-i)+11 ≤ 12*(1+d+i+x) := by omega

end Compact.Prim
end

-- Physical
section
namespace Compact.Reg.Phys
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] {N : Nat}
abbrev J (K : Type) (N : Nat) := K ⊕ Fin N ⊕ (Fin 3 ⊕ Fin 3)
abbrev reg (k : K) : J K N := .inl k
abbrev slot (i : Fin N) : J K N := .inr (.inl i)
abbrev io (i : Fin 3) : J K N := .inr (.inr (.inl i))
abbrev tmp (i : Fin 3) : J K N := .inr (.inr (.inr i))
def repr (x : List Bool) (f : Bank N) (s : S K) : Store (J K N)
 | .inl k => List.replicate (s.reg k) true
 | .inr (.inl i) => List.replicate (f i) true
 | .inr (.inr (.inl i)) => if i = 0 then x else if i = 1 then (encodeWords s.words).reverse else []
 | .inr (.inr (.inr _)) => []
@[simp] theorem setSlot (x f s) (i : Fin N) (n : Nat) : Function.update (repr (K:=K) x f s) (slot i) (List.replicate n true) = repr x (Function.update f i n) s := by
 funext j; rcases j with k|(l|(u|v)); swap; by_cases h : l=i <;> simp [Function.update,repr,h]; all_goals rfl
@[simp] theorem setReg (x) (f : Bank N) (s : S K) (k : K) (n c : Nat) : Function.update (repr x f s) (reg k) (List.replicate n true) = repr x f (s.put k n c) := by
 funext j; rcases j with k'|(l|z)
 · by_cases h : k'=k <;> simp [repr,S.put,Function.update,h]
 · rfl
 · cases z <;> rfl
theorem wordsAppend (ws : List Nat) (n : Nat) : encodeWords (ws++[n]) = encodeWords ws ++ encodeWord n := by
 induction ws <;> simp_all [encodeWords,List.append_assoc]
@[simp] theorem setOut (x f) (s : S K) (n c : Nat) : Function.update (repr (N:=N) x f s) (io 1) ((encodeWord n).reverse ++ (encodeWords s.words).reverse) = repr x f ⟨s.reg,s.words++[n],c⟩ := by
 funext j; rcases j with k|(l|(u|v))
 · rfl
 · rfl
 · fin_cases u <;> simp [Function.update,repr,wordsAppend,List.reverse_append]
 · rfl
noncomputable def layout (K : Type) [DecidableEq K] (N : Nat) : Layout K (J K N) N where
 C := 20
 scale := by decide
 reg := reg
 slot := slot
 repr := repr
 headR := by intros; rfl
 headL := by intros; rfl
 updateL := setSlot
 tick := by intros; rfl
 snapshot i k := Prim.len (slot i) (reg k) (tmp 0)
 snapRun x f s i k hi := by
   have r := Prim.lenRun (d:=slot i) (i:=reg k) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [show (repr x f s (reg k)).length = s.reg k by simp [repr],show (repr x f s (slot i)).length = 0 by simp [repr,hi],setSlot] at r
   exact ⟨_,r,by omega⟩
end Compact.Reg.Phys
end

-- Base
section
namespace Compact.Reg.Phys
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] {N : Nat}
private theorem rlen (x) (f : Bank N) (s : S K) (k : K) : (repr x f s (reg k)).length = s.reg k := List.length_replicate
private theorem ri (x) (f : Bank N) (s : S K) : repr x f s (io 0) = x := rfl
private theorem ro (x) (f : Bank N) (s : S K) : repr x f s (io 1) = (encodeWords s.words).reverse := rfl
noncomputable def base (K : Type) [DecidableEq K] (N : Nat) : Base (layout K N) where
 zero d k := ⟨Prim.clear (reg k),fun x f s _ => by
   have r := Prim.clearRun (reg k) (repr x f s)
   have e := setReg x f s k (0) (1+s.reg k)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   simp only [List.replicate_zero] at e
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 inc d k := ⟨.push (reg k) true,fun x f s _ => by
   have r := Run.push (s:=repr x f s) (k:=reg k) (b:=true)
   have e := setReg x f s k (s.reg k+1) (1)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [List.replicate_succ] at e
   change Run _ _ (Function.update _ _ (true :: List.replicate (s.reg k) true)) _ at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 dec d k := ⟨.pop (reg k),fun x f s _ => by
   have r := Run.pop (s:=repr x f s) (k:=reg k)
   have e := setReg x f s k (s.reg k-1) (1)
   change Run _ _ (Function.update _ _ _) _ at r
   have drop : (repr x f s (reg k)).tail = List.replicate (s.reg k-1) true := by simp [repr,List.tail_replicate]
   rw [drop] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 len d k := ⟨Prim.len (reg k) (io 0) (tmp 0),fun x f s _ => by
   have r := Prim.lenRun (d:=reg k) (i:=io 0) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   have e := setReg x f s k (x.length) (1+s.reg k+x.length)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 read d k j := ⟨Prim.read (reg k) (reg j) (io 0) tmp,fun x f s _ => by
   have r := Prim.readRun (d:=reg k) (idx:=reg j) (input:=io 0) (w:=tmp) (by intro a b h; simpa using h) (by simp) (by simp) (by simp) (repr x f s) (fun _ => rfl)
   have e := setReg x f s k (if x[s.reg j]?.getD false then 1 else 0) (1+s.reg k+s.reg j+x.length)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 emit d k := ⟨Prim.emit (reg k) (io 1) (tmp 0), fun x f s _ => by
   have r := Prim.emitRun (r:=reg k) (out:=io 1) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ro] at r
   rw [setOut x f s (s.reg k) (s.work+(1+s.reg k))] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
end Compact.Reg.Phys
end

-- Realize
section
namespace Compact.Reg
open Cmd Phys Polynomial Turing OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] [Fintype K]
noncomputable def realize (p : P K) (F : List Bool → A) (enc : A → List Bool) (T : Polynomial Nat)
 (words : ∀ x, encodeWords (p.exec x S.init).words = enc (F x))
 (cost : ∀ x, (p.exec x S.init).work ≤ T.eval x.length) : TM2ComputableInPolyTime id enc F := by
 let N := p.depth
 let B := compile (Phys.base K N) p N le_rfl le_rfl
 let i : J K N := io 0
 let a : J K N := io 1
 let o : J K N := io 2
 let q := Cleanup.finish B.code a o
 let z : Polynomial Nat := 20*T
 let v : Polynomial Nat := X+z
 let u : Polynomial Nat := z+C ((Cleanup.others a).length+1)*(2*v+1)+(4*v+1)
 apply Cmd.realizes q i o id enc F u
 intro x
 obtain ⟨n,r,hn⟩ := B.sound x (fun _ => 0) S.init (by simp)
 have start : Phys.repr x (fun _ : Fin N => 0) (S.init : S K) = singleStack i x := by
   funext j; rcases j with k|(l|(u|v))
   · rfl
   · rfl
   · fin_cases u <;> rfl
   · rfl
 change Run _ (Phys.repr x (fun _ : Fin N => 0) S.init) (Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init)) _ at r
 rw [start] at r
 have out : Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init) a = (enc (F x)).reverse := by change (encodeWords _).reverse = _; rw [words]
 obtain ⟨m,r',hm⟩ := Cleanup.finishRun (o:=o) (by simp [a,o] : a ≠ o) r out
 refine ⟨m,r',hm.trans ?_⟩
 have nle : n ≤ z.eval x.length := by
   change 0*20+n ≤ (p.exec x S.init).work*20 at hn
   simp [z]; have := cost x; omega
 simp only [u,eval_add,eval_mul,eval_C,eval_ofNat,eval_one,v,eval_X,id_eq]
 gcongr
end Compact.Reg
end

-- FiniteRegs
section
/- A fixed register term mentions only finitely many locations. -/
namespace Compact.Reg
namespace P
def top : P Nat → Nat
 | .zero r | .inc r | .dec r | .len r | .emit r => r
 | .read d i => max d i | .seq a b => max a.top b.top
 | .branch r a b => max r (max a.top b.top) | .repeatN r b => max r b.top

def trim (n : Nat) (p : P Nat) (h : p.top < n) : P (Fin n) := match p with
 | .zero r => .zero ⟨r,h⟩ | .inc r => .inc ⟨r,h⟩ | .dec r => .dec ⟨r,h⟩ | .len r => .len ⟨r,h⟩ | .emit r => .emit ⟨r,h⟩
 | .read d i => .read ⟨d,lt_of_le_of_lt (le_max_left ..) h⟩ ⟨i,lt_of_le_of_lt (le_max_right ..) h⟩
 | .seq a b => .seq (trim n a (lt_of_le_of_lt (le_max_left ..) h)) (trim n b (lt_of_le_of_lt (le_max_right ..) h))
 | .branch r a b => .branch ⟨r,lt_of_le_of_lt (le_max_left ..) h⟩ (trim n a (lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) h)) (trim n b (lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) h))
 | .repeatN r b => .repeatN ⟨r,lt_of_le_of_lt (le_max_left ..) h⟩ (trim n b (lt_of_le_of_lt (le_max_right ..) h))

def restrict (n : Nat) (s : S Nat) : S (Fin n) := ⟨fun j => s.reg j.val,s.words,s.work⟩
private theorem restrict_put {n} (s : S Nat) (r : Fin n) (v c) : (restrict n s).put r v c = restrict n (s.put r.val v c) := by
 unfold S.put restrict; congr 1; funext j; by_cases e : j = r
 · subst j; simp
 · simp [Function.update_of_ne e,Function.update_of_ne (show j.val ≠ r.val from fun h => e (Fin.ext h))]
private theorem restrict_tick (n s c) : (restrict n s).tick c = restrict n (s.tick c) := rfl

theorem trim_exec (p : P Nat) (x n h) (s : S Nat) : (trim n p h).exec x (restrict n s) = restrict n (p.exec x s) := by
 induction p generalizing s with
 | zero | inc | dec | len | read => apply restrict_put
 | emit => rfl
 | seq a b ia ib => simp only [trim,P.exec,ia,ib]
 | branch r a b ia ib => simp only [trim,P.exec,restrict_tick]; change (if s.reg r ≠ 0 then _ else _) = _; split <;> rename_i hh <;> simp_all
 | repeatN r b ib =>
   have aux (k : Nat) (t : S Nat) (hb : b.top < n) : (fun z => ((trim n b hb).exec x z).tick 1)^[k] (restrict n t) = restrict n ((fun z => (b.exec x z).tick 1)^[k] t) := by
     induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,ib,restrict_tick]
   simp only [trim,P.exec,restrict_tick]; apply aux
abbrev finite (p : P Nat) : P (Fin (p.top+1)) := trim _ p (Nat.lt_succ_self _)
theorem finite_exec (p : P Nat) (x) : p.finite.exec x S.init = restrict _ (p.exec x S.init) := trim_exec p x (p.top+1) (Nat.lt_succ_self _) S.init
end P
end Compact.Reg
end

-- WS
section
/- Word streams compiled to the Compact.Reg register machine.
Register macros adapted from the t_7d9f7135 release (OpenAI/openai math,
3344da59991ed94f9ba711217b29c1d760badfa6; see LICENSE.openai). -/
namespace Compact.WS
open Compact.Reg

theorem iterInc (x : List Bool) (r : Nat) (s : S Nat) (n : Nat) : (fun t => ((P.inc r).exec x t).tick 1)^[n] s = ⟨Function.update s.reg r (s.reg r+n),s.words,s.work+2*n⟩ := by
 induction n with
 | zero => simp [Function.update_eq_self]
 | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.mul_succ,Nat.add_assoc]

def acc (d r : Nat) : P Nat := .repeatN r (.inc d)
theorem acc_exec (d r : Nat) (x) (s : S Nat) : (acc d r).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 unfold acc; rw [P.exec,iterInc]; simp only [S.tick]; congr 1; omega

def copy (d r : Nat) : P Nat := .seq (.zero d) (acc d r)
theorem copy_exec (x) (s : S Nat) {d r} (h : r ≠ d) : (copy d r).exec x s = ⟨Function.update s.reg d (s.reg r),s.words,s.work+2+s.reg d+3*s.reg r⟩ := by
 simp [copy,P.exec,S.put,acc_exec,Function.update_of_ne h,Function.update_idem]; omega

def minus (d r : Nat) : P Nat := .repeatN r (.dec d)
theorem minus_exec (x) (s : S Nat) (d r : Nat) : (minus d r).exec x s = ⟨Function.update s.reg d (s.reg d - s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 have aux (t : S Nat) (n : Nat) : (fun u => ((P.dec d).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d-n),t.words,t.work+2*n⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.sub_sub,Nat.mul_succ,Nat.add_assoc]
 unfold minus; rw [P.exec,aux]; simp only [S.tick]; congr 1; omega

def madd (d a b : Nat) : P Nat := .repeatN a (acc d b)
theorem madd_exec (x) (s : S Nat) (d a b : Nat) (hb : b ≠ d) : (madd d a b).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg a*s.reg b),s.words,s.work+1+s.reg a+s.reg a*(2+3*s.reg b)⟩ := by
 have aux (t : S Nat) (n : Nat) : (fun u => ((acc d b).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d+n*t.reg b),t.words,t.work+n*(2+3*t.reg b)⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih,acc_exec]; simp [Function.update_of_ne hb,S.tick,Function.update_idem,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega
 unfold madd; rw [P.exec,aux]; simp [S.tick,Nat.add_assoc]

def bump (d : Nat) : Nat → P Nat
 | 0 => .zero d | n+1 => .seq (bump d n) (.inc d)
theorem bump_exec (x) (s : S Nat) (d n) : (bump d n).exec x s = ⟨Function.update s.reg d n,s.words,s.work+1+s.reg d+n⟩ := by
 induction n with
 | zero => simp [bump,P.exec,S.put,Nat.add_assoc]
 | succ n ih => simp [bump,P.exec,S.put,ih,Function.update_idem,Nat.add_assoc]

/-- A bounded loop, stated as an invariant over the actual iterates. -/
theorem loop (x : List Bool) (r : Nat) (b : P Nat) (s : S Nat) (I : Nat → S Nat → Prop)
 (h0 : I 0 (s.tick (1+s.reg r))) (hs : ∀ k z, k < s.reg r → I k z → I (k+1) ((b.exec x z).tick 1)) :
 I (s.reg r) ((P.repeatN r b).exec x s) := by
 have h : ∀ k ≤ s.reg r, I k ((fun t => (b.exec x t).tick 1)^[k] (s.tick (1+s.reg r))) := by
   intro k hk
   induction k with
   | zero => exact h0
   | succ k ih => rw [Function.iterate_succ_apply']; exact hs k _ (by omega) (ih (by omega))
 exact h _ le_rfl

inductive Op | add | sub | mul
def Op.eval : Op → Nat → Nat → Nat | .add => Nat.add | .sub => Nat.sub | .mul => Nat.mul
def Op.combine (op : Op) (d : Nat) : P Nat := match op with
 | .add => .seq (copy d (d+1)) (acc d (d+2))
 | .sub => .seq (copy d (d+1)) (minus d (d+2))
 | .mul => .seq (.zero d) (madd d (d+1) (d+2))
theorem combine_spec (op : Op) (d x) (s : S Nat) : let t := (op.combine d).exec x s
 t.reg = Function.update s.reg d (op.eval (s.reg (d+1)) (s.reg (d+2))) ∧ t.words = s.words := by
 cases op <;> simp [Op.combine,Op.eval,P.exec,copy_exec,acc_exec,minus_exec,madd_exec,Function.update_of_ne (show d+2 ≠ d by omega),Function.update_idem,S.put]

/-- Bounded arithmetic over the input bits; `sum n b` binds a new loop index. -/
inductive E : Type → Type 1 where
 | var (a : α) : E α
 | const (n : Nat) : E α
 | len : E α
 | read (i : E α) : E α
 | bin (op : Op) (a b : E α) : E α
 | cond (c y n : E α) : E α
 | sum (n : E α) (b : E (Option α)) : E α

namespace E
def val (x : List Bool) : (α → Nat) → E α → Nat
 | v, .var a => v a
 | _, .const n => n
 | _, .len => x.length
 | v, .read i => if x[val x v i]?.getD false then 1 else 0
 | v, .bin op a b => op.eval (val x v a) (val x v b)
 | v, .cond c a b => if val x v c ≠ 0 then val x v a else val x v b
 | v, .sum n b => ∑ j ∈ Finset.range (val x v n), val x (fun o => o.elim j v) b

def code : (α → Nat) → Nat → E α → P Nat
 | ref, d, .var a => copy d (ref a)
 | _, d, .const n => bump d n
 | _, d, .len => .len d
 | ref, d, .read i => .seq (code ref d i) (.read d d)
 | ref, d, .bin op a b => .seq (code ref (d+1) a) (.seq (code ref (d+2) b) (op.combine d))
 | ref, d, .cond c y n => .seq (code ref d c) (.branch d (code ref d y) (code ref d n))
 | ref, d, .sum n b => .seq (code ref (d+1) n) (.seq (.zero d) (.seq (.zero (d+2))
     (.repeatN (d+1) (.seq (code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))))))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (e : E α) (s t : S Nat) :=
 t.reg d = e.val x (s.reg ∘ ref) ∧ (∀ j < d, t.reg j = s.reg j) ∧ t.words = s.words

theorem envEq {ref : α → Nat} {s t : S Nat} {d : Nat} (hr : ∀ a, ref a < d) (hf : ∀ j < d, t.reg j = s.reg j) : t.reg ∘ ref = s.reg ∘ ref := funext fun a => hf _ (hr a)

theorem code_spec (e : E α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d e s ((code ref d e).exec x s) := by
 induction e generalizing d s with
 | var a => simp [At,code,copy_exec x s (Nat.ne_of_lt (hr a)),val,Function.comp_def]; intro j h; exact Function.update_of_ne (by omega) ..
 | const n => simp [At,code,bump_exec,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | len => simp [At,code,P.exec,S.put,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | read i ih =>
   obtain ⟨he,hf,hw⟩ := ih ref d hr s; simp [At,code,P.exec,S.put,val,he,hw]; intro j h; rw [Function.update_of_ne (by omega : j ≠ d),hf _ h]
 | bin op a b ia ib =>
   let t := (code ref (d+1) a).exec x s
   let u := (code ref (d+2) b).exec x t
   have ha := ia ref (d+1) (fun j => by have := hr j; omega) s
   have hb := ib ref (d+2) (fun j => by have := hr j; omega) t
   obtain ⟨h,w⟩ := combine_spec op d x u
   change At x ref d _ s ((op.combine d).exec x u)
   refine ⟨?_,?_,?_⟩
   · rw [h,Function.update_self,hb.2.1 (d+1) (by omega),ha.1,hb.1,envEq (d:=d+1) (fun j => by have := hr j; omega) ha.2.1]; rfl
   · intro j hj; rw [h,Function.update_of_ne (by omega : j ≠ d),hb.2.1 _ (by omega),ha.2.1 _ (by omega)]
   · rw [w,hb.2.2,ha.2.2]
 | cond c y n ic iy ineg =>
   let t := (code ref d c).exec x s
   obtain ⟨he,hf,hw⟩ : At x ref d c s t := ic ref d hr s
   have hy := iy ref d hr (t.tick 1); have hn := ineg ref d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   split <;> rename_i h
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hy.1 (And.intro (fun j hj => (hy.2.1 j hj).trans (hf j hj)) (hy.2.2.trans hw)))
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hn.1 (And.intro (fun j hj => (hn.2.1 j hj).trans (hf j hj)) (hn.2.2.trans hw)))
 | sum n b ihn ihb =>
   let t := (code ref (d+1) n).exec x s
   have hn : At x ref (d+1) n s t := ihn ref (d+1) (fun j => by have := hr j; omega) s
   let u := ((P.zero (d+2)).exec x ((P.zero d).exec x t))
   let ρ := fun o : Option _ => o.elim (d+2) ref
   have hρ (o) : ρ o < d+3 := by cases o <;> simp [ρ] <;> first | omega | (have := hr ‹_›; omega)
   let f := fun j => b.val x (fun o => o.elim j (s.reg ∘ ref))
   let I := fun k (z : S Nat) => z.reg d = ∑ j ∈ Finset.range k, f j ∧ z.reg (d+2) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ z.words = s.words
   have hu (j) (hj : j < d) : u.reg j = s.reg j := by
     simp [u,P.exec,S.put,Function.update_of_ne (by omega : j ≠ d+2),Function.update_of_ne (by omega : j ≠ d),hn.2.1 j (by omega)]
   have cnt : u.reg (d+1) = n.val x (s.reg ∘ ref) := by simp [u,P.exec,S.put,hn.1]
   have main := loop x (d+1) (.seq (code ρ (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) u I (by
       refine ⟨by simp [u,P.exec,S.put,S.tick],by simp [u,P.exec,S.put,S.tick],fun j hj => by simpa [S.tick] using hu j hj,by simp [u,P.exec,S.put,S.tick,hn.2.2]⟩)
     (by
       intro k z _ ⟨hz0,hz2,hzf,hzw⟩
       let v := (code ρ (d+3) b).exec x z
       have hb := ihb ρ (d+3) hρ z
       unfold At at hb
       have env : z.reg ∘ ρ = fun o => o.elim k (s.reg ∘ ref) := by
         funext o; cases o with
         | none => exact hz2
         | some a => exact hzf _ (hr a)
       rw [env] at hb
       simp only [P.exec,acc_exec,S.put,S.tick]
       refine ⟨?_,?_,?_,?_⟩
       · simp [Function.update_of_ne (by omega : d ≠ d+2),hb.2.1 d (by omega),hz0,hb.1,Finset.sum_range_succ,f,v]
       · simp [hb.2.1 (d+2) (by omega),hz2,Function.update_of_ne (by omega : d+2 ≠ d)]
       · intro j hj; simp [Function.update_of_ne (by omega : j ≠ d+2),Function.update_of_ne (by omega : j ≠ d),hb.2.1 j (by omega),hzf j hj]
       · simp [hb.2.2,hzw])
   rw [cnt] at main
   exact ⟨main.1,main.2.2.1,main.2.2.2⟩
end E

/-- Streams of words: ranges bind a new index, guards test nonzero values. -/
inductive W : Type → Type 1 where
 | nil : W α
 | word (e : E α) : W α
 | cat (a b : W α) : W α
 | range (n : E α) (b : W (Option α)) : W α
 | guard (c : E α) (y n : W α) : W α

namespace W
def eval (x : List Bool) : (α → Nat) → W α → List Nat
 | _, .nil => []
 | v, .word e => [e.val x v]
 | v, .cat a b => eval x v a ++ eval x v b
 | v, .range n b => (List.range (n.val x v)).flatMap fun j => eval x (fun o => o.elim j v) b
 | v, .guard c y n => if c.val x v ≠ 0 then eval x v y else eval x v n

def code : (α → Nat) → Nat → W α → P Nat
 | _, d, .nil => .zero d
 | ref, d, .word e => .seq (e.code ref d) (.emit d)
 | ref, d, .cat a b => .seq (code ref d a) (code ref d b)
 | ref, d, .range n b => .seq (n.code ref d) (.seq (.zero (d+1)) (.repeatN d (.seq (code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))))
 | ref, d, .guard c y n => .seq (c.code ref d) (.branch d (code ref d y) (code ref d n))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (w : W α) (s t : S Nat) :=
 t.words = s.words ++ w.eval x (s.reg ∘ ref) ∧ ∀ j < d, t.reg j = s.reg j

theorem code_spec (w : W α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d w s ((code ref d w).exec x s) := by
 induction w generalizing d s with
 | nil => simp [At,code,eval,P.exec,S.put]; intro j h; exact Function.update_of_ne (by omega) ..
 | word e =>
   have h := E.code_spec e x ref d hr s
   simp [At,code,eval,P.exec,h.2.2,h.1]; exact h.2.1
 | cat a b ia ib =>
   have ha := ia ref d hr s; have hb := ib ref d hr ((code ref d a).exec x s)
   unfold At at ha hb
   rw [E.envEq hr ha.2] at hb
   exact ⟨by simp [code,P.exec,eval,hb.1,ha.1],fun j hj => (hb.2 j hj).trans (ha.2 j hj)⟩
 | guard c y n iy ineg =>
   let t := (c.code ref d).exec x s
   obtain ⟨he,hf,hw⟩ := E.code_spec c x ref d hr s
   have hy := iy ref d hr (t.tick 1); have hn := ineg ref d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   have ev : (t.tick 1).reg ∘ ref = s.reg ∘ ref := E.envEq hr hf
   unfold At at hy hn
   rw [ev] at hy hn
   split <;> rename_i h <;> rw [he] at h
   · exact ⟨by rw [hy.1]; simp [eval,h,S.tick]; exact hw,fun j hj => (hy.2 j hj).trans (hf j hj)⟩
   · exact ⟨by rw [hn.1]; simp [eval,h,S.tick]; exact hw,fun j hj => (hn.2 j hj).trans (hf j hj)⟩
 | range n b ib =>
   let t := (n.code ref d).exec x s
   have hn : E.At x ref d n s t := E.code_spec n x ref d hr s
   let u := (P.zero (d+1)).exec x t
   let ρ := fun o : Option _ => o.elim (d+1) ref
   have hρ (o) : ρ o < d+2 := by cases o <;> simp [ρ] <;> first | omega | (have := hr ‹_›; omega)
   let f := fun j => b.eval x (fun o => o.elim j (s.reg ∘ ref))
   let I := fun k (z : S Nat) => z.words = s.words ++ (List.range k).flatMap f ∧ z.reg (d+1) = k ∧ ∀ j < d, z.reg j = s.reg j
   have hu (j) (hj : j < d) : u.reg j = s.reg j := by simp [u,P.exec,S.put,Function.update_of_ne (by omega : j ≠ d+1),hn.2.1 j hj]
   have cnt : u.reg d = n.val x (s.reg ∘ ref) := by simp [u,P.exec,S.put,hn.1]
   have main := loop x d (.seq (code ρ (d+2) b) (.inc (d+1))) u I
     ⟨by simp [u,P.exec,S.put,S.tick,hn.2.2],by simp [u,P.exec,S.put,S.tick],fun j hj => by simpa [S.tick] using hu j hj⟩
     (by
       intro k z _ ⟨hzw,hz1,hzf⟩
       have hb := ib ρ (d+2) hρ z
       unfold At at hb
       have env : z.reg ∘ ρ = fun o => o.elim k (s.reg ∘ ref) := by
         funext o; cases o with
         | none => exact hz1
         | some a => exact hzf _ (hr a)
       rw [env] at hb
       simp only [P.exec,S.put,S.tick]
       refine ⟨?_,?_,?_⟩
       · simp [hb.1,hzw,List.range_succ,f]
       · simp [hb.2 (d+1) (by omega),hz1]
       · intro j hj; simp [Function.update_of_ne (by omega : j ≠ d+1),hb.2 j (by omega),hzf j hj])
   rw [cnt] at main
   exact ⟨main.1,main.2.2⟩
end W
end Compact.WS
end

-- WSBound
section
/- Polynomial work bounds for word-stream programs. -/
namespace Compact.WS
open Compact.Reg Polynomial
abbrev Poly := Polynomial Nat
theorem mono (p : Poly) {i j : Nat} (h : i ≤ j) : p.eval i ≤ p.eval j := by
 induction p using Polynomial.induction_on' with
 | add _ _ ha hb => simpa using Nat.add_le_add ha hb
 | monomial n c => simp only [Polynomial.eval_monomial]; gcongr

/-- Two tiers: environment values stay below `a`, scratch below `m`. Values
written are bounded by `p a`; work grows by at most `p (a+m)`. -/
def ELim (e : E α) (p : Poly) : Prop := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a →
 (∀ j, s.reg (ref j) ≤ a) → (∀ j, s.reg j ≤ m) →
 e.val x (s.reg ∘ ref) ≤ p.eval a ∧ (∀ j, ((e.code ref d).exec x s).reg j ≤ max m (p.eval a)) ∧
 ((e.code ref d).exec x s).work ≤ s.work + p.eval (a+m)

def WLim (w : W α) (p : Poly) : Prop := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a →
 (∀ j, s.reg (ref j) ≤ a) → (∀ j, s.reg j ≤ m) →
 (∀ j, ((w.code ref d).exec x s).reg j ≤ max m (p.eval a)) ∧ ((w.code ref d).exec x s).work ≤ s.work + p.eval (a+m)

theorem combine_work (op : Op) (d x) (u : S Nat) : ((op.combine d).exec x u).work ≤ u.work + 3 + u.reg d + 3*u.reg (d+1) + 3*u.reg (d+2) + 3*(u.reg (d+1)*u.reg (d+2)) := by
 cases op <;> simp [Op.combine,P.exec,copy_exec,acc_exec,minus_exec,madd_exec,S.put,Function.update_of_ne (show d+1 ≠ d by omega),Function.update_of_ne (show d+2 ≠ d by omega)] <;> nlinarith

theorem upd_le {f : Nat → Nat} {M v : Nat} (h : ∀ j, f j ≤ M) (hv : v ≤ M) (d j : Nat) : Function.update f d v j ≤ M := by
 by_cases e : j = d
 · subst e; simpa using hv
 · rw [Function.update_of_ne e]; exact h j

theorem op_le (op : Op) {u v U V : Nat} (hu : u ≤ U) (hv : v ≤ V) : op.eval u v ≤ U + V + U*V := by
 have := Nat.mul_le_mul hu hv
 cases op <;> simp only [Op.eval,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] <;> omega

theorem sum_step (x) (v : S Nat) (d : Nat) :
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg d = v.reg d + v.reg (d+3) ∧
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg (d+2) = v.reg (d+2) + 1 ∧
  (∀ j, j ≠ d → j ≠ d+2 → (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg j = v.reg j) ∧
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).work = v.work + 3 + 3*v.reg (d+3) := by
 simp only [P.exec, acc_exec, S.put, S.tick]
 refine ⟨?_,?_,fun j h1 h2 => ?_,?_⟩
 · rw [Function.update_of_ne (by omega : d ≠ d+2), Function.update_self]
 · rw [Function.update_self, Function.update_of_ne (by omega : d+2 ≠ d)]
 · rw [Function.update_of_ne h2, Function.update_of_ne h1]
 · omega

theorem zero2 (x) (t : S Nat) (d : Nat) :
  (∀ j, ((P.zero (d+2)).exec x ((P.zero d).exec x t)).reg j = if j = d ∨ j = d+2 then 0 else t.reg j) ∧
  ((P.zero (d+2)).exec x ((P.zero d).exec x t)).work = t.work + 2 + t.reg d + t.reg (d+2) := by
 simp only [P.exec, S.put]
 refine ⟨fun j => ?_,?_⟩
 · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
 · rw [Function.update_of_ne (by omega : d+2 ≠ d)]; omega

noncomputable def sumK (pn pb : Poly) : Poly := pn + pn*pb.comp (X+pn) + pb.comp (X+pn)
noncomputable def sumP (pn pb : Poly) : Poly := 3+2*X+4*pn+sumK pn pb+pn*(pb.comp (X+pn+sumK pn pb)+3*pb.comp (X+pn)+3)
noncomputable def rangeK (pn pb : Poly) : Poly := pn + pb.comp (X+pn)
noncomputable def rangeP (pn pb : Poly) : Poly := 3+2*X+4*pn+rangeK pn pb+pn*(pb.comp (X+pn+rangeK pn pb)+2)

theorem E.bound (e : E α) : ∃ p, ELim e p := by
 induction e with
 | var c =>
   refine ⟨3+3*X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,copy_exec x s (Nat.ne_of_lt (hr c)),E.val,Function.comp_apply]
   have := hv c; have := hm d; have := hm (ref c)
   simp only [eval_add,eval_mul,eval_X,eval_ofNat]
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | const n =>
   refine ⟨C (n+1)+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,bump_exec,E.val,eval_add,eval_C,eval_X]
   have := hm d
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | len =>
   refine ⟨1+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,P.exec,S.put,E.val,eval_add,eval_one,eval_X]
   have := hm d
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | read i ih =>
   obtain ⟨p,hp⟩ := ih
   refine ⟨1+X+3*p,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨v,r,w⟩ := hp x ref d s a m hr hl hv hm
   have sp := E.code_spec i x ref d hr s
   have mp := mono p (show a ≤ a+m by omega)
   simp only [E.code,P.exec,S.put,E.val,eval_add,eval_one,eval_X,eval_mul,eval_ofNat] at *
   refine ⟨by split <;> omega,upd_le (fun j => (r j).trans (by omega)) (by split <;> omega) _,?_⟩
   rw [sp.1]; omega
 | bin op l r il ir =>
   obtain ⟨pl,hl'⟩ := il; obtain ⟨pr,hr'⟩ := ir
   refine ⟨3+X+4*pl+4*pr+3*(pl*pr)+pr.comp (X+pl)+pl,fun x ref d s a m hr hl hv hm => ?_⟩
   have hd1 j : ref j < d+1 := by have := hr j; omega
   have hd2 j : ref j < d+2 := by have := hr j; omega
   obtain ⟨vl,rl,wl⟩ := hl' x ref (d+1) s a m hd1 hl hv hm
   have sl := E.code_spec l x ref (d+1) hd1 s
   unfold E.At at sl
   have hvt j : ((l.code ref (d+1)).exec x s).reg (ref j) ≤ a := by rw [sl.2.1 _ (hd1 j)]; exact hv j
   obtain ⟨vr,rr,wr⟩ := hr' x ref (d+2) _ a (max m (pl.eval a)) hd2 hl hvt rl
   have sr := E.code_spec r x ref (d+2) hd2 ((l.code ref (d+1)).exec x s)
   unfold E.At at sr
   rw [E.envEq hd1 sl.2.1] at vr sr
   have cw := combine_work op d x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s))
   have cs := combine_spec op d x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s))
   have u1 := (sr.2.1 (d+1) (by omega)).trans sl.1
   have vb := op_le op vl vr
   have e : (E.code ref d (E.bin op l r)).exec x s = (op.combine d).exec x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s)) := rfl
   have ev : (E.bin op l r).val x (s.reg ∘ ref) = op.eval (l.val x (s.reg ∘ ref)) (r.val x (s.reg ∘ ref)) := rfl
   rw [e, cs.1, ev]
   generalize (r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s) = u at *
   generalize (l.code ref (d+1)).exec x s = t at *
   rw [u1, sr.1] at cw ⊢
   have mpl := mono pl (show a ≤ a+m by omega); have mpr := mono pr (show a ≤ a+m by omega)
   have mc := mono pr (show a + max m (pl.eval a) ≤ (a+m) + pl.eval (a+m) by omega)
   have prod := Nat.mul_le_mul (vl.trans mpl) (vr.trans mpr)
   have ud := rr d
   simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_comp]
   refine ⟨by omega,upd_le (fun j => (rr j).trans (by omega)) (by omega) _,by omega⟩
 | cond c y n ic iy ineg =>
   obtain ⟨pc,hc⟩ := ic; obtain ⟨py,hy⟩ := iy; obtain ⟨pn,hn⟩ := ineg
   refine ⟨1+pc+py+pn+(py+pn).comp (X+pc),fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vc,rc,wc⟩ := hc x ref d s a m hr hl hv hm
   have sc := E.code_spec c x ref d hr s
   unfold E.At at sc
   have env : (((c.code ref d).exec x s).tick 1).reg ∘ ref = s.reg ∘ ref := E.envEq hr sc.2.1
   have hvt j : (((c.code ref d).exec x s).tick 1).reg (ref j) ≤ a := by simp only [S.tick]; rw [sc.2.1 _ (hr j)]; exact hv j
   have mpc := mono pc (show a ≤ a+m by omega)
   have key (b : E _) (pb : Poly) (hb : ELim b pb) (lb : ∀ z, pb.eval z ≤ py.eval z + pn.eval z) :
       b.val x (s.reg ∘ ref) ≤ (1+pc+py+pn+(py+pn).comp (X+pc)).eval a ∧
       (∀ j, ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).reg j ≤ max m ((1+pc+py+pn+(py+pn).comp (X+pc)).eval a)) ∧
       ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).work ≤ s.work + (1+pc+py+pn+(py+pn).comp (X+pc)).eval (a+m) := by
     obtain ⟨vb,rb,wb⟩ := hb x ref d _ a (max m (pc.eval a)) hr hl hvt (by simpa [S.tick] using rc)
     rw [env] at vb
     have m1 := mono py (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have m2 := mono pn (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have l1 := lb a; have l2 := lb (a + max m (pc.eval a))
     have tw : (((c.code ref d).exec x s).tick 1).work = ((c.code ref d).exec x s).work + 1 := rfl
     simp only [eval_add,eval_one,eval_comp,eval_X]
     exact ⟨by omega, fun j => (rb j).trans (by omega), by omega⟩
   have e : (E.code ref d (E.cond c y n)).exec x s = if ((c.code ref d).exec x s).reg d ≠ 0 then (y.code ref d).exec x (((c.code ref d).exec x s).tick 1) else (n.code ref d).exec x (((c.code ref d).exec x s).tick 1) := rfl
   have ev : (E.cond c y n).val x (s.reg ∘ ref) = if c.val x (s.reg ∘ ref) ≠ 0 then y.val x (s.reg ∘ ref) else n.val x (s.reg ∘ ref) := rfl
   rw [e, ev, ← sc.1]
   split
   · exact key y py hy (fun z => by omega)
   · exact key n pn hn (fun z => by omega)
 | sum n b ihn ihb =>
   obtain ⟨pn,hn⟩ := ihn; obtain ⟨pb,hb⟩ := ihb
   refine ⟨sumP pn pb,fun x ref d s a m hr hl hv hm => ?_⟩
   have hd1 j : ref j < d+1 := by have := hr j; omega
   obtain ⟨vn,rn,wn⟩ := hn x ref (d+1) s a m hd1 hl hv hm
   have sn := E.code_spec n x ref (d+1) hd1 s
   unfold E.At at sn
   have At := E.code_spec (E.sum n b) x ref d hr s
   unfold E.At at At
   have e : (E.code ref d (E.sum n b)).exec x s = (P.repeatN (d+1) (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2))))).exec x ((P.zero (d+2)).exec x ((P.zero d).exec x ((n.code ref (d+1)).exec x s))) := rfl
   rw [e] at At ⊢
   rw [← At.1]
   obtain ⟨ureg,uwork⟩ := zero2 x ((n.code ref (d+1)).exec x s) d
   generalize (P.zero (d+2)).exec x ((P.zero d).exec x ((n.code ref (d+1)).exec x s)) = u at *
   generalize (n.code ref (d+1)).exec x s = t at *
   obtain ⟨N,hN⟩ : ∃ N, N = n.val x (s.reg ∘ ref) := ⟨_,rfl⟩
   rw [← hN] at vn sn
   obtain ⟨B,hB⟩ : ∃ B, B = pb.eval (a + pn.eval a) := ⟨_,rfl⟩
   obtain ⟨M,hM⟩ : ∃ M, M = max m (pn.eval a + pn.eval a * B + B) := ⟨_,rfl⟩
   obtain ⟨c,hc⟩ : ∃ c, c = pb.eval (a + pn.eval a + M) + 3*B + 3 := ⟨_,rfl⟩
   have cnt : u.reg (d+1) = N := by rw [ureg]; simp; exact sn.1
   have hu j (hj : j < d) : u.reg j = s.reg j := by rw [ureg, if_neg (by omega)]; exact sn.2.1 j (by omega)
   have pB : pn.eval a * B ≤ pn.eval a * B := le_rfl
   have ur j : u.reg j ≤ M := by
     rw [ureg]; split_ifs
     · omega
     · have := rn j; omega
   have hρ (o : Option _) : (fun o => o.elim (d+2) ref) o < d+3 := by cases o <;> simp <;> first | omega | (have := hr ‹_›; omega)
   have main := loop x (d+1) (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) u
     (fun k z => z.reg d ≤ k*B ∧ z.reg (d+2) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ (∀ j, z.reg j ≤ M) ∧ z.work ≤ u.work + (1+N) + k*c)
     ⟨by simp [S.tick,ureg],by simp [S.tick,ureg],fun j hj => by simpa [S.tick] using hu j hj,fun j => by simpa [S.tick] using ur j,by simp [S.tick,cnt]⟩
     (by
       intro k z hk ⟨hz0,hz2,hzf,hzr,hzw⟩
       rw [cnt] at hk
       have env (o : Option _) : z.reg ((fun o => o.elim (d+2) ref) o) ≤ a + pn.eval a := by
         cases o with
         | none => simp only [Option.elim]; omega
         | some j => simp only [Option.elim]; rw [hzf _ (hr j)]; have := hv j; omega
       obtain ⟨vb,rb,wb⟩ := hb x _ (d+3) z (a + pn.eval a) M hρ (by omega) env hzr
       have sb := E.code_spec b x _ (d+3) hρ z
       unfold E.At at sb
       obtain ⟨q1,q2,q3,q4⟩ := sum_step x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z) d
       beta_reduce
       have hz' : (P.exec x (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) z).tick 1 = ((P.seq (acc d (d+3)) (.inc (d+2))).exec x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z)).tick 1 := rfl
       rw [hz']
       generalize ((P.seq (acc d (d+3)) (.inc (d+2))).exec x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z)).tick 1 = z' at *
       generalize (E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z = v at *
       have v3 : v.reg (d+3) ≤ B := by rw [sb.1, hB]; exact vb
       have v0 : v.reg d = z.reg d := sb.2.1 d (by omega)
       have v2 : v.reg (d+2) = z.reg (d+2) := sb.2.1 (d+2) (by omega)
       have kB : (k+1)*B ≤ pn.eval a * B := Nat.mul_le_mul_right _ (by omega)
       have kB' : (k+1)*B = k*B + B := Nat.succ_mul k B
       have kc : (k+1)*c = k*c + c := Nat.succ_mul k c
       have mb := mono pb (show a + pn.eval a + M ≤ a + pn.eval a + M from le_rfl)
       refine ⟨by omega,by omega,fun j hj => ?_,fun j => ?_,?_⟩
       · rw [q3 j (by omega) (by omega), sb.2.1 j (by omega)]; exact hzf j hj
       · by_cases h0 : j = d
         · subst h0; omega
         · by_cases h2 : j = d+2
           · subst h2; omega
           · rw [q3 j h0 h2]; have := rb j; omega
       · rw [q4]; have := Nat.mul_le_mul_left 3 v3; rw [kc, hc]; rw [hc] at hzw; omega)
   obtain ⟨m0,_,_,mr,mw⟩ := main
   rw [cnt] at m0 mw
   have mn := mono pn (show a ≤ a+m by omega)
   have mA := mono pb (show a + pn.eval a ≤ (a+m) + pn.eval (a+m) by omega)
   have mK : pn.eval a + pn.eval a * B + B ≤ (sumK pn pb).eval (a+m) := by
     have := Nat.mul_le_mul mn mA
     simp only [sumK,eval_add,eval_mul,eval_comp,eval_X]; rw [hB]; omega
   have mG := mono pb (show a + pn.eval a + M ≤ (a+m) + pn.eval (a+m) + (sumK pn pb).eval (a+m) by omega)
   have cN := Nat.mul_le_mul (vn.trans mn) (show c ≤ pb.eval ((a+m) + pn.eval (a+m) + (sumK pn pb).eval (a+m)) + 3*pb.eval ((a+m) + pn.eval (a+m)) + 3 by omega)
   have NB := Nat.mul_le_mul_right B vn
   have t0 := rn d; have t2 := rn (d+2)
   have kA : (sumK pn pb).eval a = pn.eval a + pn.eval a * B + B := by simp [sumK, hB]
   have mS := mono (sumK pn pb) (show a ≤ a+m by omega)
   simp only [sumP,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat] at cN ⊢
   refine ⟨by omega,fun j => (mr j).trans (by omega),by omega⟩


theorem W.bound (w : W α) : ∃ p, WLim w p := by
 induction w with
 | nil =>
   refine ⟨1+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [W.code,P.exec,S.put,eval_add,eval_one,eval_X]; have := hm d
   exact ⟨upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | word e =>
   obtain ⟨p,hp⟩ := E.bound e
   refine ⟨1+2*p,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨v,r,w⟩ := hp x ref d s a m hr hl hv hm
   have sp := E.code_spec e x ref d hr s
   unfold E.At at sp
   have mp := mono p (show a ≤ a+m by omega)
   have e1 : (W.code ref d (W.word e)).exec x s = ⟨((e.code ref d).exec x s).reg,((e.code ref d).exec x s).words++[((e.code ref d).exec x s).reg d],((e.code ref d).exec x s).work+(1+((e.code ref d).exec x s).reg d)⟩ := rfl
   rw [e1]; simp only [eval_add,eval_one,eval_mul,eval_ofNat]
   rw [sp.1]
   exact ⟨fun j => (r j).trans (by omega),by omega⟩
 | cat a b ia ib =>
   obtain ⟨pa,ha⟩ := ia; obtain ⟨pb,hb⟩ := ib
   refine ⟨pa+pb+pb.comp (X+pa),fun x ref d s a' m hr hl hv hm => ?_⟩
   obtain ⟨r1,w1⟩ := ha x ref d s a' m hr hl hv hm
   have s1 := W.code_spec a x ref d hr s
   unfold W.At at s1
   have env j : ((W.code ref d a).exec x s).reg (ref j) ≤ a' := by rw [s1.2 _ (hr j)]; exact hv j
   obtain ⟨r2,w2⟩ := hb x ref d _ a' _ hr hl env r1
   have mpa := mono pa (show a' ≤ a'+m by omega)
   have mc := mono pb (show a' + max m (pa.eval a') ≤ (a'+m) + pa.eval (a'+m) by omega)
   have e1 : (W.code ref d (W.cat a b)).exec x s = (W.code ref d b).exec x ((W.code ref d a).exec x s) := rfl
   rw [e1]; simp only [eval_add,eval_comp,eval_X]
   exact ⟨fun j => (r2 j).trans (by omega),by omega⟩
 | guard c y n iy ineg =>
   obtain ⟨pc,hc⟩ := E.bound c; obtain ⟨py,hy⟩ := iy; obtain ⟨pn,hn⟩ := ineg
   refine ⟨1+pc+py+pn+(py+pn).comp (X+pc),fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vc,rc,wc⟩ := hc x ref d s a m hr hl hv hm
   have sc := E.code_spec c x ref d hr s
   unfold E.At at sc
   have hvt j : (((c.code ref d).exec x s).tick 1).reg (ref j) ≤ a := by simp only [S.tick]; rw [sc.2.1 _ (hr j)]; exact hv j
   have mpc := mono pc (show a ≤ a+m by omega)
   have key (b : W _) (pb : Poly) (hb : WLim b pb) (lb : ∀ z, pb.eval z ≤ py.eval z + pn.eval z) :
       (∀ j, ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).reg j ≤ max m ((1+pc+py+pn+(py+pn).comp (X+pc)).eval a)) ∧
       ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).work ≤ s.work + (1+pc+py+pn+(py+pn).comp (X+pc)).eval (a+m) := by
     obtain ⟨rb,wb⟩ := hb x ref d _ a (max m (pc.eval a)) hr hl hvt (by simpa [S.tick] using rc)
     have m1 := mono py (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have m2 := mono pn (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have l1 := lb a; have l2 := lb (a + max m (pc.eval a))
     have tw : (((c.code ref d).exec x s).tick 1).work = ((c.code ref d).exec x s).work + 1 := rfl
     simp only [eval_add,eval_one,eval_comp,eval_X]
     exact ⟨fun j => (rb j).trans (by omega), by omega⟩
   have e : (W.code ref d (W.guard c y n)).exec x s = if ((c.code ref d).exec x s).reg d ≠ 0 then (y.code ref d).exec x (((c.code ref d).exec x s).tick 1) else (n.code ref d).exec x (((c.code ref d).exec x s).tick 1) := rfl
   rw [e]
   split
   · exact key y py hy (fun z => by omega)
   · exact key n pn hn (fun z => by omega)
 | range n b ib =>
   obtain ⟨pn,hn⟩ := E.bound n; obtain ⟨pb,hb⟩ := ib
   refine ⟨rangeP pn pb,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vn,rn,wn⟩ := hn x ref d s a m hr hl hv hm
   have sn := E.code_spec n x ref d hr s
   unfold E.At at sn
   have e : (W.code ref d (W.range n b)).exec x s = (P.repeatN d (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))).exec x ((P.zero (d+1)).exec x ((n.code ref d).exec x s)) := rfl
   rw [e]
   have ureg j : ((P.zero (d+1)).exec x ((n.code ref d).exec x s)).reg j = if j = d+1 then 0 else ((n.code ref d).exec x s).reg j := by
     simp only [P.exec,S.put,Function.update_apply]
   have uwork : ((P.zero (d+1)).exec x ((n.code ref d).exec x s)).work = ((n.code ref d).exec x s).work + 1 + ((n.code ref d).exec x s).reg (d+1) := by
     simp only [P.exec,S.put]; omega
   generalize (P.zero (d+1)).exec x ((n.code ref d).exec x s) = u at *
   generalize (n.code ref d).exec x s = t at *
   obtain ⟨N,hN⟩ : ∃ N, N = n.val x (s.reg ∘ ref) := ⟨_,rfl⟩
   rw [← hN] at vn sn
   obtain ⟨B,hB⟩ : ∃ B, B = pb.eval (a + pn.eval a) := ⟨_,rfl⟩
   obtain ⟨M,hM⟩ : ∃ M, M = max m (pn.eval a + B) := ⟨_,rfl⟩
   obtain ⟨c,hc⟩ : ∃ c, c = pb.eval (a + pn.eval a + M) + 2 := ⟨_,rfl⟩
   have cnt : u.reg d = N := by rw [ureg, if_neg (by omega)]; exact sn.1
   have hu j (hj : j < d) : u.reg j = s.reg j := by rw [ureg, if_neg (by omega)]; exact sn.2.1 j hj
   have ur j : u.reg j ≤ M := by
     rw [ureg]; split_ifs
     · omega
     · have := rn j; omega
   have hρ (o : Option _) : (fun o => o.elim (d+1) ref) o < d+2 := by cases o <;> simp <;> first | omega | (have := hr ‹_›; omega)
   have main := loop x d (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1))) u
     (fun k z => z.reg (d+1) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ (∀ j, z.reg j ≤ M) ∧ z.work ≤ u.work + (1+N) + k*c)
     ⟨by simp [S.tick,ureg],fun j hj => by simpa [S.tick] using hu j hj,fun j => by simpa [S.tick] using ur j,by simp [S.tick,cnt]⟩
     (by
       intro k z hk ⟨hz1,hzf,hzr,hzw⟩
       rw [cnt] at hk
       have env (o : Option _) : z.reg ((fun o => o.elim (d+1) ref) o) ≤ a + pn.eval a := by
         cases o with
         | none => simp only [Option.elim]; omega
         | some j => simp only [Option.elim]; rw [hzf _ (hr j)]; have := hv j; omega
       obtain ⟨rb,wb⟩ := hb x _ (d+2) z (a + pn.eval a) M hρ (by omega) env hzr
       have sb := W.code_spec b x _ (d+2) hρ z
       unfold W.At at sb
       beta_reduce
       have hz' : (P.exec x (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1))) z).tick 1 = ⟨Function.update ((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).reg (d+1) (((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).reg (d+1)+1),((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).words,((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).work+1+1⟩ := rfl
       rw [hz']
       generalize (W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z = v at *
       have v1 : v.reg (d+1) = z.reg (d+1) := sb.2 (d+1) (by omega)
       have kc : (k+1)*c = k*c + c := Nat.succ_mul k c
       refine ⟨by simp [v1,hz1],fun j hj => ?_,fun j => ?_,?_⟩
       · simp only [Function.update_apply]; rw [if_neg (by omega), sb.2 j (by omega)]; exact hzf j hj
       · simp only [Function.update_apply]; split_ifs
         · omega
         · have := rb j; omega
       · simp only; rw [kc, hc]; rw [hc] at hzw; omega)
   obtain ⟨_,_,mr,mw⟩ := main
   rw [cnt] at mw
   have mn := mono pn (show a ≤ a+m by omega)
   have mA := mono pb (show a + pn.eval a ≤ (a+m) + pn.eval (a+m) by omega)
   have kA : (rangeK pn pb).eval a = pn.eval a + B := by simp [rangeK, hB]
   have mS := mono (rangeK pn pb) (show a ≤ a+m by omega)
   have mG := mono pb (show a + pn.eval a + M ≤ (a+m) + pn.eval (a+m) + (rangeK pn pb).eval (a+m) by omega)
   have cN := Nat.mul_le_mul (vn.trans mn) (show c ≤ pb.eval ((a+m) + pn.eval (a+m) + (rangeK pn pb).eval (a+m)) + 2 by omega)
   have t1 := rn (d+1)
   simp only [rangeP,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat] at cN ⊢
   exact ⟨fun j => (mr j).trans (by omega),by omega⟩
end Compact.WS
end

-- OAI.Computability.UniqueGames.Model
section

namespace OAI

namespace UniqueGamesTheorem.Foundations.Target

/-- Finite forward and inverse tables make totality and invertibility explicit.
An eventual external encoding only needs to serialize the forward table. -/
structure PermutationTable (alphabet : Nat) where
  images : Vector (Fin alphabet) alphabet
  inverseImages : Vector (Fin alphabet) alphabet
  leftInverse : ∀ label : Fin alphabet, inverseImages[images[label]] = label
  rightInverse : ∀ label : Fin alphabet, images[inverseImages[label]] = label

structure Constraint (vertices alphabet : Nat) where
  source : Fin vertices
  target : Fin vertices
  permutation : PermutationTable alphabet

def Constraint.satisfied {n q : Nat} (constraint : Constraint n q)
    (labeling : Fin n → Fin q) : Bool :=
  decide (constraint.permutation.images[labeling constraint.source] = labeling constraint.target)

/-- Constraint occurrences are list entries, so repeated parallel edges retain
their multiplicity. No weights are hidden in this representation. -/
structure Instance (alphabet : Nat) where
  vertices : Nat
  constraints : List (Constraint vertices alphabet)
  nonempty : constraints ≠ []

def countSatisfied {n q : Nat} (labeling : Fin n → Fin q) :
    List (Constraint n q) → Nat
  | [] => 0
  | constraint :: rest =>
      (if constraint.satisfied labeling then 1 else 0) + countSatisfied labeling rest

end UniqueGamesTheorem.Foundations.Target

namespace UniqueGamesTheorem.BinaryFormula

open UniqueGamesTheorem.Foundations

structure Literal where
  name : Nat
  positive : Bool
  deriving DecidableEq

def Literal.eval (literal : Literal) (assignment : Nat → Bool) : Bool :=
  if literal.positive then assignment literal.name else !(assignment literal.name)

abbrev Clause := Vector Literal 3

def Clause.eval (clause : Clause) (assignment : Nat → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

/-- An ordinary conjunction of three-slot clauses with sparse variable names.
Repeated names and repeated literals are permitted in every clause. -/
structure Formula where
  clauses : List Clause

def Formula.Satisfiable (F : Formula) : Prop :=
  ∃ assignment : Nat → Bool, ∀ clause ∈ F.clauses, clause.eval assignment = true

end UniqueGamesTheorem.BinaryFormula

namespace UniqueGamesTheorem.BinaryEncoding

open BinaryFormula

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

def parseFrame : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (bits, trailing) ← parseFrame rest
      return (b :: bits, trailing)
  | _ => none

/-- Equality with the canonical digits rejects alternate padded encodings. -/
def parseName (input : List Bool) : Option (Nat × List Bool) := do
  let (digits, rest) ← parseFrame input
  let name := bitsValue digits
  if digits = name.bits then some (name, rest) else none

def parseLiteral : List Bool → Option (Literal × List Bool)
  | sign :: input => do
      let (name, rest) ← parseName input
      return (⟨name, sign⟩, rest)
  | [] => none

def parseClause (input : List Bool) : Option (Clause × List Bool) := do
  let (a, input) ← parseLiteral input
  let (b, input) ← parseLiteral input
  let (c, rest) ← parseLiteral input
  return (#v[a, b, c], rest)

/-- Fuel bounds the number of clause iterations, not the size of any name. -/
def parseClauses : Nat → List Bool → Option (List Clause × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: input => do
      let (clause, input) ← parseClause input
      let (clauses, rest) ← parseClauses fuel input
      return (clause :: clauses, rest)
  | _ + 1, [] => none

def decodeFormula (input : List Bool) : Option Formula := do
  let (clauses, rest) ← parseClauses (input.length + 1) input
  if rest = [] then some ⟨clauses⟩ else none

end UniqueGamesTheorem.BinaryEncoding

namespace UniqueGamesTheorem.BinaryLanguage

open UniqueGamesTheorem.Foundations

def language (input : List Bool) : Prop :=
  ∃ formula, BinaryEncoding.decodeFormula input = some formula ∧ formula.Satisfiable

end UniqueGamesTheorem.BinaryLanguage

namespace UniqueGamesTheorem.Integration.BinaryLinear

abbrev F2 := ZMod 2

abbrev Vector (n : Nat) := Fin n → F2

end UniqueGamesTheorem.Integration.BinaryLinear

namespace UniqueGamesTheorem.Integration.TranslationTarget

open UniqueGamesTheorem.Foundations
open Target

def IsTranslationInstance {q s : Nat} (coordinates : Fin q ≃ BinaryLinear.Vector s)
    (g : Instance q) : Prop :=
  ∀ constraint ∈ g.constraints, ∃ shift : BinaryLinear.Vector s,
    ∀ label : Fin q,
      coordinates (constraint.permutation.images[label]) = coordinates label + shift

end UniqueGamesTheorem.Integration.TranslationTarget

namespace UniqueGamesTheorem.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity

open Target

def tableWords {q : Nat} (table : PermutationTable q) : List Nat :=
  table.images.toList.map Fin.val

def constraintWords {n q : Nat} (constraint : Constraint n q) : List Nat :=
  [constraint.source.val, constraint.target.val] ++ tableWords constraint.permutation

def gameWords {q : Nat} (game : Instance q) : List Nat :=
  [game.vertices, q, game.constraints.length] ++ game.constraints.flatMap constraintWords

def gameBits {q : Nat} (game : Instance q) : List Bool := encodeWords (gameWords game)

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

open Turing

/-- Every physical tape has a finite alphabet. Together with `M.kFin`, this
also makes the disjoint union of all physical tape alphabets finite. -/
def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

namespace UniqueGamesTheorem.Explicit.MachineOutputContract

open UniqueGamesTheorem.Foundations
open Target
open scoped BigOperators

/-- A canonical orientation from the false side to the true side. Injectivity
is on occurrence indices, so two distinct list entries cannot be parallel even
when their constraint tables are different. -/
structure SimpleBipartite {q : Nat} (game : Instance q) where
  side : Fin game.vertices → Bool
  sourceSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].source = false
  targetSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].target = true
  endpoints_injective : Function.Injective (fun i : Fin game.constraints.length =>
    (game.constraints[i].source, game.constraints[i].target))

/-- Every parameter, coordinate identification, program, and polynomial is
fixed before the input quantifier. The identity input encoding measures runtime
in the original raw bit length, including sparse binary variable names. -/
structure BinaryGapReduction (ε δ : ℝ) where
  alphabet : Nat
  alphabetAtLeastTwo : 2 ≤ alphabet
  dimension : Nat
  dimensionPositive : 1 ≤ dimension
  coordinates : Fin alphabet ≃ Integration.BinaryLinear.Vector dimension
  construct : List Bool → Instance alphabet
  simpleBipartite : ∀ input, SimpleBipartite (construct input)
  translations : ∀ input,
    Integration.TranslationTarget.IsTranslationInstance coordinates (construct input)
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    Complexity.gameBits construct
  finiteAlphabet : Complexity.MachineFiniteAlphabet.FiniteAlphabet computation.tm
  completeness : ∀ input, BinaryLanguage.language input →
    ∃ labeling, 1 - ε ≤
      (countSatisfied labeling (construct input).constraints : ℝ) /
        (construct input).constraints.length
  soundness : ∀ input, ¬BinaryLanguage.language input →
    ∀ labeling, (countSatisfied labeling (construct input).constraints : ℝ) /
      (construct input).constraints.length ≤ δ

end UniqueGamesTheorem.Explicit.MachineOutputContract

end OAI
end

-- Bridge
section
/- Bridge: a word-stream program over the input bits yields a polynomial-time
FinTM2 certificate for any function whose output is a word list. -/
namespace Compact.WS
open Compact.Reg Cmd Phys Polynomial Turing
abbrev bpWords := OAI.BinPackingGames.Foundations.Complexity.encodeWords
abbrev ugWords := OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords

theorem bp_ug (ws : List Nat) : bpWords ws = ugWords ws := by
 induction ws with
 | nil => rfl
 | cons n ns ih =>
   simp only [bpWords, ugWords, OAI.BinPackingGames.Foundations.Complexity.encodeWords,
     OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords] at *
   rw [ih]; rfl

/-- `Compact.Reg.realize` with an arbitrary input encoding (same proof). -/
noncomputable def realizeG {K : Type} [DecidableEq K] [Fintype K] (p : P K) {A B : Type}
 (ea : A → List Bool) (F : A → B) (enc : B → List Bool) (T : Polynomial Nat)
 (words : ∀ a, bpWords (p.exec (ea a) S.init).words = enc (F a))
 (cost : ∀ a, (p.exec (ea a) S.init).work ≤ T.eval (ea a).length) : TM2ComputableInPolyTime ea enc F := by
 let N := p.depth
 let B := compile (Phys.base K N) p N le_rfl le_rfl
 let i : J K N := io 0
 let a : J K N := io 1
 let o : J K N := io 2
 let q := Cleanup.finish B.code a o
 let z : Polynomial Nat := 20*T
 let v : Polynomial Nat := X+z
 let u : Polynomial Nat := z+C ((Cleanup.others a).length+1)*(2*v+1)+(4*v+1)
 apply Cmd.realizes q i o ea enc F u
 intro y
 set x := ea y with hx
 obtain ⟨n,r,hn⟩ := B.sound x (fun _ => 0) S.init (by simp)
 have start : Phys.repr x (fun _ : Fin N => 0) (S.init : S K) = singleStack i x := by
   funext j; rcases j with k|(l|(u|v))
   · rfl
   · rfl
   · fin_cases u <;> rfl
   · rfl
 change Run _ (Phys.repr x (fun _ : Fin N => 0) S.init) (Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init)) _ at r
 rw [start] at r
 have out : Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init) a = (enc (F y)).reverse := by change (bpWords _).reverse = _; rw [words]
 obtain ⟨m,r',hm⟩ := Cleanup.finishRun (o:=o) (by simp [a,o] : a ≠ o) r out
 refine ⟨m,r',hm.trans ?_⟩
 have nle : n ≤ z.eval x.length := by
   change 0*20+n ≤ (p.exec x S.init).work*20 at hn
   have hc := cost y; rw [← hx] at hc; simp [z]; omega
 simp only [u,eval_add,eval_mul,eval_C,eval_ofNat,eval_one,v,eval_X]
 gcongr

/-- Main bridge: a closed word stream whose emitted words encode `eb (f a)`. -/
noncomputable def ofW (w : W Empty) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B)
 (h : ∀ a, ugWords (w.eval (ea a) Empty.elim) = eb (f a)) : TM2ComputableInPolyTime ea eb f :=
 let p := W.code Empty.elim 0 w
 realizeG p.finite ea f eb (W.bound w).choose
  (fun a => by
    rw [P.finite_exec]
    have hs := W.code_spec w (ea a) Empty.elim 0 (fun j => nomatch j) S.init
    change bpWords ((p.exec (ea a) S.init).words) = _
    have e : ((S.init : S Nat).reg ∘ (Empty.elim : Empty → Nat)) = Empty.elim := funext (fun j => nomatch j)
    rw [hs.1, bp_ug, e, ← h a]; rfl)
  (fun a => by
    rw [P.finite_exec]
    have hb := (W.bound w).choose_spec (ea a) Empty.elim 0 S.init (ea a).length 0 (fun j => nomatch j) le_rfl (fun j => nomatch j) (fun j => by simp [S.init])
    change (p.exec (ea a) S.init).work ≤ _
    simpa [S.init] using hb.2)
theorem ofW_finite (w : W Empty) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B) (h) :
  ∀ k, Finite ((ofW w ea eb f h).tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)
end Compact.WS
end

-- Words
section
/- Random access to the k-th unary word of the input, and finite tables. -/
namespace Compact.WS
open Compact.Reg Turing

namespace E
def rename {α β : Type} (f : α → β) : E α → E β
 | .var a => .var (f a) | .const n => .const n | .len => .len | .read i => .read (rename f i)
 | .bin op a b => .bin op (rename f a) (rename f b) | .cond c y n => .cond (rename f c) (rename f y) (rename f n)
 | .sum n b => .sum (rename f n) (rename (Option.map f) b)

theorem val_rename {α β : Type} (f : α → β) (e : E α) (x) (v : β → Nat) : (e.rename f).val x v = e.val x (v ∘ f) := by
 induction e generalizing β with
 | var a => rfl
 | const n => rfl
 | len => rfl
 | read i ih => simp only [rename,val,ih]
 | bin op a b ia ib => simp only [rename,val,ia,ib]
 | cond c y n ic iy ineg => simp only [rename,val,ic,iy,ineg]
 | sum n b ihn ihb =>
   simp only [rename,val,ihn,ihb]
   apply Finset.sum_congr rfl; intro j _; congr 1; funext o; cases o <;> rfl

def notE (e : E α) : E α := .bin .sub (.const 1) e
def eqE (a b : E α) : E α := .cond (.bin .add (.bin .sub a b) (.bin .sub b a)) (.const 0) (.const 1)
@[simp] theorem val_eqE (a b : E α) (x v) : (eqE a b).val x v = if a.val x v = b.val x v then 1 else 0 := by
 show (if (a.val x v - b.val x v) + (b.val x v - a.val x v) ≠ 0 then 0 else 1) = _
 split_ifs <;> omega
/-- Number of `false` bits strictly before position `j`. -/
def zerosE (j : E α) : E α := .sum j (notE (.read (.var none)))
/-- The `k`-th zero-delimited unary word of the input. -/
def wordE (k : E α) : E α := .sum .len (.bin .mul (.read (.var none)) (eqE (zerosE (.var none)) (k.rename some)))
end E

def bitv (x : List Bool) (j : Nat) : Nat := if x[j]?.getD false then 1 else 0
def zb (x : List Bool) (j : Nat) : Nat := ∑ i ∈ Finset.range j, (1 - bitv x i)
def cntW (x : List Bool) (k : Nat) : Nat := ∑ j ∈ Finset.range x.length, bitv x j * (if zb x j = k then 1 else 0)

theorem val_wordE (k : E α) (x v) : (E.wordE k).val x v = cntW x (k.val x v) := by
 simp only [E.wordE,E.zerosE,E.notE,E.val,E.val_eqE,E.val_rename,Op.eval,cntW,zb,bitv]
 rfl

theorem zb_cons (b : Bool) (x : List Bool) (j : Nat) : zb (b :: x) (j+1) = zb x j + (if b then 0 else 1) := by
 simp only [zb, Finset.sum_range_succ']
 congr 1; cases b <;> rfl

theorem cntW_true (x : List Bool) (k : Nat) : cntW (true :: x) k = (if k = 0 then 1 else 0) + cntW x k := by
 unfold cntW
 rw [List.length_cons, Finset.sum_range_succ']
 have h0 : zb (true :: x) 0 = 0 := rfl
 have b0 : bitv (true :: x) 0 = 1 := rfl
 rw [h0, b0, Nat.add_comm]
 congr 1
 · by_cases hk : k = 0
   · subst hk; simp
   · rw [if_neg (Ne.symm hk), if_neg hk]
 · apply Finset.sum_congr rfl; intro j _
   rw [zb_cons]; rfl

theorem cntW_false (x : List Bool) (k : Nat) : cntW (false :: x) k = if k = 0 then 0 else cntW x (k-1) := by
 simp only [cntW, List.length_cons, Finset.sum_range_succ']
 have : bitv (false :: x) 0 = 0 := rfl
 rw [this, Nat.zero_mul, Nat.add_zero]
 simp only [zb_cons, Bool.false_eq_true, if_false]
 split_ifs with hk
 · apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]; simp
 · apply Finset.sum_congr rfl; intro j _
   have : bitv (false :: x) (j+1) = bitv x j := rfl
   rw [this]; congr 1; congr 1; apply propext; omega

theorem cntW_rep (n : Nat) (x : List Bool) (k : Nat) : cntW (List.replicate n true ++ x) k = (if k = 0 then n else 0) + cntW x k := by
 induction n with
 | zero => simp
 | succ n ih => rw [List.replicate_succ, List.cons_append, cntW_true, ih]; split_ifs <;> omega

theorem cntW_words (ws : List Nat) (k : Nat) : cntW (ugWords ws) k = ws.getD k 0 := by
 induction ws generalizing k with
 | nil => simp [ugWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords, cntW]
 | cons n ns ih =>
   simp only [ugWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord, List.append_assoc, List.singleton_append] at ih ⊢
   rw [cntW_rep, cntW_false]
   cases k with
   | zero => simp
   | succ k => simp [ih]

/-- Finite lookup table indexed by an expression. -/
def tabAux (i : E α) : Nat → List Nat → E α
 | _, [] => .const 0
 | off, a :: r => .cond (E.eqE i (.const off)) (.const a) (tabAux i (off+1) r)
def tab (l : List Nat) (i : E α) : E α := tabAux i 0 l

theorem val_tabAux (i : E α) (x v) (l : List Nat) (off : Nat) (h : off ≤ i.val x v) :
  (tabAux i off l).val x v = l.getD (i.val x v - off) 0 := by
 induction l generalizing off with
 | nil => simp [tabAux, E.val]
 | cons a r ih =>
   simp only [tabAux, E.val, E.val_eqE]
   by_cases e : i.val x v = off
   · simp [e]
   · rw [if_neg (by simp [e]), ih (off+1) (by omega)]
     obtain ⟨d, hd⟩ : ∃ d, i.val x v - off = d + 1 := ⟨i.val x v - off - 1, by omega⟩
     rw [hd, show i.val x v - (off+1) = d by omega]; simp

theorem val_tab (l : List Nat) (i : E α) (x v) : (tab l i).val x v = l.getD (i.val x v) 0 := by
 unfold tab; simpa using val_tabAux i x v l 0 (Nat.zero_le _)

end Compact.WS
end


private lemma ite_eq_left {α : Sort*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := if_pos h
private lemma ite_eq_right {α : Sort*} {P : Prop} [Decidable P] (h : ¬P) {a b : α} :
    (if P then a else b) = b := if_neg h
private lemma dite_eq_left {α : Sort*} {P : Prop} [Decidable P] (h : P) {a : P → α} {b : ¬P → α} :
    (if hp : P then a hp else b hp) = a h := dif_pos h
private lemma dite_eq_right {α : Sort*} {P : Prop} [Decidable P] (h : ¬P) {a : P → α} {b : ¬P → α} :
    (if hp : P then a hp else b hp) = b h := dif_neg h

-- OAI.Computability.UniqueGames.Foundations.Basic
section

namespace OAI

section

/-!
Finite prerequisites for Holenstein's consistent sampling argument (Lemma 5.2).

`firstAccepted` is an actual bounded rejection sampler on a shared finite list
of proposals. `first_union_common` proves its synchronization property.
The remaining theorems establish the exact overlap/union mass formulas and the
agreement lower bound used to analyze a first accepted shared proposal.

No infinite random process or locally computable embedding is asserted here.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

/-- Return the first proposal accepted by the given test, or report exhaustion. -/
def firstAccepted {σ : Type*} (accept : σ → Bool) : List σ → Option σ
  | [] => none
  | proposal :: rest =>
      if accept proposal then some proposal else firstAccepted accept rest

/-- If the first proposal accepted by either sampler is accepted by both,
the two samplers return exactly that same proposal. -/
theorem first_union_common {σ : Type*} (left right : σ → Bool)
    (proposals : List σ) (proposal : σ)
    (hfirst : firstAccepted (fun s => left s || right s) proposals = some proposal)
    (hleft : left proposal = true) (hright : right proposal = true) :
    firstAccepted left proposals = some proposal ∧
      firstAccepted right proposals = some proposal := by
  induction proposals with
  | nil => simp [firstAccepted] at hfirst
  | cons head tail ih =>
      by_cases hl : left head = true
      · have heq : head = proposal := by
          simpa [firstAccepted, hl] using hfirst
        subst head
        simp [firstAccepted, hleft, hright]
      · by_cases hr : right head = true
        · have heq : head = proposal := by
            simpa [firstAccepted, hl, hr] using hfirst
          subst head
          exact False.elim (hl hleft)
        · have htail : firstAccepted (fun s => left s || right s) tail = some proposal := by
            simpa [firstAccepted, hl, hr] using hfirst
          simpa [firstAccepted, hl, hr] using ih htail

/-- Finite integer-threshold rejection sampling. A mass table can be sampled
using shared proposals `(label, height)` drawn from a finite rectangle. -/
def thresholdSample {α : Type*} (mass : α → Nat) (proposals : List (α × Nat)) :
    Option α :=
  (firstAccepted (fun s => decide (s.2 < mass s.1)) proposals).map Prod.fst

theorem thresholdSample_agreement {α : Type*} (left right : α → Nat)
    (proposals : List (α × Nat)) (a : α) (height : Nat)
    (hfirst : firstAccepted
      (fun s => decide (s.2 < left s.1) || decide (s.2 < right s.1)) proposals =
      some (a, height))
    (hcommon : height < min (left a) (right a)) :
    thresholdSample left proposals = some a ∧
      thresholdSample right proposals = some a := by
  have h := first_union_common
    (fun s : α × Nat => decide (s.2 < left s.1))
    (fun s : α × Nat => decide (s.2 < right s.1)) proposals (a, height) hfirst
    (by simpa using (lt_min_iff.mp hcommon).1)
    (by simpa using (lt_min_iff.mp hcommon).2)
  simp [thresholdSample, h.1, h.2]

noncomputable section FiniteWeights

variable {α : Type*} [Fintype α]

/-- Total variation for real-valued finite mass functions. Distribution
normalization is supplied explicitly in theorems that need it. -/
def totalVariation (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

def overlapMass (p q : α → ℝ) : ℝ := ∑ a, min (p a) (q a)

def unionMass (p q : α → ℝ) : ℝ := ∑ a, max (p a) (q a)

theorem totalVariation_nonneg (p q : α → ℝ) : 0 ≤ totalVariation p q := by
  unfold totalVariation
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

theorem overlapMass_nonneg (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) : 0 ≤ overlapMass p q := by
  exact Finset.sum_nonneg (fun a _ => le_min (hp a) (hq a))

private theorem min_abs_identity (x y : ℝ) : 2 * min x y + |x - y| = x + y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem max_abs_identity (x y : ℝ) : 2 * max x y - |x - y| = x + y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The overlap of two probability masses is exactly one minus their TV. -/
theorem overlapMass_eq (p q : α → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    overlapMass p q = 1 - totalVariation p q := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun a _ => min_abs_identity (p a) (q a))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq] at h
  unfold overlapMass totalVariation
  linarith

/-- The union of two probability masses is exactly one plus their TV. -/
theorem unionMass_eq (p q : α → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    unionMass p q = 1 + totalVariation p q := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun a _ => max_abs_identity (p a) (q a))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq] at h
  unfold unionMass totalVariation
  linarith

theorem totalVariation_le_one (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hpsum : ∑ a, p a = 1) (hqsum : ∑ a, q a = 1) :
    totalVariation p q ≤ 1 := by
  have h := overlapMass_nonneg p q hp hq
  rw [overlapMass_eq p q hpsum hqsum] at h
  linarith

/-- The first-union-point agreement ratio appearing in Holenstein Lemma 5.2. -/
theorem overlap_union_ratio (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    overlapMass p q / unionMass p q =
      (1 - totalVariation p q) / (1 + totalVariation p q) := by
  rw [overlapMass_eq p q hp hq, unionMass_eq p q hp hq]

/-- Exact algebra behind the linear agreement estimate. This is a proved
bound on the overlap/union ratio, not an assumed sampler law. -/
theorem overlap_union_ratio_lower_bound (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    1 - 2 * totalVariation p q ≤ overlapMass p q / unionMass p q := by
  rw [overlap_union_ratio p q hp hq]
  have htv := totalVariation_nonneg p q
  have hden : 0 < 1 + totalVariation p q := by linarith
  apply (le_div_iff₀ hden).2
  nlinarith [sq_nonneg (totalVariation p q)]

/-- Equivalent upper bound on the probability of the first union point
belonging to just one density. -/
theorem first_union_disagreement_upper_bound (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    1 - overlapMass p q / unionMass p q ≤ 2 * totalVariation p q := by
  linarith [overlap_union_ratio_lower_bound p q hp hq]

end FiniteWeights

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.FiniteTrialsLemmas
section

namespace OAI

section

/-!
Exact finite probability mass of a bounded rejection process.

Each trial independently draws from a finite mass function `w`. Its first
accepted proposal is represented by `some proposal`; exhaustion is `none`.
The recursive definition exposes the one-step probability transition. We prove
normalization, nonnegativity, the exact survival probability, and an exact
agreement-event formula with the finite-truncation error.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {σ : Type*} [Fintype σ]

def eventMass (w : σ → ℝ) (event : σ → Bool) : ℝ :=
  ∑ s, if event s then w s else 0

theorem eventMass_nonneg (w : σ → ℝ) (event : σ → Bool) (hw : ∀ s, 0 ≤ w s) :
    0 ≤ eventMass w event := by
  apply Finset.sum_nonneg
  intro s _
  split <;> simp_all

theorem eventMass_complement (w : σ → ℝ) (event : σ → Bool)
    (hw : ∑ s, w s = 1) :
    eventMass w event + eventMass w (fun s => !(event s)) = 1 := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  calc
    ∑ s, ((if event s then w s else 0) + (if !event s then w s else 0)) = ∑ s, w s := by
      apply Finset.sum_congr rfl
      intro s _
      cases event s <;> simp
    _ = 1 := hw

def geometricMass (r : ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => 1 + r * geometricMass r n

theorem geometricMass_nonneg (r : ℝ) (hr : 0 ≤ r) (n : Nat) :
    0 ≤ geometricMass r n := by
  induction n with
  | zero => simp [geometricMass]
  | succ n ih => exact add_nonneg (by norm_num) (mul_nonneg hr ih)

theorem geometricMass_identity (r : ℝ) (n : Nat) :
    (1 - r) * geometricMass r n = 1 - r ^ n := by
  induction n with
  | zero => simp [geometricMass]
  | succ n ih =>
      simp only [geometricMass, pow_succ]
      calc
        (1 - r) * (1 + r * geometricMass r n) =
            (1 - r) + r * ((1 - r) * geometricMass r n) := by ring
        _ = 1 - r ^ n * r := by rw [ih]; ring

/-- Probability transition for a finite first-acceptance process. A successful
first trial contributes its own mass; a rejected first trial continues with
one fewer trial. -/
def firstHitWeight (w : σ → ℝ) (accept : σ → Bool) : Nat → Option σ → ℝ
  | 0, none => 1
  | 0, some _ => 0
  | n + 1, none => eventMass w (fun s => !(accept s)) * firstHitWeight w accept n none
  | n + 1, some s =>
      (if accept s then w s else 0) +
        eventMass w (fun s => !(accept s)) * firstHitWeight w accept n (some s)

theorem firstHitWeight_nonneg (w : σ → ℝ) (accept : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) (n : Nat) (output : Option σ) :
    0 ≤ firstHitWeight w accept n output := by
  induction n generalizing output with
  | zero => cases output <;> simp [firstHitWeight]
  | succ n ih =>
      have hr := eventMass_nonneg w (fun s => !(accept s)) hw
      cases output with
      | none => exact mul_nonneg hr (ih none)
      | some s =>
          apply add_nonneg
          · split <;> simp_all
          · exact mul_nonneg hr (ih (some s))

theorem firstHitWeight_none (w : σ → ℝ) (accept : σ → Bool) (n : Nat) :
    firstHitWeight w accept n none = eventMass w (fun s => !(accept s)) ^ n := by
  induction n with
  | zero => simp [firstHitWeight]
  | succ n ih => simp [firstHitWeight, ih, pow_succ, mul_comm]

theorem firstHitWeight_some (w : σ → ℝ) (accept : σ → Bool) (n : Nat) (s : σ) :
    firstHitWeight w accept n (some s) =
      (if accept s then w s else 0) *
        geometricMass (eventMass w (fun s => !(accept s))) n := by
  induction n with
  | zero => simp [firstHitWeight, geometricMass]
  | succ n ih =>
      rw [firstHitWeight, geometricMass, ih]
      ring

theorem firstHitWeight_normalized (w : σ → ℝ) (accept : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) : ∑ output, firstHitWeight w accept n output = 1 := by
  rw [Fintype.sum_option, firstHitWeight_none]
  simp_rw [firstHitWeight_some]
  rw [← Finset.sum_mul]
  change eventMass w (fun s => !(accept s)) ^ n +
    eventMass w accept * geometricMass (eventMass w (fun s => !(accept s))) n = 1
  have hc := eventMass_complement w accept hw
  have hg := geometricMass_identity (eventMass w (fun s => !(accept s))) n
  have ha : eventMass w accept = 1 - eventMass w (fun s => !(accept s)) := by linarith
  rw [ha, hg]
  ring

/-- Probability that the first accepted proposal satisfies an additional test.
For two threshold samplers, take `accept = left || right` and `good = left && right`.
`first_union_common` gives deterministic agreement on this event. -/
def goodFirstMass (w : σ → ℝ) (accept good : σ → Bool) (n : Nat) : ℝ :=
  ∑ s, if good s then firstHitWeight w accept n (some s) else 0

theorem goodFirstMass_eq (w : σ → ℝ) (accept good : σ → Bool) (n : Nat) :
    goodFirstMass w accept good n =
      eventMass w (fun s => accept s && good s) *
        geometricMass (eventMass w (fun s => !(accept s))) n := by
  unfold goodFirstMass eventMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [firstHitWeight_some]
  cases ha : accept s <;> cases hg : good s <;> simp [ha, hg, eventMass]

/-- Exact finite geometric law: the first accepted proposal lies in the good
part with probability (good accepted mass / total accepted mass) times the
probability of seeing any accepted proposal within the trial bound. -/
theorem goodFirstMass_exact (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∑ s, w s = 1) (ha : eventMass w accept ≠ 0) (n : Nat) :
    goodFirstMass w accept good n =
      eventMass w (fun s => accept s && good s) / eventMass w accept *
        (1 - eventMass w (fun s => !(accept s)) ^ n) := by
  rw [goodFirstMass_eq]
  have hc := eventMass_complement w accept hw
  have hg := geometricMass_identity (eventMass w (fun s => !(accept s))) n
  have hgeom : eventMass w accept *
      geometricMass (eventMass w (fun s => !(accept s))) n =
      1 - eventMass w (fun s => !(accept s)) ^ n := by
    have heq : eventMass w accept = 1 - eventMass w (fun s => !(accept s)) := by linarith
    rw [heq, hg]
  rw [← hgeom]
  field_simp

theorem commonMass_le_acceptMass (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) :
    eventMass w (fun s => accept s && good s) ≤ eventMass w accept := by
  apply Finset.sum_le_sum
  intro s _
  cases ha : accept s <;> cases hg : good s <;> simp [ha, hg, hw s]

/-- A finite truncation loses at most its exhaustion probability in addition
to the conditional bad-first-proposal probability. All quantities are exact
finite sums; the rightmost term is the explicit geometric tail. -/
theorem goodFirstMass_lower_bound (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (ha : 0 < eventMass w accept) (n : Nat) :
    eventMass w (fun s => accept s && good s) / eventMass w accept -
        eventMass w (fun s => !(accept s)) ^ n ≤ goodFirstMass w accept good n := by
  rw [goodFirstMass_exact w accept good hw_sum (ne_of_gt ha) n]
  have hratio : eventMass w (fun s => accept s && good s) / eventMass w accept ≤ 1 := by
    apply (div_le_one ha).2
    exact commonMass_le_acceptMass w accept good hw
  have htail : 0 ≤ eventMass w (fun s => !(accept s)) ^ n :=
    pow_nonneg (eventMass_nonneg w (fun s => !(accept s)) hw) n
  nlinarith

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

section

/-! A finite exact replacement for uniform real thresholds. A list of real
thresholds subdivides [0,1]. Each resulting interval is an atom with weight its
length. Every inserted threshold has exactly its stated acceptance mass. -/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

structure ThresholdInterval where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi

def splitPoint (I : ThresholdInterval) (t : ℝ) : ℝ := max I.lo (min t I.hi)

def splitLeft (I : ThresholdInterval) (t : ℝ) : ThresholdInterval :=
  ⟨I.lo, splitPoint I t, le_max_left _ _⟩

def splitRight (I : ThresholdInterval) (t : ℝ) : ThresholdInterval :=
  ⟨splitPoint I t, I.hi, max_le I.valid (min_le_right _ _)⟩

def cutAt (r : ℝ) (I : ThresholdInterval) : Prop := I.hi ≤ r ∨ r ≤ I.lo

def intervalCDF (r : ℝ) (I : ThresholdInterval) : ℝ := min r I.hi - min r I.lo

theorem split_cdf (I : ThresholdInterval) (t r : ℝ) :
    intervalCDF r (splitLeft I t) + intervalCDF r (splitRight I t) = intervalCDF r I := by
  unfold intervalCDF splitLeft splitRight
  ring

theorem accepted_interval_mass (I : ThresholdInterval) (r : ℝ) (hc : cutAt r I) :
    (if I.lo < r then I.hi - I.lo else 0) = intervalCDF r I := by
  by_cases hl : I.lo < r
  · have hu : I.hi ≤ r := hc.resolve_right (not_le_of_gt hl)
    simp [hl, intervalCDF, min_eq_right hu, min_eq_right (le_of_lt hl)]
  · have hr : r ≤ I.lo := le_of_not_gt hl
    simp [hl, intervalCDF, min_eq_left hr, min_eq_left (hr.trans I.valid)]

theorem splitLeft_cut (I : ThresholdInterval) (t : ℝ) : cutAt t (splitLeft I t) := by
  by_cases h : I.lo ≤ t
  · exact Or.inl (max_le h (min_le_left _ _))
  · exact Or.inr (le_of_lt (lt_of_not_ge h))

theorem splitRight_cut (I : ThresholdInterval) (t : ℝ) : cutAt t (splitRight I t) := by
  by_cases h : t ≤ I.hi
  · right
    change t ≤ max I.lo (min t I.hi)
    rw [min_eq_left h]
    exact le_max_right _ _
  · exact Or.inl (le_of_lt (lt_of_not_ge h))

theorem splitLeft_preserves_cut (I : ThresholdInterval) (t r : ℝ) (h : cutAt r I) :
    cutAt r (splitLeft I t) := by
  rcases h with h | h
  · exact Or.inl ((max_le I.valid (min_le_right _ _)).trans h)
  · exact Or.inr h

theorem splitRight_preserves_cut (I : ThresholdInterval) (t r : ℝ) (h : cutAt r I) :
    cutAt r (splitRight I t) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (le_max_left _ _))

def splitAll (t : ℝ) : List ThresholdInterval → List ThresholdInterval
  | [] => []
  | I :: rest => splitLeft I t :: splitRight I t :: splitAll t rest

def unitThresholdInterval : ThresholdInterval := ⟨0, 1, by norm_num⟩

def thresholdPartition : List ℝ → List ThresholdInterval
  | [] => [unitThresholdInterval]
  | t :: rest => splitAll t (thresholdPartition rest)

def sumOnIntervals (f : ThresholdInterval → ℝ) : List ThresholdInterval → ℝ
  | [] => 0
  | I :: rest => f I + sumOnIntervals f rest

theorem sumOn_splitAll (f : ThresholdInterval → ℝ) (t : ℝ)
    (hf : ∀ I, f (splitLeft I t) + f (splitRight I t) = f I)
    (intervals : List ThresholdInterval) :
    sumOnIntervals f (splitAll t intervals) = sumOnIntervals f intervals := by
  induction intervals with
  | nil => rfl
  | cons I rest ih =>
      simp only [splitAll, sumOnIntervals, ih]
      rw [← add_assoc, hf]

theorem partition_sum (f : ThresholdInterval → ℝ)
    (hf : ∀ t I, f (splitLeft I t) + f (splitRight I t) = f I)
    (thresholds : List ℝ) :
    sumOnIntervals f (thresholdPartition thresholds) = f unitThresholdInterval := by
  induction thresholds with
  | nil => simp [thresholdPartition, sumOnIntervals]
  | cons t rest ih =>
      rw [thresholdPartition, sumOn_splitAll f t (hf t), ih]

theorem partition_total_mass (thresholds : List ℝ) :
    sumOnIntervals (fun I => I.hi - I.lo) (thresholdPartition thresholds) = 1 := by
  have h := partition_sum (fun I => I.hi - I.lo)
    (fun t I => by simp only [splitLeft, splitRight]; ring) thresholds
  simpa [unitThresholdInterval] using h

theorem partition_cdf (thresholds : List ℝ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    sumOnIntervals (intervalCDF r) (thresholdPartition thresholds) = r := by
  have h := partition_sum (intervalCDF r) (fun t I => split_cdf I t r) thresholds
  simpa [intervalCDF, unitThresholdInterval, min_eq_left h1, min_eq_right h0] using h

theorem splitAll_new_cuts (intervals : List ThresholdInterval) (t : ℝ) :
    ∀ I ∈ splitAll t intervals, cutAt t I := by
  induction intervals with
  | nil => intro I h; simp [splitAll] at h
  | cons J rest ih =>
      intro I h
      rcases List.mem_cons.mp h with h | h
      · subst I; exact splitLeft_cut J t
      · rcases List.mem_cons.mp h with h | h
        · subst I; exact splitRight_cut J t
        · exact ih I h

theorem splitAll_preserves_cuts (intervals : List ThresholdInterval) (t r : ℝ) :
    (∀ I ∈ intervals, cutAt r I) → ∀ I ∈ splitAll t intervals, cutAt r I := by
  induction intervals with
  | nil => intro _ I h; simp [splitAll] at h
  | cons J rest ih =>
      intro hc I h
      have hJ : cutAt r J := hc J (by simp)
      have hrest : ∀ K ∈ rest, cutAt r K := fun K hK => hc K (by simp [hK])
      rcases List.mem_cons.mp h with h | h
      · subst I; exact splitLeft_preserves_cut J t r hJ
      · rcases List.mem_cons.mp h with h | h
        · subst I; exact splitRight_preserves_cut J t r hJ
        · exact ih hrest I h

theorem partition_cuts (thresholds : List ℝ) (r : ℝ) :
    r ∈ thresholds → ∀ I ∈ thresholdPartition thresholds, cutAt r I := by
  induction thresholds with
  | nil => intro hr; simp at hr
  | cons t rest ih =>
      intro hr
      rcases List.mem_cons.mp hr with h | h
      · subst r; exact splitAll_new_cuts (thresholdPartition rest) t
      · exact splitAll_preserves_cuts (thresholdPartition rest) t r (ih h)

theorem sumOnIntervals_congr (f g : ThresholdInterval → ℝ) (intervals : List ThresholdInterval) :
    (∀ I ∈ intervals, f I = g I) → sumOnIntervals f intervals = sumOnIntervals g intervals := by
  induction intervals with
  | nil => intro _; rfl
  | cons J rest ih =>
      intro h
      have hJ := h J (by simp)
      have hr : ∀ I ∈ rest, f I = g I := fun I hI => h I (by simp [hI])
      simp only [sumOnIntervals, hJ, ih hr]

theorem partition_acceptance_mass (thresholds : List ℝ) (r : ℝ)
    (hr : r ∈ thresholds) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    sumOnIntervals (fun I => if I.lo < r then I.hi - I.lo else 0)
      (thresholdPartition thresholds) = r := by
  calc
    _ = sumOnIntervals (intervalCDF r) (thresholdPartition thresholds) :=
      sumOnIntervals_congr _ _ _ (fun I hI =>
        accepted_interval_mass I r (partition_cuts thresholds r hr I hI))
    _ = r := partition_cdf thresholds r h0 h1

theorem sum_interval_get (f : ThresholdInterval → ℝ) (intervals : List ThresholdInterval) :
    (∑ i : Fin intervals.length, f intervals[i]) = sumOnIntervals f intervals := by
  induction intervals with
  | nil => simp [sumOnIntervals]
  | cons I rest ih =>
      simpa [Fin.sum_univ_succ, sumOnIntervals] using congrArg (fun x : ℝ => f I + x) ih

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

section

/-!
Connect the rejection sampler's executable list recursion to exact finite
probabilities. `traceAverage` is a finite nested sum over independent proposals;
it introduces no assumed probability law. The main theorem computes the actual
mass of each output of `firstAccepted` under those nested sums.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {σ : Type*} [Fintype σ]

/-- Expectation over a length-n list of independent proposals with mass `w`.
This is defined directly as a finite nested weighted sum. -/
def traceAverage (w : σ → ℝ) : Nat → (List σ → ℝ) → ℝ
  | 0, observable => observable []
  | n + 1, observable => ∑ s, w s * traceAverage w n (fun tail => observable (s :: tail))

theorem traceAverage_const (w : σ → ℝ) (hw : ∑ s, w s = 1) (n : Nat) (c : ℝ) :
    traceAverage w n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [traceAverage, ih, ← Finset.sum_mul, hw]

theorem traceAverage_mono (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (n : Nat)
    (f g : List σ → ℝ) (hfg : ∀ xs, f xs ≤ g xs) :
    traceAverage w n f ≤ traceAverage w n g := by
  induction n generalizing f g with
  | zero => exact hfg []
  | succ n ih =>
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (ih (fun tail => f (s :: tail)) (fun tail => g (s :: tail))
          (fun tail => hfg (s :: tail))) (hw s)

theorem traceAverage_sum {ι : Type*} [Fintype ι] (w : σ → ℝ) (n : Nat)
    (f : ι → List σ → ℝ) :
    traceAverage w n (fun xs => ∑ i, f i xs) = ∑ i, traceAverage w n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [traceAverage]
      simp_rw [ih, Finset.mul_sum]
      exact Finset.sum_comm

variable [DecidableEq σ]

/-- The recursively constructed first-hit distribution is the actual law
of the finite shared-list rejection sampler. -/
theorem firstAccepted_law (w : σ → ℝ) (accept : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) (output : Option σ) :
    traceAverage w n (fun proposals =>
      if firstAccepted accept proposals = output then 1 else 0) =
      firstHitWeight w accept n output := by
  classical
  induction n generalizing output with
  | zero => cases output <;> simp [traceAverage, firstAccepted, firstHitWeight]
  | succ n ih =>
      have hstep : traceAverage w (n + 1) (fun proposals =>
          if firstAccepted accept proposals = output then 1 else 0) =
          ∑ s, w s * (if accept s then (if some s = output then 1 else 0)
            else firstHitWeight w accept n output) := by
        unfold traceAverage
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        by_cases hs : accept s = true
        · simp [firstAccepted, hs, traceAverage_const w hw]
        · simpa [firstAccepted, hs] using ih output
      rw [hstep]
      cases output with
      | none =>
          simp only [Option.some_ne_none, ite_false, firstHitWeight]
          rw [eventMass, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          cases accept s <;> simp
      | some t =>
          simp only [Option.some.injEq, firstHitWeight]
          calc
            ∑ s, w s * (if accept s then (if s = t then 1 else 0)
                else firstHitWeight w accept n (some t)) =
              ∑ s, ((if s = t then (if accept s then w s else 0) else 0) +
                (if !(accept s) then w s else 0) * firstHitWeight w accept n (some t)) := by
                  apply Finset.sum_congr rfl
                  intro s _
                  by_cases he : s = t
                  · subst s
                    by_cases hs : accept t = true <;> simp [hs]
                  · by_cases hs : accept s = true <;> simp [hs, he]
            _ = (if accept t then w t else 0) +
                eventMass w (fun s => !(accept s)) * firstHitWeight w accept n (some t) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  simp [eventMass]

/-- Indicator of the first accepted proposal passing a second test. -/
def goodFirstIndicator (accept good : σ → Bool) (proposals : List σ) : ℝ :=
  match firstAccepted accept proposals with
  | none => 0
  | some s => if good s then 1 else 0

theorem goodFirstIndicator_expansion (accept good : σ → Bool) (proposals : List σ) :
    goodFirstIndicator accept good proposals =
      ∑ s, if good s then (if firstAccepted accept proposals = some s then 1 else 0) else 0 := by
  classical
  cases h : firstAccepted accept proposals with
  | none => simp [goodFirstIndicator, h]
  | some t =>
      simp only [goodFirstIndicator, h, Option.some.injEq]
      calc
        (if good t then (1 : ℝ) else 0) =
            ∑ s, if t = s then (if good s then (1 : ℝ) else 0) else 0 := by simp
        _ = ∑ s, if good s then (if t = s then (1 : ℝ) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hg : good s = true <;> by_cases ht : t = s <;> simp [hg, ht]

/-- Exact good-event probability of the actual bounded sampler. -/
theorem goodFirstIndicator_law (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) :
    traceAverage w n (goodFirstIndicator accept good) = goodFirstMass w accept good n := by
  classical
  change traceAverage w n (fun xs => goodFirstIndicator accept good xs) = _
  simp_rw [goodFirstIndicator_expansion]
  rw [traceAverage_sum]
  unfold goodFirstMass
  apply Finset.sum_congr rfl
  intro s _
  by_cases hg : good s = true
  · simpa [hg] using firstAccepted_law w accept hw n (some s)
  · simp [hg, traceAverage_const w hw]

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

section

/-!
Finite two-player games with actual joint question distributions.

An answer function receives only its own player's question. In a repeated game,
that question is the entire tuple, so a repeated strategy need not act separately
on coordinates. The predicate may reject invalid answers depending on questions.
All probabilities below are actual finite sums of real weights.
-/

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

noncomputable section

structure FiniteDistribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1

namespace FiniteDistribution

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

def expectation (μ : FiniteDistribution Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

def probability (μ : FiniteDistribution Ω) (event : Ω → Bool) : ℝ :=
  ∑ x, if event x then μ.weight x else 0

theorem probability_nonnegative (μ : FiniteDistribution Ω) (event : Ω → Bool) :
    0 ≤ μ.probability event := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact μ.nonnegative x
  · exact le_rfl

theorem probability_le_one (μ : FiniteDistribution Ω) (event : Ω → Bool) :
    μ.probability event ≤ 1 := by
  rw [← μ.normalized]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact μ.nonnegative x

@[simp] theorem probability_true (μ : FiniteDistribution Ω) :
    μ.probability (fun _ => true) = 1 := by
  simpa [probability] using μ.normalized

@[simp] theorem probability_false (μ : FiniteDistribution Ω) :
    μ.probability (fun _ => false) = 0 := by
  simp [probability]

theorem probability_mono (μ : FiniteDistribution Ω) {event event' : Ω → Bool}
    (h : ∀ x, event x = true → event' x = true) :
    μ.probability event ≤ μ.probability event' := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : event x = true
  · simp [hx, h x hx]
  · simp [hx]
    split
    · exact μ.nonnegative x
    · exact le_rfl

/-- Pushforward counts all preimages, including collisions. -/
def pushforward (μ : FiniteDistribution Ω) (f : Ω → Γ) : FiniteDistribution Γ := by
  classical
  exact
    { weight := fun y => ∑ x, if f x = y then μ.weight x else 0
      nonnegative := fun y => Finset.sum_nonneg fun x _ => by
        split
        · exact μ.nonnegative x
        · exact le_rfl
      normalized := by
        rw [Finset.sum_comm]
        simpa using μ.normalized }

theorem probability_pushforward (μ : FiniteDistribution Ω) (f : Ω → Γ)
    (event : Γ → Bool) :
    (μ.pushforward f).probability event = μ.probability (fun x => event (f x)) := by
  classical
  simp only [probability, pushforward]
  calc
    _ = ∑ y, ∑ x, if f x = y then (if event y then μ.weight x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : event y = true <;> simp [hy]
    _ = _ := by rw [Finset.sum_comm]; simp

def transport (μ : FiniteDistribution Ω) (equiv : Ω ≃ Γ) : FiniteDistribution Γ where
  weight y := μ.weight (equiv.symm y)
  nonnegative y := μ.nonnegative (equiv.symm y)
  normalized := by rw [equiv.symm.sum_comp, μ.normalized]

theorem probability_transport (μ : FiniteDistribution Ω) (equiv : Ω ≃ Γ)
    (event : Γ → Bool) :
    (μ.transport equiv).probability event = μ.probability (fun x => event (equiv x)) := by
  unfold probability transport
  exact Fintype.sum_equiv equiv.symm _ _ (fun _ => by simp)

/-- Independent repeated sampling, including the single empty tuple at n=0. -/
def iid (μ : FiniteDistribution Ω) (n : Nat) : FiniteDistribution (Fin n → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonnegative x := Finset.prod_nonneg fun i _ => μ.nonnegative (x i)
  normalized := by rw [← Fintype.sum_pow, μ.normalized, one_pow]

theorem probability_iid_all (μ : FiniteDistribution Ω) (event : Ω → Bool) (n : Nat) :
    (μ.iid n).probability (fun x => decide (∀ i, event (x i) = true)) =
      μ.probability event ^ n := by
  classical
  unfold probability iid
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro x _
  simp only [decide_eq_true_eq]
  by_cases h : ∀ i, event (x i) = true
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

end FiniteDistribution

abbrev Strategy (Q₁ Q₂ A₁ A₂ : Type*) := (Q₁ → A₁) × (Q₂ → A₂)

structure Game (Q₁ Q₂ A₁ A₂ : Type*) [Fintype Q₁] [Fintype Q₂]
    [Fintype A₁] [Fintype A₂] where
  questions : FiniteDistribution (Q₁ × Q₂)
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def wins (G : Game Q₁ Q₂ A₁ A₂) (strategy : Strategy Q₁ Q₂ A₁ A₂)
    (questions : Q₁ × Q₂) : Bool :=
  G.accepts questions.1 questions.2 (strategy.1 questions.1) (strategy.2 questions.2)

def success (G : Game Q₁ Q₂ A₁ A₂) (strategy : Strategy Q₁ Q₂ A₁ A₂) : ℝ :=
  G.questions.probability (G.wins strategy)

theorem success_nonnegative (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) : 0 ≤ G.success strategy :=
  G.questions.probability_nonnegative _

theorem success_le_one (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) : G.success strategy ≤ 1 :=
  G.questions.probability_le_one _

/-- Local question reconstruction and answer decoding never expose the other
player's question to a strategy. Any fixed advice is an ordinary fixed parameter
of these functions. -/
def simulatedStrategy {R₁ R₂ B₁ B₂ : Type*}
    (questionMap₁ : Q₁ → R₁) (questionMap₂ : Q₂ → R₂)
    (answerMap₁ : Q₁ → B₁ → A₁) (answerMap₂ : Q₂ → B₂ → A₂)
    (strategy : Strategy R₁ R₂ B₁ B₂) : Strategy Q₁ Q₂ A₁ A₂ :=
  (fun x => answerMap₁ x (strategy.1 (questionMap₁ x)),
   fun y => answerMap₂ y (strategy.2 (questionMap₂ y)))

/-- An acceptance implication under an exact question-law pushforward gives an
actual success-probability comparison for every pair of local strategies. -/
theorem success_le_of_localSimulation {R₁ R₂ B₁ B₂ : Type*}
    [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (questionMap₁ : Q₁ → R₁) (questionMap₂ : Q₂ → R₂)
    (answerMap₁ : Q₁ → B₁ → A₁) (answerMap₂ : Q₂ → B₂ → A₂)
    (questionLaw : H.questions =
      G.questions.pushforward (fun q => (questionMap₁ q.1, questionMap₂ q.2)))
    (acceptance : ∀ x y a b,
      H.accepts (questionMap₁ x) (questionMap₂ y) a b = true →
      G.accepts x y (answerMap₁ x a) (answerMap₂ y b) = true)
    (strategy : Strategy R₁ R₂ B₁ B₂) :
    H.success strategy ≤
      G.success (simulatedStrategy questionMap₁ questionMap₂ answerMap₁ answerMap₂ strategy) := by
  unfold success
  rw [questionLaw, FiniteDistribution.probability_pushforward]
  apply FiniteDistribution.probability_mono
  intro questions h
  exact acceptance questions.1 questions.2 _ _ h

def tupleQuestionEquiv (n : Nat) :
    (Fin n → Q₁ × Q₂) ≃ (Fin n → Q₁) × (Fin n → Q₂) where
  toFun questions := (fun i => (questions i).1, fun i => (questions i).2)
  invFun questions := fun i => (questions.1 i, questions.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Parallel repetition retains arbitrary dependence on each full local tuple. -/
def repetition (G : Game Q₁ Q₂ A₁ A₂) (n : Nat) :
    Game (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { questions := (G.questions.iid n).transport (tupleQuestionEquiv n)
      accepts := fun x y a b => decide (∀ i, G.accepts (x i) (y i) (a i) (b i) = true) }

/-- Playing a fixed base strategy separately in each coordinate is one
permitted repeated strategy, though repeated strategies are more general. -/
def repeatStrategy (strategy : Strategy Q₁ Q₂ A₁ A₂) (n : Nat) :
    Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) :=
  (fun x i => strategy.1 (x i), fun y i => strategy.2 (y i))

theorem success_repeatStrategy (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) (n : Nat) :
    (G.repetition n).success (repeatStrategy strategy n) = G.success strategy ^ n := by
  unfold success
  change ((G.questions.iid n).transport (tupleQuestionEquiv n)).probability _ = _
  rw [FiniteDistribution.probability_transport]
  exact G.questions.probability_iid_all (G.wins strategy) n

@[simp] theorem repetition_question_weight (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (questions : (Fin n → Q₁) × (Fin n → Q₂)) :
    (G.repetition n).questions.weight questions =
      ∏ i, G.questions.weight (questions.1 i, questions.2 i) := rfl

@[simp] theorem repetition_accepts_iff (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) :
    (G.repetition n).accepts x y a b = true ↔
      ∀ i, G.accepts (x i) (y i) (a i) (b i) = true := by
  classical
  simp [repetition]

/-- One coordinate's success may depend on the entire local question tuples. -/
def coordinateWin (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (coordinate : Fin n) (questions : (Fin n → Q₁) × (Fin n → Q₂)) : Bool :=
  G.accepts (questions.1 coordinate) (questions.2 coordinate)
    (strategy.1 questions.1 coordinate) (strategy.2 questions.2 coordinate)

def selectedWins (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) (questions : (Fin n → Q₁) × (Fin n → Q₂)) : Bool := by
  classical
  exact decide (∀ i ∈ selected, G.coordinateWin strategy i questions = true)

theorem selectedWins_mono (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    {selected selected' : Finset (Fin n)} (h : selected ⊆ selected') :
    (G.repetition n).questions.probability (G.selectedWins strategy selected') ≤
      (G.repetition n).questions.probability (G.selectedWins strategy selected) := by
  apply FiniteDistribution.probability_mono
  intro questions hwin
  simp only [selectedWins, decide_eq_true_eq] at hwin ⊢
  intro i hi
  exact hwin i (h hi)

@[simp] theorem selectedWins_empty (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (questions : (Fin n → Q₁) × (Fin n → Q₂)) :
    G.selectedWins strategy ∅ questions = true := by
  simp [selectedWins]

theorem selectedWins_univ (G : Game Q₁ Q₂ A₁ A₂) {n : Nat}
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    G.selectedWins strategy Finset.univ = (G.repetition n).wins strategy := by
  classical
  funext questions
  simp [selectedWins, coordinateWin, repetition, wins]

end Game

end

end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.Rectangle
section

namespace OAI

section

/-! An actual finite probability rectangle implementing all thresholds from a
fixed finite list. The seed distribution is shared; each local acceptance test
depends only on its own density. -/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {α : Type*} [Fintype α]

private theorem sum_div_const {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

abbrev RectangleSeed (thresholds : List ℝ) (α : Type*) :=
  α × Fin (thresholdPartition thresholds).length

def rectangleWeight (thresholds : List ℝ) (seed : RectangleSeed thresholds α) : ℝ :=
  ((thresholdPartition thresholds)[seed.2].hi - (thresholdPartition thresholds)[seed.2].lo) /
    (Fintype.card α : ℝ)

def rectangleAccept (thresholds : List ℝ) (density : α → ℝ)
    (seed : RectangleSeed thresholds α) : Bool :=
  decide ((thresholdPartition thresholds)[seed.2].lo < density seed.1)

theorem rectangleWeight_nonnegative (thresholds : List ℝ) (seed : RectangleSeed thresholds α) :
    0 ≤ rectangleWeight thresholds seed :=
  div_nonneg (sub_nonneg.mpr ((thresholdPartition thresholds)[seed.2].valid)) (by positivity)

theorem rectangleWeight_normalized [Nonempty α] (thresholds : List ℝ) :
    ∑ seed : RectangleSeed thresholds α, rectangleWeight thresholds seed = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow (a : α) : (∑ i, rectangleWeight thresholds (a, i)) =
      1 / (Fintype.card α : ℝ) := by
    unfold rectangleWeight
    rw [← sum_div_const, sum_interval_get (fun I => I.hi - I.lo), partition_total_mass]
  simp_rw [hrow]
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hc]

def rectangleDistribution [Nonempty α] (thresholds : List ℝ) :
    Games.FiniteDistribution (RectangleSeed thresholds α) where
  weight := rectangleWeight thresholds
  nonnegative := rectangleWeight_nonnegative thresholds
  normalized := rectangleWeight_normalized thresholds

theorem rectangle_row_mass (thresholds : List ℝ) (density : α → ℝ) (a : α)
    (hm : density a ∈ thresholds) (h0 : 0 ≤ density a) (h1 : density a ≤ 1) :
    (∑ i, if rectangleAccept thresholds density (a, i) then
      rectangleWeight thresholds (a, i) else 0) = density a / (Fintype.card α : ℝ) := by
  calc
    _ = (∑ i : Fin (thresholdPartition thresholds).length,
        if (thresholdPartition thresholds)[i].lo < density a then
          (thresholdPartition thresholds)[i].hi - (thresholdPartition thresholds)[i].lo else 0) /
        (Fintype.card α : ℝ) := by
      rw [sum_div_const]
      apply Finset.sum_congr rfl
      intro i _
      simp [rectangleAccept, rectangleWeight, ite_div]
    _ = density a / (Fintype.card α : ℝ) := by
      rw [sum_interval_get (fun I => if I.lo < density a then I.hi - I.lo else 0),
        partition_acceptance_mass thresholds (density a) hm h0 h1]

theorem rectangle_acceptance_mass (thresholds : List ℝ) (density : α → ℝ)
    (hm : ∀ a, density a ∈ thresholds) (h0 : ∀ a, 0 ≤ density a)
    (h1 : ∀ a, density a ≤ 1) :
    eventMass (rectangleWeight thresholds) (rectangleAccept thresholds density) =
      (∑ a, density a) / (Fintype.card α : ℝ) := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  simp_rw [rectangle_row_mass thresholds density _ (hm _) (h0 _) (h1 _)]
  rw [sum_div_const]

theorem rectangle_label_mass [DecidableEq α] (thresholds : List ℝ) (density : α → ℝ) (a : α)
    (hm : ∀ x, density x ∈ thresholds) (h0 : ∀ x, 0 ≤ density x)
    (h1 : ∀ x, density x ≤ 1) :
    eventMass (rectangleWeight thresholds)
      (fun seed => rectangleAccept thresholds density seed && decide (seed.1 = a)) =
      density a / (Fintype.card α : ℝ) := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x : α, if x = a then density x / (Fintype.card α : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = a
      · simpa [hx] using rectangle_row_mass thresholds density x (hm x) (h0 x) (h1 x)
      · simp [hx]
    _ = density a / (Fintype.card α : ℝ) := by simp

omit [Fintype α] in theorem rectangle_and (thresholds : List ℝ) (p q : α → ℝ) :
    (fun seed => rectangleAccept thresholds p seed && rectangleAccept thresholds q seed) =
      rectangleAccept thresholds (fun a => min (p a) (q a)) := by
  funext seed
  simp [rectangleAccept]

omit [Fintype α] in theorem rectangle_or (thresholds : List ℝ) (p q : α → ℝ) :
    (fun seed => rectangleAccept thresholds p seed || rectangleAccept thresholds q seed) =
      rectangleAccept thresholds (fun a => max (p a) (q a)) := by
  funext seed
  simp [rectangleAccept]

theorem min_mem_thresholds (thresholds : List ℝ) {x y : ℝ} (hx : x ∈ thresholds)
    (hy : y ∈ thresholds) : min x y ∈ thresholds := by
  by_cases h : x ≤ y <;> simp [min_def, h, hx, hy]

theorem max_mem_thresholds (thresholds : List ℝ) {x y : ℝ} (hx : x ∈ thresholds)
    (hy : y ∈ thresholds) : max x y ∈ thresholds := by
  by_cases h : x ≤ y <;> simp [max_def, h, hx, hy]

theorem rectangle_union_mass (thresholds : List ℝ) (p q : α → ℝ)
    (hpm : ∀ a, p a ∈ thresholds) (hqm : ∀ a, q a ∈ thresholds)
    (hp0 : ∀ a, 0 ≤ p a) (_hq0 : ∀ a, 0 ≤ q a)
    (hp1 : ∀ a, p a ≤ 1) (hq1 : ∀ a, q a ≤ 1) :
    eventMass (rectangleWeight thresholds)
      (fun seed => rectangleAccept thresholds p seed || rectangleAccept thresholds q seed) =
      unionMass p q / (Fintype.card α : ℝ) := by
  rw [rectangle_or]
  exact rectangle_acceptance_mass thresholds _
    (fun a => max_mem_thresholds thresholds (hpm a) (hqm a))
    (fun a => (hp0 a).trans (le_max_left _ _)) (fun a => max_le (hp1 a) (hq1 a))

theorem rectangle_common_label_mass [DecidableEq α] (thresholds : List ℝ)
    (p q : α → ℝ) (a : α)
    (hpm : ∀ x, p x ∈ thresholds) (hqm : ∀ x, q x ∈ thresholds)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∀ x, p x ≤ 1) (_hq1 : ∀ x, q x ≤ 1) :
    eventMass (rectangleWeight thresholds)
      (fun seed => (rectangleAccept thresholds p seed && rectangleAccept thresholds q seed) &&
        decide (seed.1 = a)) = min (p a) (q a) / (Fintype.card α : ℝ) := by
  have hand := congrFun (rectangle_and thresholds p q)
  simp_rw [hand]
  exact rectangle_label_mass thresholds _ a
    (fun x => min_mem_thresholds thresholds (hpm x) (hqm x))
    (fun x => le_min (hp0 x) (hq0 x)) (fun x => (min_le_left _ _).trans (hp1 x))

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.LabelBound
section

namespace OAI

section

/-! Per-label diagonal lower bounds for the actual finite shared sampler.
These bounds retain the output label, which is necessary for comparing the
sampler's output distribution with a prescribed diagonal distribution. -/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

def localSample (accept : σ → Bool) (decode : σ → α) (fallback : α)
    (proposals : List σ) : α :=
  ((firstAccepted accept proposals).map decode).getD fallback

def localDiagonal (left right : σ → Bool) (decode : σ → α) (fallback a : α)
    (proposals : List σ) : ℝ :=
  if localSample left decode fallback proposals = a ∧
      localSample right decode fallback proposals = a then 1 else 0

def goodLabel (left right : σ → Bool) (decode : σ → α) (a : α) (s : σ) : Bool :=
  (left s && right s) && decide (decode s = a)

omit [Fintype σ] [DecidableEq σ] in
theorem common_first_label_lower (left right : σ → Bool) (decode : σ → α)
    (fallback a : α) (proposals : List σ) :
    goodFirstIndicator (fun s => left s || right s) (goodLabel left right decode a) proposals ≤
      localDiagonal left right decode fallback a proposals := by
  cases hfirst : firstAccepted (fun s => left s || right s) proposals with
  | none =>
      simp only [goodFirstIndicator, hfirst]
      unfold localDiagonal
      split_ifs <;> norm_num
  | some s =>
      by_cases hc : goodLabel left right decode a s = true
      · have hparts : (left s = true ∧ right s = true) ∧ decode s = a := by
          simpa [goodLabel] using hc
        have h := first_union_common left right proposals s hfirst hparts.1.1 hparts.1.2
        simp [goodFirstIndicator, hfirst, hc, localDiagonal, localSample, h.1, h.2, hparts.2]
      · have hn : 0 ≤ localDiagonal left right decode fallback a proposals := by
          unfold localDiagonal
          split_ifs <;> norm_num
        simpa [goodFirstIndicator, hfirst, hc] using hn

omit [DecidableEq σ] in theorem union_goodLabel_mass
    (w : σ → ℝ) (left right : σ → Bool) (decode : σ → α) (a : α) :
    eventMass w (fun s => (left s || right s) && goodLabel left right decode a s) =
      eventMass w (goodLabel left right decode a) := by
  unfold eventMass
  apply Finset.sum_congr rfl
  intro s _
  cases hl : left s <;> cases hr : right s <;> simp [goodLabel, hl, hr]

/-- The finite shared-list sampler's mass on the particular diagonal output
(a,a) is at least the common-first-label mass. Exhaustion uses a fixed local
fallback; its contribution is nonnegative and is not counted in this bound. -/
theorem finite_label_diagonal_bound (w : σ → ℝ) (left right : σ → Bool)
    (decode : σ → α) (fallback a : α) (hw : ∀ s, 0 ≤ w s)
    (hw_sum : ∑ s, w s = 1) (hu : 0 < eventMass w (fun s => left s || right s)) (n : Nat) :
    eventMass w (goodLabel left right decode a) / eventMass w (fun s => left s || right s) *
        (1 - eventMass w (fun s => !(left s || right s)) ^ n) ≤
      traceAverage w n (localDiagonal left right decode fallback a) := by
  have h := traceAverage_mono w hw n _ _ (common_first_label_lower left right decode fallback a)
  rw [goodFirstIndicator_law w _ _ hw_sum n,
    goodFirstMass_exact w _ _ hw_sum (ne_of_gt hu) n,
    union_goodLabel_mass] at h
  exact h

section Rectangle

variable [Fintype α] [Nonempty α]

/-- Concrete normalized-density instance of the per-label bound. All random
proposals come from the finite rectangle constructed from `thresholds`. -/
theorem rectangle_label_diagonal_bound (thresholds : List ℝ) (p q : α → ℝ)
    (fallback a : α)
    (hpm : ∀ x, p x ∈ thresholds) (hqm : ∀ x, q x ∈ thresholds)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∀ x, p x ≤ 1) (hq1 : ∀ x, q x ≤ 1)
    (hpsum : ∑ x, p x = 1) (hqsum : ∑ x, q x = 1) (n : Nat) :
    min (p a) (q a) / (1 + totalVariation p q) *
        (1 - eventMass (rectangleWeight thresholds)
          (fun s => !(rectangleAccept thresholds p s || rectangleAccept thresholds q s)) ^ n) ≤
      traceAverage (rectangleWeight thresholds) n
        (localDiagonal (rectangleAccept thresholds p) (rectangleAccept thresholds q)
          Prod.fst fallback a) := by
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hU : 0 < unionMass p q := by
    rw [unionMass_eq p q hpsum hqsum]
    linarith [totalVariation_nonneg p q]
  have hmass := rectangle_union_mass thresholds p q hpm hqm hp0 hq0 hp1 hq1
  have hu : 0 < eventMass (rectangleWeight thresholds)
      (fun s => rectangleAccept thresholds p s || rectangleAccept thresholds q s) := by
    rw [hmass]
    exact div_pos hU hc
  have h := finite_label_diagonal_bound (rectangleWeight thresholds)
    (rectangleAccept thresholds p) (rectangleAccept thresholds q) Prod.fst fallback a
    (rectangleWeight_nonnegative thresholds) (rectangleWeight_normalized thresholds) hu n
  unfold goodLabel at h
  rw [rectangle_common_label_mass thresholds p q a hpm hqm hp0 hq0 hp1 hq1, hmass] at h
  have hratio : (min (p a) (q a) / (Fintype.card α : ℝ)) /
      (unionMass p q / (Fintype.card α : ℝ)) = min (p a) (q a) / unionMass p q := by
    field_simp
  rw [hratio, unionMass_eq p q hpsum hqsum] at h
  exact h

end Rectangle

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.SharedProfiles
section

namespace OAI

section

/-!
A single finite rectangle proposal law for two finite families of distributions.
The subdivision includes every density appearing in either family.  Consequently
the local samplers share a seed space independently of their particular inputs.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

open scoped BigOperators

noncomputable section

def profileThresholds {κ S : Type*} [Fintype κ] [Fintype S]
    (P : κ → S → ℝ) : List ℝ := by
  classical
  exact (Finset.univ.toList : List (κ × S)).map (fun ks => P ks.1 ks.2)

theorem mem_profileThresholds {κ S : Type*} [Fintype κ] [Fintype S]
    (P : κ → S → ℝ) (k : κ) (s : S) : P k s ∈ profileThresholds P := by
  classical
  exact List.mem_map.mpr ⟨(k, s), by simp, rfl⟩

theorem distribution_weight_le_one {S : Type*} [Fintype S]
    (μ : Games.FiniteDistribution S) (s : S) : μ.weight s ≤ 1 := by
  calc
    μ.weight s ≤ ∑ t, μ.weight t :=
      Finset.single_le_sum (fun t _ => μ.nonnegative t) (Finset.mem_univ s)
    _ = 1 := μ.normalized

variable {Q₁ Q₂ S : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype S]

def sharedProfileThresholds (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) : List ℝ :=
  profileThresholds (fun (k : Q₁ ⊕ Q₂) s => (Sum.elim L R k).weight s)

theorem left_mem_sharedProfileThresholds (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) (x : Q₁) (s : S) :
    (L x).weight s ∈ sharedProfileThresholds L R := by
  exact mem_profileThresholds _ (Sum.inl x) s

theorem right_mem_sharedProfileThresholds (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) (y : Q₂) (s : S) :
    (R y).weight s ∈ sharedProfileThresholds L R := by
  exact mem_profileThresholds _ (Sum.inr y) s

abbrev SharedProfileSeed (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) :=
  RectangleSeed (sharedProfileThresholds L R) S

def sharedProfileLeft (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) (x : Q₁) : SharedProfileSeed L R → Bool :=
  rectangleAccept (sharedProfileThresholds L R) (L x).weight

def sharedProfileRight (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) (y : Q₂) : SharedProfileSeed L R → Bool :=
  rectangleAccept (sharedProfileThresholds L R) (R y).weight

def sharedProfileReject (L : Q₁ → Games.FiniteDistribution S)
    (R : Q₂ → Games.FiniteDistribution S) (x : Q₁) (y : Q₂) : ℝ :=
  eventMass (rectangleWeight (sharedProfileThresholds L R))
    (fun s => !(sharedProfileLeft L R x s || sharedProfileRight L R y s))

def uniformRejectionRate (S : Type*) [Fintype S] : ℝ :=
  1 - 1 / (Fintype.card S : ℝ)

theorem uniformRejectionRate_nonnegative (S : Type*) [Fintype S] [Nonempty S] :
    0 ≤ uniformRejectionRate S := by
  have hc : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)
  have hc₁ : (1 : ℝ) ≤ Fintype.card S := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card S))
  apply sub_nonneg.mpr
  exact (div_le_iff₀ hc).2 (by simpa using hc₁)

theorem uniformRejectionRate_lt_one (S : Type*) [Fintype S] [Nonempty S] :
    uniformRejectionRate S < 1 := by
  have hc : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)
  have hp : (0 : ℝ) < 1 / (Fintype.card S : ℝ) := div_pos (by norm_num) hc
  dsimp [uniformRejectionRate]
  linarith

theorem sharedProfileReject_nonnegative [Nonempty S]
    (L : Q₁ → Games.FiniteDistribution S) (R : Q₂ → Games.FiniteDistribution S)
    (x : Q₁) (y : Q₂) : 0 ≤ sharedProfileReject L R x y := by
  exact eventMass_nonneg _ _
    (rectangleDistribution (α := S) (sharedProfileThresholds L R)).nonnegative

theorem sharedProfile_reject_le_rate [Nonempty S]
    (L : Q₁ → Games.FiniteDistribution S) (R : Q₂ → Games.FiniteDistribution S)
    (x : Q₁) (y : Q₂) : sharedProfileReject L R x y ≤ uniformRejectionRate S := by
  let thresholds := sharedProfileThresholds L R
  have hsum : (∑ s : RectangleSeed thresholds S, rectangleWeight thresholds s) = 1 :=
    (rectangleDistribution (α := S) thresholds).normalized
  have hcomp := eventMass_complement (rectangleWeight thresholds)
    (fun s => sharedProfileLeft L R x s || sharedProfileRight L R y s) hsum
  have hu : eventMass (rectangleWeight thresholds)
      (fun s => sharedProfileLeft L R x s || sharedProfileRight L R y s) =
      (1 + totalVariation (L x).weight (R y).weight) / (Fintype.card S : ℝ) := by
    change eventMass (rectangleWeight thresholds)
      (fun s => rectangleAccept thresholds (L x).weight s ||
        rectangleAccept thresholds (R y).weight s) = _
    rw [rectangle_union_mass thresholds (L x).weight (R y).weight
      (left_mem_sharedProfileThresholds L R x)
      (right_mem_sharedProfileThresholds L R y)
      (L x).nonnegative (R y).nonnegative
      (distribution_weight_le_one (L x)) (distribution_weight_le_one (R y))]
    rw [unionMass_eq (L x).weight (R y).weight (L x).normalized (R y).normalized]
  have hc : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)
  have htv := totalVariation_nonneg (L x).weight (R y).weight
  have hquot : 1 / (Fintype.card S : ℝ) ≤
      (1 + totalVariation (L x).weight (R y).weight) / (Fintype.card S : ℝ) :=
    (div_le_div_iff_of_pos_right hc).2 (by linarith)
  rw [hu] at hcomp
  change eventMass (rectangleWeight thresholds)
    (fun s => !(sharedProfileLeft L R x s || sharedProfileRight L R y s)) ≤
      1 - 1 / (Fintype.card S : ℝ)
  linarith

private theorem nonnegative_powers_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (n : ℕ) : a ^ n ≤ b ^ n := by
  have hb : 0 ≤ b := le_trans ha hab
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hab ha (pow_nonneg hb n)

theorem sharedProfile_label_diagonal_bound [Nonempty S] [DecidableEq S]
    (L : Q₁ → Games.FiniteDistribution S) (R : Q₂ → Games.FiniteDistribution S)
    (x : Q₁) (y : Q₂) (fallback a : S) (n : ℕ) :
    min ((L x).weight a) ((R y).weight a) /
        (1 + totalVariation (L x).weight (R y).weight) *
        (1 - uniformRejectionRate S ^ n) ≤
      traceAverage (rectangleWeight (sharedProfileThresholds L R)) n
        (localDiagonal (sharedProfileLeft L R x) (sharedProfileRight L R y)
          Prod.fst fallback a) := by
  have hp := nonnegative_powers_mono (sharedProfileReject L R x y)
    (uniformRejectionRate S) (sharedProfileReject_nonnegative L R x y)
    (sharedProfile_reject_le_rate L R x y) n
  have htv := totalVariation_nonneg (L x).weight (R y).weight
  have hm : 0 ≤ min ((L x).weight a) ((R y).weight a) /
      (1 + totalVariation (L x).weight (R y).weight) :=
    div_nonneg (le_min ((L x).nonnegative a) ((R y).nonnegative a)) (by linarith)
  have hsurv :
      min ((L x).weight a) ((R y).weight a) /
          (1 + totalVariation (L x).weight (R y).weight) *
          (1 - uniformRejectionRate S ^ n) ≤
        min ((L x).weight a) ((R y).weight a) /
          (1 + totalVariation (L x).weight (R y).weight) *
          (1 - sharedProfileReject L R x y ^ n) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  refine hsurv.trans ?_
  simpa only [sharedProfileReject, sharedProfileLeft, sharedProfileRight] using
    rectangle_label_diagonal_bound (sharedProfileThresholds L R)
      (L x).weight (R y).weight fallback a
      (left_mem_sharedProfileThresholds L R x)
      (right_mem_sharedProfileThresholds L R y)
      (L x).nonnegative (R y).nonnegative
      (distribution_weight_le_one (L x)) (distribution_weight_le_one (R y))
      (L x).normalized (R y).normalized n

theorem exists_uniformRejectionRate_pow_lt (S : Type*) [Fintype S] [Nonempty S]
    (η : ℝ) (hη : 0 < η) : ∃ n : ℕ, uniformRejectionRate S ^ n < η := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (uniformRejectionRate_nonnegative S) (uniformRejectionRate_lt_one S)
  exact (ht.eventually (gt_mem_nhds hη)).exists

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.ValueLemmas
section

namespace OAI

section

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

noncomputable section

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]

/-- A maximum of the finitely many actual deterministic success probabilities. -/
def value (G : Game Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty G.success

theorem success_le_value (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) : G.success strategy ≤ G.value := by
  classical
  exact Finset.le_sup' G.success (Finset.mem_univ strategy)

theorem value_le_iff (G : Game Q₁ Q₂ A₁ A₂) (bound : ℝ) :
    G.value ≤ bound ↔ ∀ strategy : Strategy Q₁ Q₂ A₁ A₂, G.success strategy ≤ bound := by
  classical
  simp [value, Finset.sup'_le_iff]

theorem exists_optimal_strategy (G : Game Q₁ Q₂ A₁ A₂) :
    ∃ strategy : Strategy Q₁ Q₂ A₁ A₂, G.success strategy = G.value := by
  classical
  obtain ⟨strategy, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Strategy Q₁ Q₂ A₁ A₂))) Finset.univ_nonempty G.success
  exact ⟨strategy, h.symm⟩

theorem value_nonnegative (G : Game Q₁ Q₂ A₁ A₂) : 0 ≤ G.value := by
  obtain ⟨strategy, h⟩ := G.exists_optimal_strategy
  rw [← h]
  exact G.success_nonnegative strategy

theorem value_le_one (G : Game Q₁ Q₂ A₁ A₂) : G.value ≤ 1 :=
  (G.value_le_iff 1).2 G.success_le_one

/-- Any fixed finite random seed merely chooses a deterministic strategy pair.
Separate private seeds are covered by taking their pair as `Seed`. -/
theorem randomized_success_le_value (G : Game Q₁ Q₂ A₁ A₂)
    {Seed : Type*} [Fintype Seed] (seedLaw : FiniteDistribution Seed)
    (strategies : Seed → Strategy Q₁ Q₂ A₁ A₂) :
    seedLaw.expectation (fun seed => G.success (strategies seed)) ≤ G.value := by
  unfold FiniteDistribution.expectation
  calc
    _ ≤ ∑ seed, seedLaw.weight seed * G.value := by
      apply Finset.sum_le_sum
      intro seed _
      exact mul_le_mul_of_nonneg_left (G.success_le_value _) (seedLaw.nonnegative seed)
    _ = G.value := by rw [← Finset.sum_mul, seedLaw.normalized, one_mul]

omit [Nonempty A₁] [Nonempty A₂] in
theorem success_repetition_zero (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin 0 → Q₁) (Fin 0 → Q₂) (Fin 0 → A₁) (Fin 0 → A₂)) :
    (G.repetition 0).success strategy = 1 := by
  have h : (G.repetition 0).wins strategy = fun _ => true := by
    funext questions
    simp [wins, repetition]
  unfold success
  rw [h, FiniteDistribution.probability_true]

@[simp] theorem value_repetition_zero (G : Game Q₁ Q₂ A₁ A₂) :
    (G.repetition 0).value = 1 := by
  obtain ⟨strategy, h⟩ := (G.repetition 0).exists_optimal_strategy
  rw [← h]
  exact G.success_repetition_zero strategy

/-- The product strategy supplies a lower bound, not an upper bound, for
parallel repetition. A genuine decay upper bound needs a separate theorem. -/
theorem pow_value_le_repetition_value (G : Game Q₁ Q₂ A₁ A₂) (n : Nat) :
    G.value ^ n ≤ (G.repetition n).value := by
  obtain ⟨strategy, h⟩ := G.exists_optimal_strategy
  rw [← h, ← G.success_repeatStrategy strategy n]
  exact (G.repetition n).success_le_value (repeatStrategy strategy n)

theorem value_le_of_localSimulation {R₁ R₂ B₁ B₂ : Type*}
    [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]
    [Nonempty B₁] [Nonempty B₂]
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (questionMap₁ : Q₁ → R₁) (questionMap₂ : Q₂ → R₂)
    (answerMap₁ : Q₁ → B₁ → A₁) (answerMap₂ : Q₂ → B₂ → A₂)
    (questionLaw : H.questions =
      G.questions.pushforward (fun q => (questionMap₁ q.1, questionMap₂ q.2)))
    (acceptance : ∀ x y a b,
      H.accepts (questionMap₁ x) (questionMap₂ y) a b = true →
      G.accepts x y (answerMap₁ x a) (answerMap₂ y b) = true) :
    H.value ≤ G.value := by
  apply (H.value_le_iff _).2
  intro strategy
  exact (G.success_le_of_localSimulation H questionMap₁ questionMap₂
    answerMap₁ answerMap₂ questionLaw acceptance strategy).trans (G.success_le_value _)

end Game

end

end UniqueGamesTheorem.Foundations.Games

end

section

/-!
Question-dependent stochastic responses are derandomized by sampling complete
answer tables independently before the questions. The table law, marginal law,
and mixture identity are proved from finite products and sums. No derandomization
principle is assumed as a hypothesis or axiom.
-/

namespace UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace FiniteDistribution
variable {Ω Γ Q A : Type*} [Fintype Ω] [Fintype Γ] [Fintype Q] [Fintype A]

theorem eq_of_weight_eq {μ ν : FiniteDistribution Ω}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ with
  | mk w hw hs =>
    cases ν with
    | mk w' hw' hs' =>
      have he : w = w' := funext h
      cases he
      rfl

/-- Independently sample one response for each possible private question. -/
def table [DecidableEq Q] (responses : Q → FiniteDistribution A) :
    FiniteDistribution (Q → A) := by
  classical
  exact
    { weight := fun answers => ∏ q, (responses q).weight (answers q)
      nonnegative := fun answers => Finset.prod_nonneg fun q _ =>
        (responses q).nonnegative (answers q)
      normalized := by
        rw [← Fintype.prod_sum]
        simp only [FiniteDistribution.normalized, Finset.prod_const_one] }

theorem expectation_table_eval [DecidableEq Q] (responses : Q → FiniteDistribution A)
    (q₀ : Q) (h : A → ℝ) :
    (table responses).expectation (fun answers => h (answers q₀)) =
      (responses q₀).expectation h := by
  classical
  change (∑ answers : Q → A,
    (∏ q, (responses q).weight (answers q)) * h (answers q₀)) =
      ∑ a, (responses q₀).weight a * h a
  calc
    _ = ∑ answers : Q → A,
        ∏ q, (responses q).weight (answers q) *
          (if q = q₀ then h (answers q) else 1) := by
      apply Finset.sum_congr rfl
      intro answers _
      rw [Finset.prod_mul_distrib]
      simp
    _ = ∏ q, ∑ a, (responses q).weight a * (if q = q₀ then h a else 1) :=
      (Fintype.prod_sum (fun q a =>
        (responses q).weight a * (if q = q₀ then h a else 1))).symm
    _ = ∏ q : Q, if q = q₀ then (∑ a, (responses q₀).weight a * h a) else 1 := by
      apply Finset.prod_congr rfl
      intro q _
      by_cases hq : q = q₀
      · subst q
        simp
      · simp [hq, (responses q).normalized]
    _ = _ := by simp

theorem table_eval_pushforward [DecidableEq Q]
    (responses : Q → FiniteDistribution A) (q₀ : Q) :
    (table responses).pushforward (fun answers => answers q₀) = responses q₀ := by
  classical
  apply eq_of_weight_eq
  intro a
  calc
    _ = (table responses).expectation
        (fun answers => if answers q₀ = a then 1 else 0) := by
      simp [pushforward, expectation, mul_ite]
    _ = (responses q₀).expectation (fun b => if b = a then 1 else 0) :=
      expectation_table_eval responses q₀ (fun b => if b = a then (1 : ℝ) else 0)
    _ = _ := by simp [expectation, mul_ite]

def product (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ) :
    FiniteDistribution (Ω × Γ) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonnegative x := mul_nonneg (μ.nonnegative _) (ν.nonnegative _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.normalized, mul_one]
    exact μ.normalized

theorem expectation_product (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ)
    (f : Ω × Γ → ℝ) :
    (μ.product ν).expectation f =
      μ.expectation (fun x => ν.expectation (fun y => f (x,y))) := by
  simp only [expectation, product, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem expectation_comm (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ)
    (f : Ω → Γ → ℝ) :
    μ.expectation (fun x => ν.expectation (f x)) =
      ν.expectation (fun y => μ.expectation (fun x => f x y)) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

theorem expectation_congr (μ : FiniteDistribution Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x = g x) : μ.expectation f = μ.expectation g := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro x _
  rw [h x]
end FiniteDistribution

namespace Game
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂]

def responseTableLaw (responses₁ : Q₁ → FiniteDistribution A₁)
    (responses₂ : Q₂ → FiniteDistribution A₂) :
    FiniteDistribution (Strategy Q₁ Q₂ A₁ A₂) := by
  classical
  exact (FiniteDistribution.table responses₁).product (FiniteDistribution.table responses₂)

def stochasticSuccess (G : Game Q₁ Q₂ A₁ A₂)
    (responses₁ : Q₁ → FiniteDistribution A₁)
    (responses₂ : Q₂ → FiniteDistribution A₂) : ℝ :=
  G.questions.expectation (fun q =>
    (responses₁ q.1).expectation (fun a =>
      (responses₂ q.2).expectation (fun b =>
        if G.accepts q.1 q.2 a b then 1 else 0)))

omit [DecidableEq Q₁] [DecidableEq Q₂] in
theorem success_eq_question_expectation (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) :
    G.success strategy = G.questions.expectation
      (fun q => if G.wins strategy q then 1 else 0) := by
  simp [success, FiniteDistribution.probability,
    FiniteDistribution.expectation, mul_ite]

theorem table_success_eq_stochastic (G : Game Q₁ Q₂ A₁ A₂)
    (responses₁ : Q₁ → FiniteDistribution A₁)
    (responses₂ : Q₂ → FiniteDistribution A₂) :
    (responseTableLaw responses₁ responses₂).expectation G.success =
      G.stochasticSuccess responses₁ responses₂ := by
  classical
  unfold stochasticSuccess
  calc
    _ = (responseTableLaw responses₁ responses₂).expectation
        (fun strategy => G.questions.expectation
          (fun q => if G.wins strategy q then 1 else 0)) :=
      FiniteDistribution.expectation_congr _ (G.success_eq_question_expectation)
    _ = G.questions.expectation (fun q =>
        (responseTableLaw responses₁ responses₂).expectation
          (fun strategy => if G.wins strategy q then 1 else 0)) :=
      FiniteDistribution.expectation_comm _ _ _
    _ = _ := by
      apply FiniteDistribution.expectation_congr
      intro q
      rw [responseTableLaw, FiniteDistribution.expectation_product]
      change (FiniteDistribution.table responses₁).expectation
        (fun answers₁ => (FiniteDistribution.table responses₂).expectation
          (fun answers₂ =>
            if G.accepts q.1 q.2 (answers₁ q.1) (answers₂ q.2) then 1 else 0)) = _
      calc
        _ = (FiniteDistribution.table responses₁).expectation
            (fun answers₁ => (responses₂ q.2).expectation
              (fun b => if G.accepts q.1 q.2 (answers₁ q.1) b then 1 else 0)) := by
          apply FiniteDistribution.expectation_congr
          intro answers₁
          exact FiniteDistribution.expectation_table_eval responses₂ q.2
            (fun b => if G.accepts q.1 q.2 (answers₁ q.1) b then (1 : ℝ) else 0)
        _ = _ := FiniteDistribution.expectation_table_eval responses₁ q.1
          (fun a => (responses₂ q.2).expectation
            (fun b => if G.accepts q.1 q.2 a b then (1 : ℝ) else 0))

variable [Nonempty A₁] [Nonempty A₂]

theorem stochasticSuccess_le_value (G : Game Q₁ Q₂ A₁ A₂)
    (responses₁ : Q₁ → FiniteDistribution A₁)
    (responses₂ : Q₂ → FiniteDistribution A₂) :
    G.stochasticSuccess responses₁ responses₂ ≤ G.value := by
  classical
  rw [← G.table_success_eq_stochastic]
  exact G.randomized_success_le_value (responseTableLaw responses₁ responses₂) id

theorem exists_deterministic_ge_stochastic (G : Game Q₁ Q₂ A₁ A₂)
    (responses₁ : Q₁ → FiniteDistribution A₁)
    (responses₂ : Q₂ → FiniteDistribution A₂) :
    ∃ strategy : Strategy Q₁ Q₂ A₁ A₂,
      G.stochasticSuccess responses₁ responses₂ ≤ G.success strategy := by
  obtain ⟨strategy, h⟩ := G.exists_optimal_strategy
  refine ⟨strategy, ?_⟩
  rw [h]
  exact G.stochasticSuccess_le_value responses₁ responses₂
end Game
end
end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.AnalyticCheegerLemmas
section

namespace OAI

section

/-!
Finite threshold-overlap estimates used in the Dinur--Steurer argument.
These statements are numerical inequalities, not parallel-repetition premises.
The Boolean gate keeps the constraint predicate inside the overlap energy.
Weights need not be normalized: a finite auxiliary measure is permitted.
-/

namespace UniqueGamesTheorem.Repetition.Analytic

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def quadraticMass (w f g : ι → ℝ) : ℝ :=
  ∑ i, w i * ((f i) ^ 2 + (g i) ^ 2) / 2

def gatedCorrelation (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * f i * g i else 0

def gatedMinimum (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * min ((f i) ^ 2) ((g i) ^ 2) else 0

def gatedMaximum (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * max ((f i) ^ 2) ((g i) ^ 2) else 0

theorem quadraticMass_nonnegative (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ quadraticMass w f g := by
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (by norm_num)

theorem gatedCorrelation_nonnegative (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ gatedCorrelation w f g gate := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (mul_nonneg (hw i) (hf i)) (hg i)
  · exact le_rfl

theorem gatedCorrelation_le_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : gatedCorrelation w f g gate ≤ quadraticMass w f g := by
  apply Finset.sum_le_sum
  intro i _
  split
  · have hfg : f i * g i ≤ ((f i) ^ 2 + (g i) ^ 2) / 2 := by
      nlinarith [sq_nonneg (f i - g i)]
    simpa only [← mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left hfg (hw i)
  · exact div_nonneg (mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by norm_num)

theorem gatedMinimum_nonnegative (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ gatedMinimum w f g gate := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (hw i) (le_min (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

theorem gatedMinimum_le_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : gatedMinimum w f g gate ≤ quadraticMass w f g := by
  apply Finset.sum_le_sum
  intro i _
  split
  · have hmin : min ((f i) ^ 2) ((g i) ^ 2) ≤ ((f i) ^ 2 + (g i) ^ 2) / 2 := by
      have h₁ := min_le_left ((f i) ^ 2) ((g i) ^ 2)
      have h₂ := min_le_right ((f i) ^ 2) ((g i) ^ 2)
      linarith
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hmin (hw i)
  · exact div_nonneg (mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by norm_num)

theorem gatedMinimum_add_maximum_le (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedMinimum w f g gate + gatedMaximum w f g gate ≤ 2 * quadraticMass w f g := by
  unfold gatedMinimum gatedMaximum quadraticMass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : gate i = true
  · simp only [hi, ↓reduceIte]
    have h := min_add_max ((f i) ^ 2) ((g i) ^ 2)
    rw [← mul_add, h]
    ring_nf
    exact le_rfl
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_add]
    have := hw i
    positivity

/-- A gated finite Cauchy--Schwarz estimate. This is the algebraic heart of
the threshold-rounding inequality, with no independence assumption. -/
theorem gatedCorrelation_sq_le_min_mul_max (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedCorrelation w f g gate ^ 2 ≤
      gatedMinimum w f g gate * gatedMaximum w f g gate := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    split
    · exact mul_nonneg (hw i) (le_min (sq_nonneg _) (sq_nonneg _))
    · exact le_rfl
  · intro i _
    split
    · exact mul_nonneg (hw i) ((sq_nonneg (f i)).trans (le_max_left _ _))
    · exact le_rfl
  · intro i _
    by_cases hi : gate i = true
    · simp only [hi, ↓reduceIte]
      rcases le_total ((f i) ^ 2) ((g i) ^ 2) with h | h
      · rw [min_eq_left h, max_eq_right h]
        ring_nf
        exact le_rfl
      · rw [min_eq_right h, max_eq_left h]
        ring_nf
        exact le_rfl
    · simp [hi]

theorem gatedCorrelation_sq_le_min_quadratic (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedCorrelation w f g gate ^ 2 ≤
      gatedMinimum w f g gate *
        (2 * quadraticMass w f g - gatedMinimum w f g gate) := by
  have hmax := gatedMinimum_add_maximum_le w f g gate hw
  have hmin := gatedMinimum_nonnegative w f g gate hw
  exact (gatedCorrelation_sq_le_min_mul_max w f g gate hw).trans
    (mul_le_mul_of_nonneg_left (by linarith) hmin)

/-- Sharp homogeneous Cheeger form. The expression under the square root
is nonnegative by the preceding proved inequality. -/
theorem gatedMinimum_cheeger (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    quadraticMass w f g -
        Real.sqrt (quadraticMass w f g ^ 2 - gatedCorrelation w f g gate ^ 2) ≤
      gatedMinimum w f g gate := by
  have h := gatedCorrelation_sq_le_min_quadratic w f g gate hw
  have hsq : (quadraticMass w f g - gatedMinimum w f g gate) ^ 2 ≤
      quadraticMass w f g ^ 2 - gatedCorrelation w f g gate ^ 2 := by
    nlinarith
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  linarith

/-- The near-perfect form suffices for alphabet-independent repetition.
The total squared mass may be at most one, rather than exactly one. -/
theorem gatedMinimum_near_one (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hmass : quadraticMass w f g ≤ 1)
    (hcorrelation : 1 - η ≤ gatedCorrelation w f g gate) :
    1 - Real.sqrt (2 * η) ≤ gatedMinimum w f g gate := by
  have hmin := gatedMinimum_nonnegative w f g gate hw
  have h := gatedCorrelation_sq_le_min_quadratic w f g gate hw
  have hcorr : 0 ≤ gatedCorrelation w f g gate := by linarith
  have hsqcorr : (1 - η) ^ 2 ≤ gatedCorrelation w f g gate ^ 2 := by
    nlinarith
  have hupper : gatedMinimum w f g gate *
      (2 * quadraticMass w f g - gatedMinimum w f g gate) ≤
      gatedMinimum w f g gate * (2 - gatedMinimum w f g gate) := by
    apply mul_le_mul_of_nonneg_left _ hmin
    linarith
  have hsq : (1 - gatedMinimum w f g gate) ^ 2 ≤ 2 * η := by
    nlinarith [sq_nonneg η]
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη)
  nlinarith [Real.sqrt_nonneg (2 * η)]

/-- Unit-mass form for the joint question-pair and auxiliary-coordinate law. -/
theorem gatedMinimum_unit_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hmass : quadraticMass w f g = 1) :
    1 - Real.sqrt (2 * (1 - gatedCorrelation w f g gate)) ≤
      gatedMinimum w f g gate := by
  have hc₀ := gatedCorrelation_nonnegative w f g gate hw hf hg
  have hc₁ := gatedCorrelation_le_mass w f g gate hw
  rw [hmass] at hc₁
  apply gatedMinimum_near_one w f g gate hw
  · linarith
  · linarith
  · exact hmass.le
  · linarith

end
end UniqueGamesTheorem.Repetition.Analytic

end

section

/-!
Scalar parameter selection for the v2 repetition rate.

These results concern powers of real numbers only. In particular, they do not
assert a parallel-repetition theorem for games. The exponent depends only on
the gap and the desired error; no alphabet or logical dimension occurs here.
-/

namespace UniqueGamesTheorem.Repetition

/-- The scalar rate appearing in the alphabet-independent repetition estimate. -/
noncomputable def dsRate (gap : ℝ) : ℝ := 1 - gap ^ 2 / 16

theorem dsRate_nonneg {gap : ℝ} (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1) :
    0 ≤ dsRate gap := by
  dsimp [dsRate]
  nlinarith

theorem dsRate_lt_one {gap : ℝ} (hgap : 0 < gap) : dsRate gap < 1 := by
  dsimp [dsRate]
  nlinarith [sq_pos_of_pos hgap]

/-- A scalar contraction admits a strictly positive exponent for every positive
target error. This lemma makes no assertion about any game value. -/
theorem exists_positive_power_lt {rate error : ℝ}
    (hrate₀ : 0 ≤ rate) (hrate₁ : rate < 1) (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ rate ^ n < error := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hrate₀ hrate₁
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds herror)).exists
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  calc
    rate ^ (n + 1) = rate ^ n * rate := pow_succ _ _
    _ ≤ rate ^ n := mul_le_of_le_one_right (pow_nonneg hrate₀ n) hrate₁.le
    _ < error := hn

/-- Select the repetition count before choosing any alphabet. -/
theorem exists_dsRate_pow_le {gap error : ℝ}
    (hgap₀ : 0 < gap) (hgap₁ : gap < 1) (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ dsRate gap ^ n ≤ error := by
  obtain ⟨n, hn, hbound⟩ := exists_positive_power_lt
    (dsRate_nonneg hgap₀.le hgap₁.le) (dsRate_lt_one hgap₀) herror
  exact ⟨n, hn, hbound.le⟩

theorem dsRate_one_div_eight_hundred :
    dsRate (1 / 800) = 1 - (1 : ℝ) / 10240000 := by
  norm_num [dsRate]

theorem dsRate_one_div_fifteen :
    dsRate (1 / 15) = 1 - (1 : ℝ) / 3600 := by
  norm_num [dsRate]

/-- The final soundness exponent depends only on `error`, even when the later
construction chooses its alphabet after this exponent. -/
theorem exists_final_repetition_count {error : ℝ} (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ (1 - (1 : ℝ) / 10240000) ^ n ≤ error := by
  simpa only [dsRate_one_div_eight_hundred] using
    exists_dsRate_pow_le (gap := (1 / 800 : ℝ)) (by norm_num) (by norm_num) herror

/-- The preliminary constant-gap specialization of the same scalar rate. -/
theorem exists_preliminary_repetition_count {error : ℝ} (herror : 0 < error) :
    ∃ n : ℕ, 1 ≤ n ∧ (1 - (1 : ℝ) / 3600) ^ n ≤ error := by
  simpa only [dsRate_one_div_fifteen] using
    exists_dsRate_pow_le (gap := (1 / 15 : ℝ)) (by norm_num) (by norm_num) herror

end UniqueGamesTheorem.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.AnalyticRateLemmas
section

namespace OAI

section

/-!
Elementary scalar estimates used to convert a collision-norm bound into the
alphabet-independent repetition rate. These statements concern real numbers;
they do not assume or assert any repetition theorem for games.
-/

namespace UniqueGamesTheorem.Repetition

/-- The squared DS expression loses at least one eighth of the squared gap. -/
theorem dsRatio_le_one_sub_gap_sq_div_eight {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1) :
    2 * Real.sqrt (1 - gap) / (2 - gap) ≤ 1 - gap ^ 2 / 8 := by
  let s := Real.sqrt (1 - gap)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = 1 - gap := Real.sq_sqrt (by linarith)
  have hs₁ : s ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hgap : gap = 1 - s ^ 2 := by linarith
  have hpoly : 0 ≤ s ^ 3 + 3 * s ^ 2 + 5 * s + 7 := by positivity
  have hcert := mul_nonneg (pow_nonneg (show 0 ≤ 1 - s by linarith) 3) hpoly
  change 2 * s / (2 - gap) ≤ 1 - gap ^ 2 / 8
  apply (div_le_iff₀ (show 0 < 2 - gap by linarith)).mpr
  rw [hgap]
  nlinarith only [hcert]

/-- Passing from a squared contraction to the designated scalar rate. -/
theorem le_dsRate_of_sq_le {gap c : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hc : c ^ 2 ≤ 1 - gap ^ 2 / 8) : c ≤ dsRate gap := by
  have hrate₀ := dsRate_nonneg hgap₀ hgap₁
  have hrate₂ : 1 - gap ^ 2 / 8 ≤ dsRate gap ^ 2 := by
    dsimp [dsRate]
    nlinarith only [sq_nonneg (gap ^ 2)]
  exact le_of_sq_le_sq (hc.trans hrate₂) hrate₀

/-- A squared DS bound implies the repetition rate directly. -/
theorem le_dsRate_of_sq_le_dsRatio {gap c : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hc : c ^ 2 ≤ 2 * Real.sqrt (1 - gap) / (2 - gap)) :
    c ≤ dsRate gap :=
  le_dsRate_of_sq_le hgap₀ hgap₁
    (hc.trans (dsRatio_le_one_sub_gap_sq_div_eight hgap₀ hgap₁))

/-- The full DS scalar expression lies below the repetition rate. -/
theorem sqrt_dsRatio_le_dsRate {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1) :
    Real.sqrt (2 * Real.sqrt (1 - gap) / (2 - gap)) ≤ dsRate gap := by
  apply le_dsRate_of_sq_le_dsRatio hgap₀ hgap₁
  have hden₀ : 0 ≤ 2 - gap := by linarith
  exact (Real.sq_sqrt (by positivity)).le

/-- The near-one rounding estimate forces a quadratic loss in the gap. -/
theorem gap_sq_div_eight_le_of_le_two_sqrt {gap η : ℝ}
    (hgap₀ : 0 ≤ gap) (hη₀ : 0 ≤ η)
    (hgap : gap ≤ 2 * Real.sqrt (2 * η)) : gap ^ 2 / 8 ≤ η := by
  have hs₀ := Real.sqrt_nonneg (2 * η)
  have hs₂ := Real.sq_sqrt (show 0 ≤ 2 * η by positivity)
  have hsq : gap ^ 2 ≤ (2 * Real.sqrt (2 * η)) ^ 2 :=
    (sq_le_sq₀ hgap₀ (by positivity)).mpr hgap
  nlinarith only [hs₂, hsq]

end UniqueGamesTheorem.Repetition

end

section

namespace UniqueGamesTheorem.Repetition

theorem sequence_le_power {r : ℝ} (hr : 0 ≤ r) (c : ℕ → ℝ)
    (hzero : c 0 ≤ 1) (hstep : ∀ n, c (n + 1) ≤ r * c n) :
    ∀ n, c n ≤ r ^ n := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
      calc
        c (n + 1) ≤ r * c n := hstep n
        _ ≤ r * r ^ n := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (n + 1) := by rw [pow_succ, mul_comm]

theorem squared_rate_le_dsRate_sq {gap : ℝ}
    (_hgap₀ : 0 ≤ gap) (_hgap₁ : gap ≤ 1) :
    1 - gap ^ 2 / 8 ≤ dsRate gap ^ 2 := by
  dsimp [dsRate]
  nlinarith only [sq_nonneg (gap ^ 2)]

theorem rate_of_squared_collision_recurrence {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (c v : ℕ → ℝ) (hzero : c 0 ≤ 1)
    (hstep : ∀ n, c (n + 1) ≤ (1 - gap ^ 2 / 8) * c n)
    (hvalue : ∀ n, v n ^ 2 ≤ c n) :
    ∀ n, v n ≤ dsRate gap ^ n := by
  have hr : 0 ≤ 1 - gap ^ 2 / 8 := by nlinarith
  have hpow := sequence_le_power hr c hzero hstep
  intro n
  apply le_of_sq_le_sq _ (pow_nonneg (dsRate_nonneg hgap₀ hgap₁) n)
  calc
    v n ^ 2 ≤ c n := hvalue n
    _ ≤ (1 - gap ^ 2 / 8) ^ n := hpow n
    _ ≤ (dsRate gap ^ 2) ^ n :=
      pow_le_pow_left₀ hr (squared_rate_le_dsRate_sq hgap₀ hgap₁) n
    _ = (dsRate gap ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end UniqueGamesTheorem.Repetition

end

section

/-!
Projection constraints and independent products on the existing classical game
API. A strategy receives only its own full question, even in a product game.
The projection property is an actual uniqueness property of the acceptance
predicate; it is not a premise asserting a repetition bound.
-/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

/-- The left answer determines at most one accepting right answer. Partial
projection predicates are included, as are total projection maps. -/
def IsProjection (G : Game Q₁ Q₂ A₁ A₂) : Prop :=
  ∀ x y a b b', G.accepts x y a b = true →
    G.accepts x y a b' = true → b = b'

theorem IsProjection.of_accepts_iff (G : Game Q₁ Q₂ A₁ A₂)
    (project : Q₁ → Q₂ → A₁ → A₂)
    (h : ∀ x y a b, G.accepts x y a b = true ↔ project x y a = b) :
    IsProjection G := by
  intro x y a b b' hb hb'
  exact ((h x y a b).mp hb).symm.trans ((h x y a b').mp hb')

/-- Parallel repetition preserves projection constraints, including at n = 0.
There is no restriction that a repeated strategy act coordinatewise. -/
theorem IsProjection.repetition {G : Game Q₁ Q₂ A₁ A₂}
    (hG : IsProjection G) (n : Nat) : IsProjection (G.repetition n) := by
  intro x y a b b' hb hb'
  have h₁ := (G.repetition_accepts_iff n x y a b).mp hb
  have h₂ := (G.repetition_accepts_iff n x y a b').mp hb'
  funext i
  exact hG (x i) (y i) (a i) (b i) (b' i) (h₁ i) (h₂ i)

/-- Total projection maps give ordinary finite classical games. Question
weights may be arbitrary nonnegative real weights summing to one. -/
def ofProjection (questions : FiniteDistribution (Q₁ × Q₂))
    (project : Q₁ → Q₂ → A₁ → A₂) : Game Q₁ Q₂ A₁ A₂ := by
  classical
  exact { questions := questions, accepts := fun x y a b => decide (project x y a = b) }

@[simp] theorem ofProjection_accepts_iff
    (questions : FiniteDistribution (Q₁ × Q₂))
    (project : Q₁ → Q₂ → A₁ → A₂) (x : Q₁) (y : Q₂) (a : A₁) (b : A₂) :
    (ofProjection questions project).accepts x y a b = true ↔ project x y a = b := by
  classical
  simp [ofProjection]

theorem ofProjection_isProjection (questions : FiniteDistribution (Q₁ × Q₂))
    (project : Q₁ → Q₂ → A₁ → A₂) : IsProjection (ofProjection questions project) :=
  IsProjection.of_accepts_iff _ project (ofProjection_accepts_iff questions project)

/-- Regroup independently sampled question pairs into the two local questions. -/
def productQuestionEquiv :
    ((Q₁ × Q₂) × (R₁ × R₂)) ≃ ((Q₁ × R₁) × (Q₂ × R₂)) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent conjunction product. Each answer may depend on the full local
pair of questions; locality is inherited from `Game` and `Strategy`. -/
def product (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂) :
    Game (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂) where
  questions := (G.questions.product H.questions).transport productQuestionEquiv
  accepts x y a b := G.accepts x.1 y.1 a.1 b.1 && H.accepts x.2 y.2 a.2 b.2

@[simp] theorem product_question_weight
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (q : (Q₁ × R₁) × (Q₂ × R₂)) :
    (product G H).questions.weight q =
      G.questions.weight (q.1.1, q.2.1) * H.questions.weight (q.1.2, q.2.2) := rfl

@[simp] theorem product_accepts_iff
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (x : Q₁ × R₁) (y : Q₂ × R₂) (a : A₁ × B₁) (b : A₂ × B₂) :
    (product G H).accepts x y a b = true ↔
      G.accepts x.1 y.1 a.1 b.1 = true ∧ H.accepts x.2 y.2 a.2 b.2 = true := by
  simp [product]

theorem IsProjection.product {G : Game Q₁ Q₂ A₁ A₂} {H : Game R₁ R₂ B₁ B₂}
    (hG : IsProjection G) (hH : IsProjection H) : IsProjection (product G H) := by
  intro x y a b b' hb hb'
  have h₁ := (product_accepts_iff G H x y a b).mp hb
  have h₂ := (product_accepts_iff G H x y a b').mp hb'
  exact Prod.ext (hG _ _ _ _ _ h₁.1 h₂.1) (hH _ _ _ _ _ h₁.2 h₂.2)

def productStrategy (s : Strategy Q₁ Q₂ A₁ A₂) (t : Strategy R₁ R₂ B₁ B₂) :
    Strategy (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂) :=
  (fun q => (s.1 q.1, t.1 q.2), fun q => (s.2 q.1, t.2 q.2))

/-- The independent product of two strategies has exactly multiplicative
success. This gives a lower bound for the maximum, not a decay upper bound. -/
theorem success_productStrategy (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (s : Strategy Q₁ Q₂ A₁ A₂) (t : Strategy R₁ R₂ B₁ B₂) :
    (product G H).success (productStrategy s t) = G.success s * H.success t := by
  unfold Game.success
  change ((G.questions.product H.questions).transport productQuestionEquiv).probability _ = _
  rw [FiniteDistribution.probability_transport]
  change (G.questions.product H.questions).probability
    (fun q => G.wins s q.1 && H.wins t q.2) = _
  simp only [FiniteDistribution.probability, FiniteDistribution.product]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  by_cases hq : G.wins s q = true <;>
    by_cases hr : H.wins t r = true <;> simp [hq, hr]

theorem mul_value_le_product_value [Nonempty A₁] [Nonempty A₂]
    [Nonempty B₁] [Nonempty B₂]
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂) :
    G.value * H.value ≤ (product G H).value := by
  obtain ⟨s, hs⟩ := G.exists_optimal_strategy
  obtain ⟨t, ht⟩ := H.exists_optimal_strategy
  rw [← hs, ← ht, ← success_productStrategy]
  exact (product G H).success_le_value (productStrategy s t)

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.MixtureLemmas
section

namespace OAI

section

/-! Finite shared randomness is an actual convex mixture of distributions. -/

namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution

open scoped BigOperators
noncomputable section

variable {Seed Ω : Type*} [Fintype Seed] [Fintype Ω]

def mixture (seedLaw : FiniteDistribution Seed)
    (laws : Seed → FiniteDistribution Ω) : FiniteDistribution Ω where
  weight x := ∑ seed, seedLaw.weight seed * (laws seed).weight x
  nonnegative x := Finset.sum_nonneg fun seed _ =>
    mul_nonneg (seedLaw.nonnegative seed) ((laws seed).nonnegative x)
  normalized := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (laws _).normalized, mul_one]
    exact seedLaw.normalized

theorem probability_mixture (seedLaw : FiniteDistribution Seed)
    (laws : Seed → FiniteDistribution Ω) (event : Ω → Bool) :
    (seedLaw.mixture laws).probability event =
      ∑ seed, seedLaw.weight seed * (laws seed).probability event := by
  unfold probability mixture
  calc
    _ = ∑ x, ∑ seed,
        seedLaw.weight seed * (if event x then (laws seed).weight x else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      cases event x <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro seed _
      rw [Finset.mul_sum]

theorem probability_mixture_le (seedLaw : FiniteDistribution Seed)
    (laws : Seed → FiniteDistribution Ω) (event : Ω → Bool) (bound : ℝ)
    (h : ∀ seed, (laws seed).probability event ≤ bound) :
    (seedLaw.mixture laws).probability event ≤ bound := by
  rw [probability_mixture]
  calc
    _ ≤ ∑ seed, seedLaw.weight seed * bound :=
      Finset.sum_le_sum fun seed _ =>
        mul_le_mul_of_nonneg_left (h seed) (seedLaw.nonnegative seed)
    _ = bound := by rw [← Finset.sum_mul, seedLaw.normalized, one_mul]

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

section

/-! Exact finite total variation and its event-probability bound. -/

namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution

open scoped BigOperators
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def totalVariation (μ ν : FiniteDistribution Ω) : ℝ :=
  (∑ x, |μ.weight x - ν.weight x|) / 2

theorem totalVariation_nonnegative (μ ν : FiniteDistribution Ω) :
    0 ≤ μ.totalVariation ν :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem totalVariation_comm (μ ν : FiniteDistribution Ω) :
    μ.totalVariation ν = ν.totalVariation μ := by
  unfold totalVariation
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact abs_sub_comm _ _

/-- A one-sided event difference is bounded by half the total absolute mass
difference. Normalization is used; the full absolute-mass sum would lose a
factor of two needed in the repetition argument. -/
theorem probability_sub_le_totalVariation (μ ν : FiniteDistribution Ω)
    (event : Ω → Bool) :
    μ.probability event - ν.probability event ≤ μ.totalVariation ν := by
  have pointwise (x : Ω) :
      2 * ((if event x then μ.weight x else 0) -
        (if event x then ν.weight x else 0)) ≤
      |μ.weight x - ν.weight x| + (μ.weight x - ν.weight x) := by
    have h₁ := le_abs_self (μ.weight x - ν.weight x)
    have h₂ := neg_le_abs (μ.weight x - ν.weight x)
    cases event x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have summed := Finset.sum_le_sum (s := Finset.univ) fun x _ => pointwise x
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    μ.normalized, ν.normalized, sub_self, add_zero] at summed
  unfold probability totalVariation
  linarith

theorem probability_abs_sub_le_totalVariation (μ ν : FiniteDistribution Ω)
    (event : Ω → Bool) :
    |μ.probability event - ν.probability event| ≤ μ.totalVariation ν := by
  apply abs_le.mpr
  constructor
  · have h := ν.probability_sub_le_totalVariation μ event
    rw [totalVariation_comm] at h
    linarith
  · exact μ.probability_sub_le_totalVariation ν event

theorem probability_le_add_totalVariation (μ ν : FiniteDistribution Ω)
    (event : Ω → Bool) :
    μ.probability event ≤ ν.probability event + μ.totalVariation ν := by
  have h := μ.probability_sub_le_totalVariation ν event
  linarith

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.Conditioning
section

namespace OAI

section

/-!
Conditioning of actual finite distributions and the selected-coordinate chain
rule used in parallel repetition. A normalized conditional distribution is only
constructed when the conditioning event has strictly positive probability.
-/

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

noncomputable section

namespace FiniteDistribution

variable {Ω : Type*} [Fintype Ω]

def condition (μ : FiniteDistribution Ω) (given : Ω → Bool)
    (positive : 0 < μ.probability given) : FiniteDistribution Ω where
  weight x := if given x then μ.weight x / μ.probability given else 0
  nonnegative x := by
    split
    · exact div_nonneg (μ.nonnegative x) positive.le
    · exact le_rfl
  normalized := by
    calc
      _ = (∑ x, if given x then μ.weight x else 0) / μ.probability given := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : given x = true <;> simp [hx]
      _ = 1 := div_self (ne_of_gt positive)

theorem probability_condition (μ : FiniteDistribution Ω) (given event : Ω → Bool)
    (positive : 0 < μ.probability given) :
    (μ.condition given positive).probability event =
      μ.probability (fun x => given x && event x) / μ.probability given := by
  simp only [probability, condition, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hg : given x = true <;> by_cases he : event x = true <;> simp [hg, he]

theorem probability_inter_eq_mul_conditional (μ : FiniteDistribution Ω)
    (given event : Ω → Bool) (positive : 0 < μ.probability given) :
    μ.probability (fun x => given x && event x) =
      μ.probability given * (μ.condition given positive).probability event := by
  have h := (eq_div_iff (ne_of_gt positive)).mp
    (μ.probability_condition given event positive)
  simpa only [mul_comm] using h.symm

theorem probability_and_le_left (μ : FiniteDistribution Ω) (event event' : Ω → Bool) :
    μ.probability (fun x => event x && event' x) ≤ μ.probability event := by
  apply μ.probability_mono
  intro x hx
  have h : event x = true ∧ event' x = true := by simpa using hx
  exact h.1

theorem probability_and_le_right (μ : FiniteDistribution Ω) (event event' : Ω → Bool) :
    μ.probability (fun x => event x && event' x) ≤ μ.probability event' := by
  apply μ.probability_mono
  intro x hx
  have h : event x = true ∧ event' x = true := by simpa using hx
  exact h.2

theorem probability_and_eq_zero_of_probability_eq_zero (μ : FiniteDistribution Ω)
    (given event : Ω → Bool) (zero : μ.probability given = 0) :
    μ.probability (fun x => given x && event x) = 0 := by
  apply le_antisymm
  · exact (μ.probability_and_le_left given event).trans_eq zero
  · exact μ.probability_nonnegative _

@[simp] theorem probability_condition_given (μ : FiniteDistribution Ω)
    (given : Ω → Bool) (positive : 0 < μ.probability given) :
    (μ.condition given positive).probability given = 1 := by
  rw [μ.probability_condition]
  simpa only [Bool.and_self] using div_self (ne_of_gt positive)

end FiniteDistribution

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  {n : Nat}

theorem selectedWins_insert (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) (coordinate : Fin n) :
    G.selectedWins strategy (insert coordinate selected) =
      fun questions =>
        G.selectedWins strategy selected questions && G.coordinateWin strategy coordinate questions := by
  classical
  funext questions
  apply Bool.eq_iff_iff.mpr
  simp [selectedWins, and_comm]

def selectedSuccess (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) : ℝ :=
  (G.repetition n).questions.probability (G.selectedWins strategy selected)

theorem selectedSuccess_nonnegative (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) : 0 ≤ G.selectedSuccess strategy selected :=
  (G.repetition n).questions.probability_nonnegative _

theorem selectedSuccess_le_one (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) : G.selectedSuccess strategy selected ≤ 1 :=
  (G.repetition n).questions.probability_le_one _

@[simp] theorem selectedSuccess_empty (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    G.selectedSuccess strategy ∅ = 1 := by
  have h : G.selectedWins strategy ∅ = fun _ => true :=
    funext (G.selectedWins_empty strategy)
  rw [selectedSuccess, h, FiniteDistribution.probability_true]

theorem selectedSuccess_univ (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    G.selectedSuccess strategy Finset.univ = (G.repetition n).success strategy := by
  rw [selectedSuccess, G.selectedWins_univ]
  rfl

theorem selectedSuccess_antitone (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    Antitone (G.selectedSuccess strategy) := by
  intro selected selected' h
  exact G.selectedWins_mono strategy h

theorem selectedSuccess_insert (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) (coordinate : Fin n)
    (positive : 0 < G.selectedSuccess strategy selected) :
    G.selectedSuccess strategy (insert coordinate selected) =
      G.selectedSuccess strategy selected *
        ((G.repetition n).questions.condition (G.selectedWins strategy selected) positive).probability
          (G.coordinateWin strategy coordinate) := by
  unfold selectedSuccess
  rw [G.selectedWins_insert]
  exact (G.repetition n).questions.probability_inter_eq_mul_conditional _ _ positive

theorem selectedSuccess_insert_eq_zero (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (selected : Finset (Fin n)) (coordinate : Fin n)
    (zero : G.selectedSuccess strategy selected = 0) :
    G.selectedSuccess strategy (insert coordinate selected) = 0 := by
  apply le_antisymm
  · exact (G.selectedSuccess_antitone strategy (Finset.subset_insert coordinate selected)).trans_eq zero
  · exact G.selectedSuccess_nonnegative _ _

end Game

end

end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.SamplingLemmas
section

namespace OAI

section

/-!
Exact finite sampling laws used to identify verifier distributions with repeated
game question laws. These are finite sum/product identities, not independence
assumptions about an unspecified distribution.
-/

namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution
open scoped BigOperators
noncomputable section

theorem iid_pushforward {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteDistribution Ω) (f : Ω → Γ) (n : Nat) :
    (μ.pushforward f).iid n =
      (μ.iid n).pushforward (fun answers i => f (answers i)) := by
  classical
  apply eq_of_weight_eq
  intro y
  simp only [iid, pushforward]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f (x i)) = y
  · have hp : ∀ i, f (x i) = y i := congrFun h
    simp [hp]
  · have hn : ¬ ∀ i, f (x i) = y i := fun hp => h (funext hp)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hp0 : (∏ x_1, if f (x x_1) = y x_1 then μ.weight (x x_1) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp [h, hp0]

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteDistribution Ω where
  weight _ := 1 / (Fintype.card Ω : ℝ)
  nonnegative _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  normalized := by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hn

theorem iid_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (n : Nat) :
    (uniform Ω).iid n = uniform (Fin n → Ω) := by
  classical
  apply eq_of_weight_eq
  intro x
  simp [iid, uniform, Nat.cast_pow, one_div]

theorem expectation_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (uniform Ω).expectation f = (∑ x, f x) / (Fintype.card Ω : ℝ) := by
  unfold expectation uniform
  rw [← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

section

/-!
Coordinate reindexing for actual finite distributions and repeated games.
The joint questions are iid across coordinates; coordinate-success events
need not be independent. Strategies permute each player's local questions
and answers, so the resulting strategies remain local.
-/

noncomputable section

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

namespace FiniteDistribution

def reindexEquiv {ι κ Ω : Type*} (e : κ ≃ ι) : (ι → Ω) ≃ (κ → Ω) where
  toFun f := f ∘ e
  invFun g := g ∘ e.symm
  left_inv f := by funext i; simp
  right_inv g := by funext i; simp

theorem pushforward_equiv {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteDistribution Ω) (e : Ω ≃ Γ) :
    μ.pushforward e = μ.transport e := by
  classical
  apply eq_of_weight_eq
  intro y
  simp only [pushforward, transport]
  have he : ∀ x : Ω, (e x = y) = (x = e.symm y) := by
    intro x
    apply propext
    constructor
    · intro h
      simpa using congrArg e.symm h
    · intro h
      rw [h, e.apply_symm_apply]
  simp_rw [he]
  simp

theorem table_const_reindex {ι κ Ω : Type*}
    [Fintype ι] [Fintype κ] [Fintype Ω] [DecidableEq ι] [DecidableEq κ]
    (μ : FiniteDistribution Ω) (e : κ ≃ ι) :
    (table (fun _ : ι => μ)).pushforward (fun f => f ∘ e) =
      table (fun _ : κ => μ) := by
  classical
  change (table (fun _ : ι => μ)).pushforward (reindexEquiv e) = _
  rw [pushforward_equiv]
  apply eq_of_weight_eq
  intro g
  change (∏ i : ι, μ.weight (g (e.symm i))) = ∏ k : κ, μ.weight (g k)
  exact e.symm.prod_comp (fun k => μ.weight (g k))

theorem iid_reindex {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) {n m : Nat} (e : Fin m ≃ Fin n) :
    (μ.iid n).pushforward (fun f => f ∘ e) = μ.iid m := by
  classical
  change (μ.iid n).pushforward (reindexEquiv e) = _
  rw [pushforward_equiv]
  apply eq_of_weight_eq
  intro g
  change (∏ i : Fin n, μ.weight (g (e.symm i))) = ∏ k : Fin m, μ.weight (g k)
  exact e.symm.prod_comp (fun k => μ.weight (g k))

/-- Weighted finite change of variables; no independence hypothesis. -/
theorem probability_reindex_of_weight {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ) (e : Ω ≃ Γ)
    (hweight : ∀ x, ν.weight (e x) = μ.weight x) (event : Γ → Bool) :
    ν.probability event = μ.probability (fun x => event (e x)) := by
  classical
  change (∑ y, if event y then ν.weight y else 0) =
    ∑ x, if event (e x) then μ.weight x else 0
  rw [← e.sum_comp (fun y => if event y then ν.weight y else 0)]
  apply Finset.sum_congr rfl
  intro x _
  rw [hweight]

end FiniteDistribution

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
variable [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def questionReindexEquiv {n m : Nat} (e : Fin m ≃ Fin n) :
    ((Fin n → Q₁) × (Fin n → Q₂)) ≃ ((Fin m → Q₁) × (Fin m → Q₂)) :=
  Equiv.prodCongr (FiniteDistribution.reindexEquiv e)
    (FiniteDistribution.reindexEquiv e)

/-- Each player only permutes that player's own questions and answers. -/
def reindexStrategy {n m : Nat} (e : Fin m ≃ Fin n)
    (s : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    Strategy (Fin m → Q₁) (Fin m → Q₂) (Fin m → A₁) (Fin m → A₂) :=
  (fun x i => s.1 (x ∘ e.symm) (e i),
   fun y i => s.2 (y ∘ e.symm) (e i))

/-- Simultaneous coordinate permutation preserves the actual joint question weight. -/
theorem repetition_question_weight_reindex (G : Game Q₁ Q₂ A₁ A₂)
    {n m : Nat} (e : Fin m ≃ Fin n)
    (q : (Fin n → Q₁) × (Fin n → Q₂)) :
    (G.repetition m).questions.weight (questionReindexEquiv e q) =
      (G.repetition n).questions.weight q := by
  classical
  rw [repetition_question_weight, repetition_question_weight]
  change (∏ i : Fin m, G.questions.weight (q.1 (e i), q.2 (e i))) =
    ∏ j : Fin n, G.questions.weight (q.1 j, q.2 j)
  exact e.prod_comp (fun j => G.questions.weight (q.1 j, q.2 j))

theorem repetition_questions_reindex (G : Game Q₁ Q₂ A₁ A₂)
    {n m : Nat} (e : Fin m ≃ Fin n) :
    (G.repetition n).questions.pushforward (questionReindexEquiv e) =
      (G.repetition m).questions := by
  classical
  rw [FiniteDistribution.pushforward_equiv]
  apply FiniteDistribution.eq_of_weight_eq
  intro q
  change (G.repetition n).questions.weight ((questionReindexEquiv e).symm q) =
    (G.repetition m).questions.weight q
  have h := repetition_question_weight_reindex G e ((questionReindexEquiv e).symm q)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- Coordinate successes transform pointwise; they are not assumed independent. -/
theorem coordinateWin_reindex (G : Game Q₁ Q₂ A₁ A₂)
    {n m : Nat} (e : Fin m ≃ Fin n)
    (s : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (i : Fin m) (q : (Fin n → Q₁) × (Fin n → Q₂)) :
    G.coordinateWin (reindexStrategy e s) i (questionReindexEquiv e q) =
      G.coordinateWin s (e i) q := by
  have h₁ : (fun j : Fin n => q.1 (e (e.symm j))) = q.1 := by
    funext j
    rw [e.apply_symm_apply]
  have h₂ : (fun j : Fin n => q.2 (e (e.symm j))) = q.2 := by
    funext j
    rw [e.apply_symm_apply]
  change G.accepts (q.1 (e i)) (q.2 (e i))
      (s.1 (fun j => q.1 (e (e.symm j))) (e i))
      (s.2 (fun j => q.2 (e (e.symm j))) (e i)) =
    G.accepts (q.1 (e i)) (q.2 (e i)) (s.1 q.1 (e i)) (s.2 q.2 (e i))
  rw [h₁, h₂]

theorem selectedWins_reindex (G : Game Q₁ Q₂ A₁ A₂)
    {n m : Nat} (e : Fin m ≃ Fin n)
    (s : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (S : Finset (Fin m)) (q : (Fin n → Q₁) × (Fin n → Q₂)) :
    G.selectedWins (reindexStrategy e s) S (questionReindexEquiv e q) =
      G.selectedWins s (S.map e.toEmbedding) q := by
  classical
  unfold selectedWins
  congr 1
  apply propext
  constructor
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hw := h i hi
    rw [coordinateWin_reindex] at hw
    exact hw
  · intro h i hi
    rw [coordinateWin_reindex]
    exact h (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)

/-- The actual selected-success probability is invariant under the same relabeling. -/
theorem selectedSuccess_reindex (G : Game Q₁ Q₂ A₁ A₂)
    {n m : Nat} (e : Fin m ≃ Fin n)
    (s : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (S : Finset (Fin m)) :
    G.selectedSuccess (reindexStrategy e s) S =
      G.selectedSuccess s (S.map e.toEmbedding) := by
  classical
  unfold selectedSuccess
  rw [FiniteDistribution.probability_reindex_of_weight
    (G.repetition n).questions (G.repetition m).questions (questionReindexEquiv e)
    (repetition_question_weight_reindex G e)]
  congr 1
  funext q
  exact selectedWins_reindex G e s S q

/-- Full repetition success is a special case, including zero repetitions. -/
theorem repetition_success_reindex (G : Game Q₁ Q₂ A₁ A₂)
    {n m : Nat} (e : Fin m ≃ Fin n)
    (s : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    (G.repetition m).success (reindexStrategy e s) =
      (G.repetition n).success s := by
  classical
  have huniv : (Finset.univ : Finset (Fin m)).map e.toEmbedding = Finset.univ := by
    ext j
    constructor
    · intro _
      exact Finset.mem_univ j
    · intro _
      exact Finset.mem_map.mpr ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩
  have h := selectedSuccess_reindex G e s Finset.univ
  rw [huniv, selectedSuccess_univ, selectedSuccess_univ] at h
  exact h

end Game
end UniqueGamesTheorem.Foundations.Games

end

end

section

/-!
Finite real probability vectors and information inequalities.

`relativeEntropy` uses the natural logarithm and a real-valued finite sum.
Its theorems require support containment, so a positive numerator is never
silently assigned finite divergence against a zero denominator.
-/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α : Type*} [Fintype α]

def IsProbability (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def SupportedBy (p q : α → ℝ) : Prop := ∀ a, p a ≠ 0 → q a ≠ 0

noncomputable def relativeEntropy (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

noncomputable def totalVariation (p q : α → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

noncomputable def posterior (p w : α → ℝ) (z : ℝ) : α → ℝ :=
  fun a => p a * w a / z

theorem posterior_isProbability (p w : α → ℝ) (hp : IsProbability p)
    (hw : ∀ a, 0 ≤ w a) {z : ℝ} (hz : 0 < z)
    (hmass : ∑ a, p a * w a = z) : IsProbability (posterior p w z) := by
  constructor
  · intro a
    exact div_nonneg (mul_nonneg (hp.1 a) (hw a)) hz.le
  · simp only [posterior, div_eq_mul_inv, ← Finset.sum_mul, hmass,
      mul_inv_cancel₀ hz.ne']

omit [Fintype α] in
theorem posterior_supportedBy (p w : α → ℝ) (z : ℝ) :
    SupportedBy (posterior p w z) p := by
  intro a ha hp
  exact ha (by simp [posterior, hp])

theorem mul_log_div_ge_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  have hm := mul_le_mul_of_nonneg_left h hx.le
  have he : x * (1 - (x / y)⁻¹) = x - y := by
    field_simp [hx.ne', hy.ne']
  rwa [he] at hm

theorem relativeEntropy_nonneg (p q : α → ℝ) (hp : IsProbability p)
    (hq : IsProbability q) (hs : SupportedBy p q) : 0 ≤ relativeEntropy p q := by
  have hpoint : ∀ a, p a - q a ≤ p a * Real.log (p a / q a) := by
    intro a
    by_cases hpa : p a = 0
    · simp only [hpa, zero_sub, zero_div, zero_mul]
      exact neg_nonpos.mpr (hq.1 a)
    · exact mul_log_div_ge_sub (lt_of_le_of_ne (hp.1 a) (Ne.symm hpa))
        (lt_of_le_of_ne (hq.1 a) (Ne.symm (hs a hpa)))
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => hpoint a)
  simpa [relativeEntropy, Finset.sum_sub_distrib, hp.2, hq.2] using hsum

theorem posterior_relativeEntropy_le (p w : α → ℝ) (hp : IsProbability p)
    (hw : ∀ a, 0 ≤ w a) (hw_one : ∀ a, w a ≤ 1) {z : ℝ} (hz : 0 < z)
    (hmass : ∑ a, p a * w a = z) :
    relativeEntropy (posterior p w z) p ≤ Real.log (1 / z) := by
  have hpost := posterior_isProbability p w hp hw hz hmass
  have hpoint : ∀ a, posterior p w z a * Real.log (posterior p w z a / p a) ≤
      posterior p w z a * Real.log (1 / z) := by
    intro a
    by_cases hpa : posterior p w z a = 0
    · simp [hpa]
    have hpne := posterior_supportedBy p w z a hpa
    have hppos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpne)
    have hpostpos : 0 < posterior p w z a :=
      lt_of_le_of_ne (hpost.1 a) (Ne.symm hpa)
    have hr : posterior p w z a / p a = w a / z := by
      dsimp [posterior]
      field_simp [hpne, hz.ne']
    apply mul_le_mul_of_nonneg_left _ (hpost.1 a)
    apply Real.log_le_log (div_pos hpostpos hppos)
    rw [hr]
    exact div_le_div_of_nonneg_right (hw_one a) hz.le
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => hpoint a)
  simpa only [relativeEntropy, ← Finset.sum_mul, hpost.2, one_mul] using hsum

theorem totalVariation_nonneg (p q : α → ℝ) : 0 ≤ totalVariation p q := by
  exact div_nonneg (Finset.sum_nonneg (fun a _ => abs_nonneg (p a - q a))) (by norm_num)

theorem totalVariation_symm (p q : α → ℝ) : totalVariation p q = totalVariation q p := by
  simp only [totalVariation, abs_sub_comm]

theorem totalVariation_le_one (p q : α → ℝ) (hp : IsProbability p)
    (hq : IsProbability q) : totalVariation p q ≤ 1 := by
  have hpoint : ∀ a, |p a - q a| ≤ p a + q a := by
    intro a
    rw [abs_le]
    constructor <;> linarith [hp.1 a, hq.1 a]
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => hpoint a)
  simp only [Finset.sum_add_distrib, hp.2, hq.2] at hsum
  dsimp [totalVariation]
  linarith

theorem le_binaryLog_of_le_log {r x : ℝ} (hr : 0 ≤ r) (h : r ≤ Real.log x) :
    r ≤ Real.log x / Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwo_one : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at ht ⊢
    exact ht
  apply (le_div_iff₀ htwo).2
  exact (mul_le_mul_of_nonneg_left htwo_one hr).trans (by simpa using h)

/-- Finite weighted Cauchy–Schwarz for probability weights. The summands
need not be nonnegative. -/
theorem weighted_sum_sq_le (w x : α → ℝ) (hw : IsProbability w) :
    (∑ a, w a * x a)^2 ≤ ∑ a, w a * (x a)^2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * x a)
  have hfirst : ∀ a, Real.sqrt (w a) * (Real.sqrt (w a) * x a) = w a * x a := by
    intro a
    rw [← mul_assoc, Real.mul_self_sqrt (hw.1 a)]
  have hsecond : ∀ a, (Real.sqrt (w a) * x a)^2 = w a * (x a)^2 := by
    intro a
    rw [mul_pow, Real.sq_sqrt (hw.1 a)]
  simpa only [hfirst, hsecond, Real.sq_sqrt (hw.1 _), hw.2, one_mul] using hcs

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Finite product-reference entropy decomposition, including zero-probability fibers. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def firstMarginal (p : α × β → ℝ) (a : α) : ℝ := ∑ b, p (a, b)

noncomputable def secondMarginal (p : α × β → ℝ) (b : β) : ℝ := ∑ a, p (a, b)

def product (p : α → ℝ) (q : β → ℝ) : α × β → ℝ := fun ab => p ab.1 * q ab.2

theorem firstMarginal_isProbability (p : α × β → ℝ) (hp : IsProbability p) :
    IsProbability (firstMarginal p) := by
  constructor
  · intro a
    exact Finset.sum_nonneg (fun b _ => hp.1 (a, b))
  · simpa only [firstMarginal, Fintype.sum_prod_type] using hp.2

theorem secondMarginal_isProbability (p : α × β → ℝ) (hp : IsProbability p) :
    IsProbability (secondMarginal p) := by
  constructor
  · intro b
    exact Finset.sum_nonneg (fun a _ => hp.1 (a, b))
  · change (∑ b, ∑ a, p (a, b)) = 1
    rw [Finset.sum_comm]
    exact (firstMarginal_isProbability p hp).2

theorem product_isProbability (p : α → ℝ) (q : β → ℝ)
    (hp : IsProbability p) (hq : IsProbability q) : IsProbability (product p q) := by
  constructor
  · intro ab
    exact mul_nonneg (hp.1 ab.1) (hq.1 ab.2)
  · simp only [product, Fintype.sum_prod_type, ← Finset.mul_sum, hq.2, mul_one, hp.2]

theorem point_le_firstMarginal (p : α × β → ℝ) (hp : IsProbability p) (a : α) (b : β) :
    p (a, b) ≤ firstMarginal p a := by
  classical
  exact Finset.single_le_sum (fun b _ => hp.1 (a, b)) (Finset.mem_univ b)

theorem point_le_secondMarginal (p : α × β → ℝ) (hp : IsProbability p) (a : α) (b : β) :
    p (a, b) ≤ secondMarginal p b := by
  classical
  exact Finset.single_le_sum (fun a _ => hp.1 (a, b)) (Finset.mem_univ a)

theorem joint_supportedBy_product_marginals (p : α × β → ℝ) (hp : IsProbability p) :
    SupportedBy p (product (firstMarginal p) (secondMarginal p)) := by
  intro ab hpne
  have hpos : 0 < p ab := lt_of_le_of_ne (hp.1 ab) (Ne.symm hpne)
  exact mul_ne_zero
    (ne_of_gt (hpos.trans_le (point_le_firstMarginal p hp ab.1 ab.2)))
    (ne_of_gt (hpos.trans_le (point_le_secondMarginal p hp ab.1 ab.2)))

theorem relativeEntropy_product_reference (p : α × β → ℝ) (u : α → ℝ) (v : β → ℝ)
    (hp : IsProbability p) (_hu : IsProbability u) (_hv : IsProbability v)
    (hsu : SupportedBy (firstMarginal p) u) (hsv : SupportedBy (secondMarginal p) v) :
    relativeEntropy p (product u v) =
      relativeEntropy p (product (firstMarginal p) (secondMarginal p)) +
        relativeEntropy (firstMarginal p) u + relativeEntropy (secondMarginal p) v := by
  have hpoint : ∀ ab : α × β, p ab * Real.log (p ab / product u v ab) =
      p ab * Real.log (p ab / product (firstMarginal p) (secondMarginal p) ab) +
      p ab * Real.log (firstMarginal p ab.1 / u ab.1) +
      p ab * Real.log (secondMarginal p ab.2 / v ab.2) := by
    intro ab
    by_cases hzero : p ab = 0
    · simp [hzero]
    have hpos : 0 < p ab := lt_of_le_of_ne (hp.1 ab) (Ne.symm hzero)
    have hleft := ne_of_gt (hpos.trans_le (point_le_firstMarginal p hp ab.1 ab.2))
    have hright := ne_of_gt (hpos.trans_le (point_le_secondMarginal p hp ab.1 ab.2))
    have hune := hsu ab.1 hleft
    have hvne := hsv ab.2 hright
    simp only [product, Real.log_div hzero (mul_ne_zero hune hvne),
      Real.log_div hzero (mul_ne_zero hleft hright), Real.log_mul hune hvne,
      Real.log_mul hleft hright, Real.log_div hleft hune, Real.log_div hright hvne]
    ring
  have hleftSum : (∑ ab : α × β, p ab * Real.log (firstMarginal p ab.1 / u ab.1)) =
      relativeEntropy (firstMarginal p) u := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, relativeEntropy, firstMarginal]
  have hrightSum : (∑ ab : α × β, p ab * Real.log (secondMarginal p ab.2 / v ab.2)) =
      relativeEntropy (secondMarginal p) v := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, relativeEntropy, secondMarginal]
  unfold relativeEntropy
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hleftSum, hrightSum]
  rfl

theorem marginal_relativeEntropy_sum_le (p : α × β → ℝ) (u : α → ℝ) (v : β → ℝ)
    (hp : IsProbability p) (hu : IsProbability u) (hv : IsProbability v)
    (hsu : SupportedBy (firstMarginal p) u) (hsv : SupportedBy (secondMarginal p) v) :
    relativeEntropy (firstMarginal p) u + relativeEntropy (secondMarginal p) v ≤
      relativeEntropy p (product u v) := by
  rw [relativeEntropy_product_reference p u v hp hu hv hsu hsv]
  have hn := relativeEntropy_nonneg p (product (firstMarginal p) (secondMarginal p)) hp
    (product_isProbability _ _ (firstMarginal_isProbability p hp)
      (secondMarginal_isProbability p hp)) (joint_supportedBy_product_marginals p hp)
  linarith

end UniqueGamesTheorem.Foundations.Information

end

section

/-!
Conditional laws on finite spaces, with a normalized default on null rows.
The default remains a probability law when a new input law charges a row
that had zero probability in the original joint distribution.
-/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def conditionalKernel
    (p : α × β → ℝ) (fallback : β → ℝ) (a : α) (b : β) : ℝ := by
  classical
  exact if firstMarginal p a = 0 then fallback b
    else p (a, b) / firstMarginal p a

theorem conditionalKernel_isProbability
    (p : α × β → ℝ) (fallback : β → ℝ)
    (hp : IsProbability p) (hf : IsProbability fallback) (a : α) :
    IsProbability (conditionalKernel p fallback a) := by
  classical
  by_cases hm : firstMarginal p a = 0
  · simpa only [IsProbability, conditionalKernel, ite_eq_left hm] using hf
  · constructor
    · intro b
      simp only [conditionalKernel, ite_eq_right hm]
      exact div_nonneg (hp.1 (a, b))
        ((firstMarginal_isProbability p hp).1 a)
    · simp only [conditionalKernel, ite_eq_right hm, div_eq_mul_inv, ← Finset.sum_mul]
      change firstMarginal p a * (firstMarginal p a)⁻¹ = 1
      exact mul_inv_cancel₀ hm

theorem marginal_mul_conditionalKernel
    (p : α × β → ℝ) (fallback : β → ℝ)
    (hp : IsProbability p) (a : α) (b : β) :
    firstMarginal p a * conditionalKernel p fallback a b = p (a, b) := by
  classical
  by_cases hm : firstMarginal p a = 0
  · have hpoint := point_le_firstMarginal p hp a b
    rw [hm] at hpoint
    have hz : p (a, b) = 0 := le_antisymm hpoint (hp.1 (a, b))
    simp [conditionalKernel, hm, hz]
  · simp only [conditionalKernel, ite_eq_right hm]
    calc
      firstMarginal p a * (p (a, b) / firstMarginal p a)
          = p (a, b) *
              (firstMarginal p a / firstMarginal p a) := by ring
      _ = p (a, b) := by rw [div_self hm, mul_one]

theorem law_of_total_probability
    (p : α × β → ℝ) (fallback : β → ℝ)
    (hp : IsProbability p) (b : β) :
    (∑ a, firstMarginal p a * conditionalKernel p fallback a b) =
      secondMarginal p b := by
  simp only [marginal_mul_conditionalKernel p fallback hp, secondMarginal]

theorem kernelProduct_isProbability
    (r : α → ℝ) (k : α → β → ℝ)
    (hr : IsProbability r) (hk : ∀ a, IsProbability (k a)) :
    IsProbability (fun ab : α × β => r ab.1 * k ab.1 ab.2) := by
  constructor
  · intro ab
    exact mul_nonneg (hr.1 ab.1) ((hk ab.1).1 ab.2)
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum,
      (hk _).2, mul_one, hr.2]

theorem alternativeInput_conditionalProduct_isProbability
    (p : α × β → ℝ) (fallback : β → ℝ) (r : α → ℝ)
    (hp : IsProbability p) (hf : IsProbability fallback)
    (hr : IsProbability r) :
    IsProbability
      (fun ab : α × β => r ab.1 * conditionalKernel p fallback ab.1 ab.2) :=
  kernelProduct_isProbability r (conditionalKernel p fallback) hr
    (conditionalKernel_isProbability p fallback hp hf)

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Exact interfaces between the information vectors and finite game laws. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

theorem gameLaw_isProbability (μ : Games.FiniteDistribution α) : IsProbability μ.weight :=
  ⟨μ.nonnegative, μ.normalized⟩

def toGameLaw (p : α → ℝ) (hp : IsProbability p) : Games.FiniteDistribution α where
  weight := p
  nonnegative := hp.1
  normalized := hp.2

def gameLawEquiv : Games.FiniteDistribution α ≃ {p : α → ℝ // IsProbability p} where
  toFun μ := ⟨μ.weight, gameLaw_isProbability μ⟩
  invFun p := toGameLaw p.1 p.2
  left_inv μ := by cases μ; rfl
  right_inv p := by cases p; rfl

theorem totalVariation_gameLaw (μ ν : Games.FiniteDistribution α) :
    totalVariation μ.weight ν.weight = μ.totalVariation ν := rfl

noncomputable def gameConditionalKernel (μ : Games.FiniteDistribution (α × β))
    (fallback : Games.FiniteDistribution β) (a : α) : Games.FiniteDistribution β :=
  toGameLaw (conditionalKernel μ.weight fallback.weight a)
    (conditionalKernel_isProbability μ.weight fallback.weight
      (gameLaw_isProbability μ) (gameLaw_isProbability fallback) a)

theorem gameConditionalKernel_recombine (μ : Games.FiniteDistribution (α × β))
    (fallback : Games.FiniteDistribution β) (a : α) (b : β) :
    firstMarginal μ.weight a * (gameConditionalKernel μ fallback a).weight b =
      μ.weight (a, b) :=
  marginal_mul_conditionalKernel μ.weight fallback.weight (gameLaw_isProbability μ) a b

noncomputable def gameConditionalProduct (μ : Games.FiniteDistribution (α × β))
    (fallback : Games.FiniteDistribution β) (newInput : Games.FiniteDistribution α) :
    Games.FiniteDistribution (α × β) :=
  toGameLaw (fun ab => newInput.weight ab.1 * conditionalKernel μ.weight fallback.weight ab.1 ab.2)
    (alternativeInput_conditionalProduct_isProbability μ.weight fallback.weight newInput.weight
      (gameLaw_isProbability μ) (gameLaw_isProbability fallback) (gameLaw_isProbability newInput))

theorem gameConditionalProduct_weight (μ : Games.FiniteDistribution (α × β))
    (fallback : Games.FiniteDistribution β) (newInput : Games.FiniteDistribution α)
    (a : α) (b : β) :
    (gameConditionalProduct μ fallback newInput).weight (a, b) =
      newInput.weight a * (gameConditionalKernel μ fallback a).weight b := rfl

theorem gameCondition_weight (μ : Games.FiniteDistribution α) (event : α → Bool)
    (positive : 0 < μ.probability event) :
    (μ.condition event positive).weight =
      posterior μ.weight (fun a => if event a then 1 else 0) (μ.probability event) := by
  funext a
  cases he : event a <;> simp [Games.FiniteDistribution.condition, posterior, he]

theorem gameCondition_relativeEntropy_le (μ : Games.FiniteDistribution α) (event : α → Bool)
    (positive : 0 < μ.probability event) :
    relativeEntropy (μ.condition event positive).weight μ.weight ≤
      Real.log (1 / μ.probability event) := by
  rw [gameCondition_weight]
  apply posterior_relativeEntropy_le μ.weight (fun a => if event a then 1 else 0)
    (gameLaw_isProbability μ)
  · intro a
    cases event a <;> norm_num
  · intro a
    cases event a <;> norm_num
  · exact positive
  · unfold Games.FiniteDistribution.probability
    apply Finset.sum_congr rfl
    intro a _
    cases event a <;> simp

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Statistical distance under finite kernels and event restriction. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

theorem totalVariation_joint_common_weights (w : α → ℝ) (p q : α → β → ℝ)
    (hw : ∀ a, 0 ≤ w a) :
    totalVariation (fun ab : α × β => w ab.1 * p ab.1 ab.2)
      (fun ab : α × β => w ab.1 * q ab.1 ab.2) =
        ∑ a, w a * totalVariation (p a) (q a) := by
  have hpoint : ∀ a b, |w a * p a b - w a * q a b| = w a * |p a b - q a b| := by
    intro a b
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw a)]
  simp only [totalVariation, Fintype.sum_prod_type, hpoint, ← Finset.mul_sum,
    div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem totalVariation_joint_common_kernel (p q : α → ℝ) (k : α → β → ℝ)
    (hk : ∀ a, IsProbability (k a)) :
    totalVariation (fun ab : α × β => p ab.1 * k ab.1 ab.2)
      (fun ab : α × β => q ab.1 * k ab.1 ab.2) = totalVariation p q := by
  have hpoint : ∀ a b, |p a * k a b - q a * k a b| = |p a - q a| * k a b := by
    intro a b
    rw [← sub_mul, abs_mul, abs_of_nonneg ((hk a).1 b)]
  simp only [totalVariation, Fintype.sum_prod_type, hpoint, ← Finset.mul_sum,
    (hk _).2, mul_one]

theorem totalVariation_condition_le (p q : α → ℝ) (event : α → Prop)
    [DecidablePred event] {c : ℝ} (hc : 0 < c) :
    totalVariation (fun a => if event a then p a / c else 0)
      (fun a => if event a then q a / c else 0) ≤ totalVariation p q / c := by
  have hpoint : ∀ a, |(if event a then p a / c else 0) -
      (if event a then q a / c else 0)| ≤ |p a - q a| / c := by
    intro a
    by_cases he : event a
    · simp only [ite_eq_left he, ← sub_div, abs_div, abs_of_pos hc, le_refl]
    · simp only [ite_eq_right he, sub_self, abs_zero]
      exact div_nonneg (abs_nonneg _) hc.le
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => hpoint a)
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hsum
  have hd := div_le_div_of_nonneg_right hsum (show (0 : ℝ) ≤ 2 by norm_num)
  have hreorder : ((∑ a, |p a - q a|) * c⁻¹) / 2 =
      ((∑ a, |p a - q a|) / 2) / c := by ring
  rw [hreorder] at hd
  simpa only [totalVariation, div_eq_mul_inv] using hd

theorem weighted_coordinate_sum_sq_le
    (w : α → ℝ) (d : α → β → ℝ) (C : α → ℝ)
    (hw : IsProbability w)
    (hbudget : ∀ a, w a * (∑ b, d a b ^ 2) ≤ w a * C a) :
    (∑ b, ∑ a, w a * d a b)^2 ≤
      (Fintype.card β : ℝ) * (∑ a, w a * C a) := by
  have hv := Finset.sum_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset β)) =>
      weighted_sum_sq_le w (fun a => d a b) hw)
  have he :
      (∑ b, ∑ a, w a * d a b ^ 2) =
        ∑ a, w a * (∑ b, d a b ^ 2) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he] at hv
  have hb := Finset.sum_le_sum
    (fun a (_ : a ∈ (Finset.univ : Finset α)) => hbudget a)
  have hs := hv.trans hb
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset β)
    (fun b => ∑ a, w a * d a b) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  calc
    (∑ b, ∑ a, w a * d a b)^2
        ≤ (∑ b, (∑ a, w a * d a b)^2) *
            (Fintype.card β : ℝ) := hcs
    _ = (Fintype.card β : ℝ) *
          (∑ b, (∑ a, w a * d a b)^2) := mul_comm _ _
    _ ≤ (Fintype.card β : ℝ) * (∑ a, w a * C a) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Finite log-sum estimates, including the side-information entropy budget. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α : Type*} [Fintype α]

theorem normalize_isProbability (b : α → ℝ) (hb : ∀ a, 0 ≤ b a)
    {B : ℝ} (hB : 0 < B) (hmass : ∑ a, b a = B) :
    IsProbability (fun a => b a / B) := by
  constructor
  · intro a
    exact div_nonneg (hb a) hB.le
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, hmass, mul_inv_cancel₀ hB.ne']

theorem relativeEntropy_normalize_right (p b : α → ℝ) (hp : IsProbability p)
    (hs : SupportedBy p b) {B : ℝ} (hB : 0 < B) :
    relativeEntropy p (fun a => b a / B) = relativeEntropy p b + Real.log B := by
  have hpoint : ∀ a, p a * Real.log (p a / (b a / B)) =
      p a * Real.log (p a / b a) + p a * Real.log B := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa]
    have hbne := hs a hpa
    rw [Real.log_div hpa (div_ne_zero hbne hB.ne'), Real.log_div hbne hB.ne',
      Real.log_div hpa hbne]
    ring
  simp only [relativeEntropy, hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]

theorem neg_relativeEntropy_le_log_mass (p b : α → ℝ) (hp : IsProbability p)
    (hb : ∀ a, 0 ≤ b a) (hs : SupportedBy p b) {B : ℝ} (hB : 0 < B)
    (hmass : ∑ a, b a = B) : -relativeEntropy p b ≤ Real.log B := by
  have hs' : SupportedBy p (fun a => b a / B) :=
    fun a ha => div_ne_zero (hs a ha) hB.ne'
  have hnonneg := relativeEntropy_nonneg p (fun a => b a / B) hp
    (normalize_isProbability b hb hB hmass) hs'
  rw [relativeEntropy_normalize_right p b hp hs hB] at hnonneg
  linarith

/-- Entropy budget for a finite posterior indexed by side information.
The baseline masses `b` may have total mass `B`, rather than one. In the
application, `b(t,v)=P_T(t)` and `B` is the number of possible side labels. -/
theorem posterior_weighted_log_inverse_le (p b c : α → ℝ) (hp : IsProbability p)
    (hb : ∀ a, 0 ≤ b a) {z B : ℝ} (hz : 0 < z) (hB : 0 < B)
    (hmass : ∑ a, b a = B) (hpost : ∀ a, p a = b a * c a / z) :
    (∑ a, p a * Real.log (1 / c a)) ≤ Real.log (B / z) := by
  have hs : SupportedBy p b := by
    intro a ha hba
    apply ha
    rw [hpost, hba, zero_mul, zero_div]
  have hpoint : ∀ a, p a * Real.log (1 / c a) =
      p a * Real.log (1 / z) - p a * Real.log (p a / b a) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa]
    have hbne := hs a hpa
    have hcne : c a ≠ 0 := by
      intro hca
      apply hpa
      rw [hpost, hca, mul_zero, zero_div]
    have hratio : p a / b a = c a / z := by
      rw [hpost]
      field_simp [hbne, hz.ne']
    rw [hratio, Real.log_div hcne hz.ne', Real.log_div one_ne_zero hcne,
      Real.log_div one_ne_zero hz.ne', Real.log_one]
    ring
  have hid : (∑ a, p a * Real.log (1 / c a)) =
      Real.log (1 / z) - relativeEntropy p b := by
    simp only [hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul,
      relativeEntropy]
  have hkl := neg_relativeEntropy_le_log_mass p b hp hb hs hB hmass
  rw [hid, Real.log_div hB.ne' hz.ne', Real.log_div one_ne_zero hz.ne', Real.log_one]
  linarith

end UniqueGamesTheorem.Foundations.Information

end

end OAI
end

-- OAI.Computability.UniqueGames.Games.FactorizationLemmas
section

namespace OAI

section

/-!
The finite product algebra of dependency breaking.

Revealing one endpoint of each independently sampled question pair turns the
remaining question weight into a product of two separate functions, one for
each player. Further separate restrictions on the players' answers preserve
this product. The final theorem normalizes the displayed weights, rather than
assuming conditional independence as an abstract hypothesis.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators

noncomputable section

variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- `mask i = false` reveals the first question, and `true` the second. -/
def revealedProductWeight (weight : ι → α → β → ℝ) (mask : ι → Bool)
    (fixedLeft : ι → α) (fixedRight : ι → β) (x : ι → α) (y : ι → β) : ℝ :=
  ∏ i, weight i (x i) (y i) *
    (if mask i then (if y i = fixedRight i then 1 else 0)
     else (if x i = fixedLeft i then 1 else 0))

def revealedLeftWeight (weight : ι → α → β → ℝ) (mask : ι → Bool)
    (fixedLeft : ι → α) (fixedRight : ι → β) (x : ι → α) : ℝ :=
  ∏ i, if mask i then weight i (x i) (fixedRight i)
    else (if x i = fixedLeft i then 1 else 0)

def revealedRightWeight (weight : ι → α → β → ℝ) (mask : ι → Bool)
    (fixedLeft : ι → α) (fixedRight : ι → β) (y : ι → β) : ℝ :=
  ∏ i, if mask i then (if y i = fixedRight i then 1 else 0)
    else weight i (fixedLeft i) (y i)

/-- Exact factorization after fixing the selected endpoint at every position.
No assumption on coordinate alphabets or probabilities is needed for this
identity, so it applies separately at every fixed outside question tuple. -/
theorem revealedProductWeight_factorizes (weight : ι → α → β → ℝ) (mask : ι → Bool)
    (fixedLeft : ι → α) (fixedRight : ι → β) (x : ι → α) (y : ι → β) :
    revealedProductWeight weight mask fixedLeft fixedRight x y =
      revealedLeftWeight weight mask fixedLeft fixedRight x *
        revealedRightWeight weight mask fixedLeft fixedRight y := by
  unfold revealedProductWeight revealedLeftWeight revealedRightWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hm : mask i = true
  · by_cases hy : y i = fixedRight i <;> simp [hm, hy]
  · by_cases hx : x i = fixedLeft i <;> simp [hm, hx]

/-- Local answer tests are separate functions of the complete local question
vectors. Multiplying by both tests leaves a product of two local weights. -/
theorem revealedProductWeight_local_restrictions
    (weight : ι → α → β → ℝ) (mask : ι → Bool)
    (fixedLeft : ι → α) (fixedRight : ι → β)
    (leftTest : (ι → α) → ℝ) (rightTest : (ι → β) → ℝ)
    (x : ι → α) (y : ι → β) :
    revealedProductWeight weight mask fixedLeft fixedRight x y * leftTest x * rightTest y =
      (revealedLeftWeight weight mask fixedLeft fixedRight x * leftTest x) *
      (revealedRightWeight weight mask fixedLeft fixedRight y * rightTest y) := by
  rw [revealedProductWeight_factorizes]
  ring

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem productWeight_mass (left : X → ℝ) (right : Y → ℝ) :
    (∑ xy : X × Y, left xy.1 * right xy.2) =
      (∑ x, left x) * (∑ y, right y) := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

def normalizedWeight (weight : X → ℝ) : X → ℝ :=
  fun x => weight x / ∑ x', weight x'

theorem normalizedWeight_isProbability (weight : X → ℝ)
    (hweight : ∀ x, 0 ≤ weight x) (hmass : 0 < ∑ x, weight x) :
    (∀ x, 0 ≤ normalizedWeight weight x) ∧ (∑ x, normalizedWeight weight x) = 1 := by
  constructor
  · intro x
    exact div_nonneg (hweight x) hmass.le
  · simp only [normalizedWeight, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hmass.ne']

/-- Normalizing an actual product weight gives the product of its separately
normalized marginals. This is the finite conditional-independence identity. -/
theorem normalized_productWeight (left : X → ℝ) (right : Y → ℝ)
    (hleft : 0 < ∑ x, left x) (hright : 0 < ∑ y, right y) (xy : X × Y) :
    normalizedWeight (fun z : X × Y => left z.1 * right z.2) xy =
      normalizedWeight left xy.1 * normalizedWeight right xy.2 := by
  unfold normalizedWeight
  rw [productWeight_mass]
  field_simp

/-- Conditioning a product law on separate local events keeps the two factors
independent, with each conditioned on its own event. -/
theorem normalized_rectangle_restriction
    (left : X → ℝ) (right : Y → ℝ) (leftTest : X → ℝ) (rightTest : Y → ℝ)
    (hleft : 0 < ∑ x, left x * leftTest x)
    (hright : 0 < ∑ y, right y * rightTest y) (xy : X × Y) :
    normalizedWeight
      (fun z : X × Y => left z.1 * right z.2 * leftTest z.1 * rightTest z.2) xy =
      normalizedWeight (fun x => left x * leftTest x) xy.1 *
      normalizedWeight (fun y => right y * rightTest y) xy.2 := by
  have hfun : (fun z : X × Y => left z.1 * right z.2 * leftTest z.1 * rightTest z.2) =
      (fun z : X × Y => (left z.1 * leftTest z.1) * (right z.2 * rightTest z.2)) := by
    funext z
    ring
  rw [hfun]
  exact normalized_productWeight _ _ hleft hright xy

end

end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! Normalized local completion laws derived from their actual product weights.
Zero rows use explicit default laws and satisfy the same recombination identity.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def normalizeOr (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fallback : FiniteDistribution X) : FiniteDistribution X :=
  if h : 0 < ∑ x, w x then
    { weight := normalizedWeight w
      nonnegative := (normalizedWeight_isProbability w hw h).1
      normalized := (normalizedWeight_isProbability w hw h).2 }
  else fallback

theorem sum_mul_normalizeOr (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fallback : FiniteDistribution X) (x : X) :
    (∑ z, w z) * (normalizeOr w hw fallback).weight x = w x := by
  classical
  have hs : 0 ≤ ∑ z, w z := Finset.sum_nonneg (fun z _ => hw z)
  by_cases h : 0 < ∑ z, w z
  · simp only [normalizeOr, dite_eq_left h, normalizedWeight]
    field_simp
  · have hz : ∑ z, w z = 0 := le_antisymm (le_of_not_gt h) hs
    have hx : w x = 0 := by
      apply le_antisymm _ (hw x)
      have hl := Finset.single_le_sum (fun z _ => hw z) (Finset.mem_univ x)
      simpa only [hz] using hl
    simp [normalizeOr, hz, hx]

/-- Exact reconstruction from two separately normalized local completion
laws, valid even when either unnormalized row has mass zero. -/
theorem local_completion_recombination
    (left : X → ℝ) (right : Y → ℝ)
    (hl : ∀ x, 0 ≤ left x) (hr : ∀ y, 0 ≤ right y)
    (defaultLeft : FiniteDistribution X) (defaultRight : FiniteDistribution Y)
    (c : ℝ) (x : X) (y : Y) :
    (c * (∑ z, left z) * (∑ z, right z)) *
      ((normalizeOr left hl defaultLeft).weight x *
        (normalizeOr right hr defaultRight).weight y) = c * left x * right y := by
  calc
    _ = c * ((∑ z, left z) * (normalizeOr left hl defaultLeft).weight x) *
        ((∑ z, right z) * (normalizeOr right hr defaultRight).weight y) := by ring
    _ = _ := by rw [sum_mul_normalizeOr, sum_mul_normalizeOr]

/-- The row mass appearing in reconstruction is the actual sum of product
weights, not an assumed marginal identity. -/
theorem factorized_completion_row
    (left : X → ℝ) (right : Y → ℝ)
    (hl : ∀ x, 0 ≤ left x) (hr : ∀ y, 0 ≤ right y)
    (defaultLeft : FiniteDistribution X) (defaultRight : FiniteDistribution Y)
    (c : ℝ) (xy : X × Y) :
    (∑ z : X × Y, c * left z.1 * right z.2) *
      ((normalizeOr left hl defaultLeft).product
        (normalizeOr right hr defaultRight)).weight xy = c * left xy.1 * right xy.2 := by
  have hm : (∑ z : X × Y, c * left z.1 * right z.2) =
      c * (∑ z, left z) * (∑ z, right z) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [productWeight_mass]
  rw [hm]
  exact local_completion_recombination left right hl hr defaultLeft defaultRight c xy.1 xy.2

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-!
Local embedding to single-game strategy transfer for Holenstein's argument.
The embedding law below is explicitly sampled from a finite shared seed and
the base game's actual joint question law. Its distance from the desired
conditioned law is an explicit total-variation expression. Constructing an
embedding with a sufficiently small distance is a separate proof obligation.
-/

namespace UniqueGamesTheorem.Foundations.Games.Game

noncomputable section

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ Seed : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂] [Fintype Seed]
  [Nonempty A₁] [Nonempty A₂]

def localEmbeddingLaw (G : Game Q₁ Q₂ A₁ A₂)
    (seedLaw : FiniteDistribution Seed)
    (left : Seed → Q₁ → R₁) (right : Seed → Q₂ → R₂) :
    FiniteDistribution (R₁ × R₂) :=
  seedLaw.mixture fun seed =>
    G.questions.pushforward fun q => (left seed q.1, right seed q.2)

/-- Any finite shared-randomness local embedding yields a valid base-game
strategy after the seed is fixed. Total variation pays exactly for changing
the resulting question distribution to the desired one. -/
theorem success_le_value_add_embedding_distance
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (seedLaw : FiniteDistribution Seed)
    (left : Seed → Q₁ → R₁) (right : Seed → Q₂ → R₂)
    (answerLeft : Seed → Q₁ → B₁ → A₁)
    (answerRight : Seed → Q₂ → B₂ → A₂)
    (acceptance : ∀ seed x y a b,
      H.accepts (left seed x) (right seed y) a b = true →
      G.accepts x y (answerLeft seed x a) (answerRight seed y b) = true)
    (strategy : Strategy R₁ R₂ B₁ B₂) :
    H.success strategy ≤ G.value +
      H.questions.totalVariation (G.localEmbeddingLaw seedLaw left right) := by
  have localBound (seed : Seed) :
      (G.questions.pushforward (fun q => (left seed q.1, right seed q.2))).probability
        (H.wins strategy) ≤ G.value := by
    let embedded : Game R₁ R₂ B₁ B₂ :=
      { questions := G.questions.pushforward fun q => (left seed q.1, right seed q.2)
        accepts := H.accepts }
    change embedded.success strategy ≤ G.value
    exact (G.success_le_of_localSimulation embedded (left seed) (right seed)
      (answerLeft seed) (answerRight seed) rfl (acceptance seed) strategy).trans
      (G.success_le_value _)
  have mixtureBound :
      (G.localEmbeddingLaw seedLaw left right).probability (H.wins strategy) ≤ G.value :=
    seedLaw.probability_mixture_le _ _ _ localBound
  exact (H.questions.probability_le_add_totalVariation
    (G.localEmbeddingLaw seedLaw left right) (H.wins strategy)).trans
    (add_le_add mixtureBound (le_refl _))

/-- A single tested coordinate under an arbitrary full-tuple question law. -/
def coordinateGame (G : Game Q₁ Q₂ A₁ A₂) {n : Nat} (coordinate : Fin n)
    (law : FiniteDistribution ((Fin n → Q₁) × (Fin n → Q₂))) :
    Game (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) where
  questions := law
  accepts x y a b := G.accepts (x coordinate) (y coordinate) (a coordinate) (b coordinate)

/-- The strategy-extraction step used for a surviving coordinate after
conditioning on successes at other coordinates. It preserves full local
question dependence and uses no independence assumption on the target law. -/
theorem coordinate_probability_le_value_add_embedding_distance
    (G : Game Q₁ Q₂ A₁ A₂) {n : Nat} (coordinate : Fin n)
    (law : FiniteDistribution ((Fin n → Q₁) × (Fin n → Q₂)))
    (seedLaw : FiniteDistribution Seed)
    (left : Seed → Q₁ → Fin n → Q₁) (right : Seed → Q₂ → Fin n → Q₂)
    (left_preserves : ∀ seed x, left seed x coordinate = x)
    (right_preserves : ∀ seed y, right seed y coordinate = y)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    law.probability (G.coordinateWin strategy coordinate) ≤ G.value +
      law.totalVariation (G.localEmbeddingLaw seedLaw left right) := by
  apply G.success_le_value_add_embedding_distance (G.coordinateGame coordinate law)
    seedLaw left right (fun _ _ a => a coordinate) (fun _ _ b => b coordinate)
  intro seed x y a b h
  simpa only [coordinateGame, left_preserves, right_preserves] using h

/-- Finite samplers may have an arbitrarily small exhaustion error. Passing
to the limit in the numerical bound does not require an infinite seed or a
claim that any finite sampler terminates with probability one. -/
theorem coordinate_probability_le_value_of_approximate_embeddings
    {SeedFamily : Nat → Type*} [∀ t, Fintype (SeedFamily t)]
    (G : Game Q₁ Q₂ A₁ A₂) {n : Nat} (coordinate : Fin n)
    (law : FiniteDistribution ((Fin n → Q₁) × (Fin n → Q₂)))
    (seedLaw : (t : Nat) → FiniteDistribution (SeedFamily t))
    (left : (t : Nat) → SeedFamily t → Q₁ → Fin n → Q₁)
    (right : (t : Nat) → SeedFamily t → Q₂ → Fin n → Q₂)
    (left_preserves : ∀ t seed x, left t seed x coordinate = x)
    (right_preserves : ∀ t seed y, right t seed y coordinate = y)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂))
    (distance : ℝ)
    (close : ∀ η : ℝ, 0 < η → ∃ t,
      law.totalVariation (G.localEmbeddingLaw (seedLaw t) (left t) (right t)) ≤
        distance + η) :
    law.probability (G.coordinateWin strategy coordinate) ≤ G.value + distance := by
  by_contra h
  have gap : 0 < law.probability (G.coordinateWin strategy coordinate) -
      (G.value + distance) := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨t, ht⟩ := close
    ((law.probability (G.coordinateWin strategy coordinate) - (G.value + distance)) / 2)
    (by linarith)
  have bound := G.coordinate_probability_le_value_add_embedding_distance coordinate law
    (seedLaw t) (left t) (right t) (left_preserves t) (right_preserves t) strategy
  linarith

end
end UniqueGamesTheorem.Foundations.Games.Game

end

section

/-! Replacing the input marginal of an actual conditional profile. -/
namespace UniqueGamesTheorem.Foundations.Repetition.ProfileCorrection
open scoped BigOperators
open UniqueGamesTheorem.Foundations.Information
noncomputable section
variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

def seedQuestionMarginal (p : X × (S × Y) → ℝ) : X × S → ℝ :=
  firstMarginal (fun z : (X × S) × Y => p (z.1.1, (z.1.2, z.2)))

theorem seedQuestionMarginal_isProbability (p : X × (S × Y) → ℝ)
    (hp : IsProbability p) : IsProbability (seedQuestionMarginal p) := by
  apply firstMarginal_isProbability
  constructor
  · intro z
    exact hp.1 _
  · have h := hp.2
    simp only [Fintype.sum_prod_type] at h ⊢
    exact h

omit [Fintype X] in
theorem seedQuestionMarginal_first (p : X × (S × Y) → ℝ) :
    firstMarginal (seedQuestionMarginal p) = firstMarginal p := by
  funext x
  simp only [seedQuestionMarginal, firstMarginal, Fintype.sum_prod_type]

theorem totalVariation_triangle {Ω : Type*} [Fintype Ω]
    (p c d : Ω → ℝ) :
    totalVariation p d ≤ totalVariation p c + totalVariation c d := by
  unfold totalVariation
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => abs_sub_le (p x) (c x) (d x))
  rw [Finset.sum_add_distrib] at h
  linarith

theorem left_profile_correction
    (p : X × (S × Y) → ℝ) (μ : X × Y → ℝ)
    (fallbackS : S → ℝ) (fallbackY : Y → ℝ)
    (hp : IsProbability p) (hμ : IsProbability μ)
    (hS : IsProbability fallbackS) (hY : IsProbability fallbackY) :
    totalVariation p (fun z => μ (z.1, z.2.2) *
      conditionalKernel (seedQuestionMarginal p) fallbackS z.1 z.2.1) ≤
    totalVariation p (fun z => seedQuestionMarginal p (z.1, z.2.1) *
      conditionalKernel μ fallbackY z.1 z.2.2) +
    totalVariation (firstMarginal p) (firstMarginal μ) := by
  let σ := seedQuestionMarginal p
  let L := conditionalKernel σ fallbackS
  let M := conditionalKernel μ fallbackY
  let k : X → S × Y → ℝ := fun x sy => L x sy.1 * M x sy.2
  let c : X × (S × Y) → ℝ := fun z => σ (z.1,z.2.1) * M z.1 z.2.2
  let d : X × (S × Y) → ℝ := fun z => μ (z.1,z.2.2) * L z.1 z.2.1
  have hσ : IsProbability σ := seedQuestionMarginal_isProbability p hp
  have hk : ∀ x, IsProbability (k x) := by
    intro x
    exact kernelProduct_isProbability (L x) (fun _ : S => M x)
      (conditionalKernel_isProbability σ fallbackS hσ hS x)
      (fun _ => conditionalKernel_isProbability μ fallbackY hμ hY x)
  have hc : c = fun z => firstMarginal σ z.1 * k z.1 z.2 := by
    funext z
    change σ (z.1,z.2.1) * M z.1 z.2.2 =
      firstMarginal σ z.1 * (L z.1 z.2.1 * M z.1 z.2.2)
    rw [← mul_assoc, marginal_mul_conditionalKernel σ fallbackS hσ]
  have hd : d = fun z => firstMarginal μ z.1 * k z.1 z.2 := by
    funext z
    change μ (z.1,z.2.2) * L z.1 z.2.1 =
      firstMarginal μ z.1 * (L z.1 z.2.1 * M z.1 z.2.2)
    calc
      _ = (firstMarginal μ z.1 * M z.1 z.2.2) * L z.1 z.2.1 := by
        rw [marginal_mul_conditionalKernel μ fallbackY hμ]
      _ = _ := by ring
  have hmiddle : totalVariation c d =
      totalVariation (firstMarginal σ) (firstMarginal μ) := by
    rw [hc, hd]
    exact totalVariation_joint_common_kernel _ _ k hk
  have result := totalVariation_triangle p c d
  rw [hmiddle] at result
  have hmarg : firstMarginal σ = firstMarginal p := seedQuestionMarginal_first p
  rw [hmarg] at result
  exact result
end
end UniqueGamesTheorem.Foundations.Repetition.ProfileCorrection

end

section

/-! The actual single-coordinate dependency-breaking reveal distribution.
The tag records which endpoint of the question pair was revealed. -/

namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def revealEndpoint (q : X × Y) (side : Bool) : X ⊕ Y :=
  if side then Sum.inr q.2 else Sum.inl q.1

/-- Independently reveal either endpoint with probability one half. -/
def revealLaw (μ : FiniteDistribution (X × Y)) :
    FiniteDistribution ((X × Y) × (X ⊕ Y)) :=
  (μ.product (FiniteDistribution.uniform Bool)).pushforward
    (fun z => (z.1, revealEndpoint z.1 z.2))

theorem revealLaw_weight (μ : FiniteDistribution (X × Y)) (q : X × Y) (r : X ⊕ Y) :
    (revealLaw μ).weight (q,r) =
      (if r = Sum.inl q.1 then μ.weight q / 2 else 0) +
      (if r = Sum.inr q.2 then μ.weight q / 2 else 0) := by
  classical
  rcases q with ⟨x,y⟩
  simp only [revealLaw, FiniteDistribution.pushforward, FiniteDistribution.product,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp [revealEndpoint, FiniteDistribution.uniform, div_eq_mul_inv, add_comm, eq_comm]

def revealFirstLaw (μ : FiniteDistribution (X × Y)) :
    FiniteDistribution ((X ⊕ Y) × (X × Y)) :=
  (revealLaw μ).transport (Equiv.prodComm _ _)

omit [DecidableEq X] [DecidableEq Y] in
@[simp] theorem revealFirstLaw_weight (μ : FiniteDistribution (X × Y))
    (r : X ⊕ Y) (q : X × Y) :
    (revealFirstLaw μ).weight (r,q) = (revealLaw μ).weight (q,r) := rfl

/-- The default row still preserves the displayed endpoint if that endpoint
has zero probability in the base question law. -/
def revealFallback (μ : FiniteDistribution (X × Y)) (r : X ⊕ Y) :
    FiniteDistribution (X × Y) :=
  match r with
  | Sum.inl x => μ.pushforward (fun q => (x,q.2))
  | Sum.inr y => μ.pushforward (fun q => (q.1,y))

def revealProfile (μ : FiniteDistribution (X × Y)) (r : X ⊕ Y) :
    FiniteDistribution (X × Y) :=
  gameConditionalKernel (revealFirstLaw μ) (revealFallback μ r) r

theorem revealProfile_inl_support (μ : FiniteDistribution (X × Y))
    (x : X) (q : X × Y) (h : q.1 ≠ x) :
    (revealProfile μ (Sum.inl x)).weight q = 0 := by
  classical
  rcases q with ⟨x',y⟩
  dsimp at h
  simp only [revealProfile, gameConditionalKernel, toGameLaw, conditionalKernel]
  split
  · simp [revealFallback, FiniteDistribution.pushforward, Fintype.sum_prod_type,
      Prod.mk.injEq, Ne.symm h]
  · simp [revealLaw_weight, Ne.symm h]

theorem revealProfile_inr_support (μ : FiniteDistribution (X × Y))
    (y : Y) (q : X × Y) (h : q.2 ≠ y) :
    (revealProfile μ (Sum.inr y)).weight q = 0 := by
  classical
  rcases q with ⟨x,y'⟩
  dsimp at h
  simp only [revealProfile, gameConditionalKernel, toGameLaw, conditionalKernel]
  split
  · simp [revealFallback, FiniteDistribution.pushforward, Fintype.sum_prod_type,
      Prod.mk.injEq, Ne.symm h]
  · simp [revealLaw_weight, Ne.symm h]

def revealInputLaw (μ : FiniteDistribution (X × Y)) : FiniteDistribution (X ⊕ Y) :=
  (revealLaw μ).pushforward Prod.snd

theorem revealInputLaw_weight (μ : FiniteDistribution (X × Y)) (r : X ⊕ Y) :
    (revealInputLaw μ).weight r = firstMarginal (revealFirstLaw μ).weight r := by
  classical
  cases r <;>
    simp [revealInputLaw, FiniteDistribution.pushforward, firstMarginal, Fintype.sum_prod_type]

/-- The conditional product representation is proved from the sampled law,
including reveal values with zero probability. -/
theorem reveal_profile_recombination (μ : FiniteDistribution (X × Y))
    (r : X ⊕ Y) (q : X × Y) :
    (revealInputLaw μ).weight r * (revealProfile μ r).weight q =
      (revealLaw μ).weight (q,r) := by
  rw [revealInputLaw_weight]
  exact gameConditionalKernel_recombine (revealFirstLaw μ) (revealFallback μ r) r q

theorem reveal_profile_inl_recombination (μ : FiniteDistribution (X × Y))
    (x : X) (q : X × Y) :
    (revealInputLaw μ).weight (Sum.inl x) * (revealProfile μ (Sum.inl x)).weight q =
      if x = q.1 then μ.weight q / 2 else 0 := by
  rw [reveal_profile_recombination, revealLaw_weight]
  simp

theorem reveal_profile_inr_recombination (μ : FiniteDistribution (X × Y))
    (y : Y) (q : X × Y) :
    (revealInputLaw μ).weight (Sum.inr y) * (revealProfile μ (Sum.inr y)).weight q =
      if y = q.2 then μ.weight q / 2 else 0 := by
  rw [reveal_profile_recombination, revealLaw_weight]
  simp

theorem revealInputLaw_inl (μ : FiniteDistribution (X × Y)) (x : X) :
    (revealInputLaw μ).weight (Sum.inl x) = (∑ y, μ.weight (x,y)) / 2 := by
  classical
  rw [revealInputLaw_weight]
  simp [firstMarginal, Fintype.sum_prod_type, revealLaw_weight, div_eq_mul_inv]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul]

theorem revealInputLaw_inr (μ : FiniteDistribution (X × Y)) (y : Y) :
    (revealInputLaw μ).weight (Sum.inr y) = (∑ x, μ.weight (x,y)) / 2 := by
  classical
  rw [revealInputLaw_weight]
  simp [firstMarginal, Fintype.sum_prod_type, revealLaw_weight,
    div_eq_mul_inv, ← Finset.sum_mul]

theorem revealProfile_inl_diagonal (μ : FiniteDistribution (X × Y)) (x : X) (y : Y) :
    (revealProfile μ (Sum.inl x)).weight (x,y) =
      conditionalKernel μ.weight (μ.pushforward Prod.snd).weight x y := by
  classical
  have hm : firstMarginal (revealFirstLaw μ).weight (Sum.inl x) =
      firstMarginal μ.weight x / 2 := by
    rw [← revealInputLaw_weight, revealInputLaw_inl]
    rfl
  have hf : (revealFallback μ (Sum.inl x)).weight (x,y) =
      (μ.pushforward Prod.snd).weight y := by
    simp [revealFallback, FiniteDistribution.pushforward, Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q.2 = y <;> simp [hq]
  simp only [revealProfile, gameConditionalKernel, toGameLaw, conditionalKernel, hm]
  by_cases h : firstMarginal μ.weight x = 0
  · simpa [h] using hf
  · have hh : firstMarginal μ.weight x / 2 ≠ 0 := div_ne_zero h (by norm_num)
    simp only [ite_eq_right h, ite_eq_right hh, revealFirstLaw_weight, revealLaw_weight,
      ite_true, Sum.inl_ne_inr, ite_false, add_zero]
    field_simp

theorem revealProfile_inr_diagonal (μ : FiniteDistribution (X × Y)) (x : X) (y : Y) :
    (revealProfile μ (Sum.inr y)).weight (x,y) =
      conditionalKernel (μ.transport (Equiv.prodComm X Y)).weight
        (μ.pushforward Prod.fst).weight y x := by
  classical
  have hm : firstMarginal (revealFirstLaw μ).weight (Sum.inr y) =
      firstMarginal (μ.transport (Equiv.prodComm X Y)).weight y / 2 := by
    rw [← revealInputLaw_weight, revealInputLaw_inr]
    rfl
  have hf : (revealFallback μ (Sum.inr y)).weight (x,y) =
      (μ.pushforward Prod.fst).weight x := by
    simp [revealFallback, FiniteDistribution.pushforward, Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q.1 = x <;> simp [hq]
  simp only [revealProfile, gameConditionalKernel, toGameLaw, conditionalKernel, hm]
  by_cases h : firstMarginal (μ.transport (Equiv.prodComm X Y)).weight y = 0
  · simpa [h] using hf
  · have hh : firstMarginal (μ.transport (Equiv.prodComm X Y)).weight y / 2 ≠ 0 :=
      div_ne_zero h (by norm_num)
    simp only [ite_eq_right h, ite_eq_right hh, revealFirstLaw_weight, revealLaw_weight,
      ite_true, Sum.inr_ne_inl, ite_false, zero_add]
    change (μ.weight (x,y) / 2) / (firstMarginal (μ.transport (Equiv.prodComm X Y)).weight y / 2) =
      μ.weight (x,y) / firstMarginal (μ.transport (Equiv.prodComm X Y)).weight y
    field_simp

theorem revealLaw_sum_left (μ : FiniteDistribution (X × Y)) (q : X × Y) :
    (∑ x, (revealLaw μ).weight (q, Sum.inl x)) = μ.weight q / 2 := by
  classical
  simp [revealLaw_weight]

theorem revealLaw_sum_right (μ : FiniteDistribution (X × Y)) (q : X × Y) :
    (∑ y, (revealLaw μ).weight (q, Sum.inr y)) = μ.weight q / 2 := by
  classical
  simp [revealLaw_weight]

theorem revealLaw_forget (μ : FiniteDistribution (X × Y)) :
    (revealLaw μ).pushforward Prod.fst = μ := by
  classical
  apply FiniteDistribution.eq_of_weight_eq
  intro q
  rcases q with ⟨x,y⟩
  simp [FiniteDistribution.pushforward, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, revealLaw_weight]

/-- A conditional product of independently revealed coordinates has its
exact point weight. This is the product identity used by the information
bound, derived from the single-coordinate sampled distribution. -/
theorem reveal_product_factorization {ι : Type*} [Fintype ι]
    (μ : FiniteDistribution (X × Y)) (r : ι → X ⊕ Y) (q : ι → X × Y) :
    (∏ i, (revealInputLaw μ).weight (r i)) *
      (∏ i, (revealProfile μ (r i)).weight (q i)) =
        ∏ i, (revealLaw μ).weight (q i,r i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact reveal_profile_recombination μ (r i) (q i)

theorem reveal_product_forget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : FiniteDistribution (X × Y)) (q : ι → X × Y) :
    (∑ r : ι → X ⊕ Y,
      (∏ i, (revealInputLaw μ).weight (r i)) *
        (∏ i, (revealProfile μ (r i)).weight (q i))) =
      ∏ i, μ.weight (q i) := by
  classical
  simp_rw [reveal_product_factorization]
  calc
    _ = ∏ i, ∑ r : X ⊕ Y, (revealLaw μ).weight (q i,r) :=
      (Fintype.prod_sum (fun (i : ι) (r : X ⊕ Y) => (revealLaw μ).weight (q i,r))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.sum_sum_type, revealLaw_sum_left, revealLaw_sum_right]
      ring

/-- Marginalizing the reveal variables restores the original independent
question law for every observable, including the selected-win likelihood. -/
theorem reveal_product_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : FiniteDistribution (X × Y)) (f : (ι → X × Y) → ℝ) :
    (∑ r : ι → X ⊕ Y,
      (∏ i, (revealInputLaw μ).weight (r i)) *
        ∑ q : ι → X × Y, (∏ i, (revealProfile μ (r i)).weight (q i)) * f q) =
      ∑ q : ι → X × Y, (∏ i, μ.weight (q i)) * f q := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [reveal_product_forget]

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

namespace UniqueGamesTheorem.Foundations.Repetition

noncomputable def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

@[simp] theorem logTwo_one : logTwo 1 = 0 := by simp [logTwo]

theorem logTwo_inv_le_of_half_pow_le {p : ℝ} (m : ℕ)
    (h : (1 / 2 : ℝ) ^ m ≤ p) : logTwo (1 / p) ≤ m := by
  have hp : 0 < p := (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m).trans_le h
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m) h
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [Real.log_pow, hhalf] at hlog
  unfold logTwo
  rw [one_div, Real.log_inv]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  nlinarith

/-- A nonzero step below the cutoff contracts by `(1+v)/2`. -/
theorem contraction_step {v ell : ℝ} {n m : ℕ} {p next : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hell : 1 ≤ ell)
    (hm : 1 ≤ m) (hmn : m < n) (hp : 0 ≤ p)
    (hmono : next ≤ p)
    (hprev : p ≤ ((1 + v) / 2) ^ m)
    (hcut : 2700 * (m : ℝ) * ell ≤ (1 - v) ^ 2 * ((n : ℝ) - m))
    (hstep : next ≤ p * (v + 15 * Real.sqrt
      (((m : ℝ) * ell + logTwo (1 / p)) / ((n : ℝ) - m)))) :
    next ≤ ((1 + v) / 2) ^ (m + 1) := by
  by_cases hsmall : p ≤ ((1 + v) / 2) ^ (m + 1)
  · exact hmono.trans hsmall
  have hq : (1 / 2 : ℝ) ≤ (1 + v) / 2 := by linarith
  have hhalf : (1 / 2 : ℝ) ^ (m + 1) ≤ p :=
    (pow_le_pow_left₀ (by norm_num) hq (m + 1)).trans (le_of_not_ge hsmall)
  have hlog := logTwo_inv_le_of_half_pow_le (m + 1) hhalf
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (n : ℝ) - m := by
    have hmnreal : (m : ℝ) < n := by exact_mod_cast hmn
    linarith
  have hmell : (m : ℝ) ≤ (m : ℝ) * ell := by nlinarith
  have hbudget : (m : ℝ) * ell + logTwo (1 / p) ≤ 3 * (m : ℝ) * ell := by
    simp only [Nat.cast_add, Nat.cast_one] at hlog
    nlinarith
  have hsqrt : Real.sqrt
      (((m : ℝ) * ell + logTwo (1 / p)) / ((n : ℝ) - m)) ≤ (1 - v) / 30 := by
    apply (Real.sqrt_le_left (by linarith : 0 ≤ (1 - v) / 30)).2
    apply (div_le_iff₀ hden).2
    nlinarith
  have hfactor : v + 15 * Real.sqrt
      (((m : ℝ) * ell + logTwo (1 / p)) / ((n : ℝ) - m)) ≤ (1 + v) / 2 := by
    linarith
  calc
    next ≤ p * (v + 15 * Real.sqrt
        (((m : ℝ) * ell + logTwo (1 / p)) / ((n : ℝ) - m))) := hstep
    _ ≤ p * ((1 + v) / 2) := mul_le_mul_of_nonneg_left hfactor hp
    _ ≤ ((1 + v) / 2) ^ m * ((1 + v) / 2) :=
      mul_le_mul_of_nonneg_right hprev (by linarith)
    _ = ((1 + v) / 2) ^ (m + 1) := (pow_succ _ _).symm

/-- The `m=0` case does not use the estimate `m+1 ≤ 2*m*ell`. -/
theorem initial_step {v ell next : ℝ} {n : ℕ}
    (hstep : next ≤ 1 * (v + 15 * Real.sqrt
      (((0 : ℝ) * ell + logTwo (1 / 1)) / ((n : ℝ) - 0)))) :
    next ≤ v := by simpa using hstep

/-- A real cutoff gives a valid step at every integer strictly below it. -/
theorem cutoff_step {v ell : ℝ} {n m : ℕ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hell : 1 ≤ ell)
    (hm : (m : ℝ) < (n : ℝ) * (1 - v) ^ 2 / (2925 * ell)) :
    2700 * (m : ℝ) * ell ≤ (1 - v) ^ 2 * ((n : ℝ) - m) := by
  have hell0 : 0 < ell := by linarith
  have hd : (1 - v) ^ 2 ≤ 1 := by nlinarith
  have hmul : (m : ℝ) * (2925 * ell) < (n : ℝ) * (1 - v) ^ 2 :=
    (lt_div_iff₀ (by positivity : 0 < 2925 * ell)).1 hm
  have hdell : (1 - v) ^ 2 ≤ 225 * ell := by linarith
  have hprod := mul_le_mul_of_nonneg_left hdell (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

theorem cutoff_le_length {v ell : ℝ} (n : ℕ)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hell : 1 ≤ ell) :
    (n : ℝ) * (1 - v) ^ 2 / (2925 * ell) ≤ n := by
  have hell0 : 0 < ell := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 2925 * ell)).2
  have hd : (1 - v) ^ 2 ≤ 2925 * ell := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The explicit recurrence obtained from a `15*sqrt` embedding error. -/
def ScalarRecurrence (p : ℕ → ℝ) (n : ℕ) (v ell : ℝ) : Prop :=
  ∀ m, m < n → p (m + 1) ≤ p m * (v + 15 * Real.sqrt
    (((m : ℝ) * ell + logTwo (1 / p m)) / ((n : ℝ) - m)))

/-- Induction to the ceiling of the real cutoff repairs the integer-rounding
omission in the printed scalar proof. -/
theorem decay_to_cutoff (p : ℕ → ℝ) (n : ℕ) {v ell : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hell : 1 ≤ ell)
    (hp0 : p 0 = 1) (hpnonneg : ∀ m, 0 ≤ p m)
    (hpmono : Antitone p) (hrec : ScalarRecurrence p n v ell) :
    p n ≤ ((1 + v) / 2) ^
      ((n : ℝ) * (1 - v) ^ 2 / (2925 * ell)) := by
  let T : ℝ := (n : ℝ) * (1 - v) ^ 2 / (2925 * ell)
  let M : ℕ := Nat.ceil T
  have hMn : M ≤ n := Nat.ceil_le.mpr (cutoff_le_length n hv0 hv1 hell)
  have hind : ∀ m, m ≤ M → p m ≤ ((1 + v) / 2) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp [hp0]
    | succ m ih =>
        intro hmM
        have hmM' : m < M := Nat.lt_of_succ_le hmM
        have hmn : m < n := hmM'.trans_le hMn
        have hprev := ih (Nat.le_of_lt hmM')
        by_cases hm0 : m = 0
        · subst m
          have hinit : p 1 ≤ v := by
            have hs := hrec 0 hmn
            simpa [hp0] using hs
          simpa using hinit.trans (by linarith : v ≤ (1 + v) / 2)
        · have hmT : (m : ℝ) < T := Nat.lt_ceil.mp hmM'
          exact contraction_step hv0 hv1 hell (Nat.one_le_iff_ne_zero.mpr hm0)
            hmn (hpnonneg m) (hpmono (Nat.le_succ m)) hprev
            (cutoff_step hv0 hv1 hell hmT) (hrec m hmn)
  have hq0 : 0 < (1 + v) / 2 := by linarith
  have hq1 : (1 + v) / 2 ≤ 1 := by linarith
  calc
    p n ≤ p M := hpmono hMn
    _ ≤ ((1 + v) / 2) ^ M := hind M le_rfl
    _ = ((1 + v) / 2) ^ (M : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((1 + v) / 2) ^ T :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (Nat.le_ceil T)

/-- The loss in one real-power block is cubic in the initial gap. -/
theorem block_contraction {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ((1 + v) / 2) ^ ((1 - v) ^ 2 / 2925 : ℝ) ≤
      1 - (1 - v) ^ 3 / 5850 := by
  have hd : (1 - v) ^ 2 ≤ 1 := by nlinarith
  have hb := rpow_one_add_le_one_add_mul_self
    (s := -(1 - v) / 2) (p := (1 - v) ^ 2 / 2925)
    (by linarith) (by positivity) (by nlinarith)
  have hbase : 1 + -(1 - v) / 2 = (1 + v) / 2 := by ring
  have hrhs : 1 + (1 - v) ^ 2 / 2925 * (-(1 - v) / 2) =
      1 - (1 - v) ^ 3 / 5850 := by ring
  rwa [hbase, hrhs] at hb

/-- Numerical endpoint of Holenstein's recurrence, with the published constant
6000. This theorem assumes only a concrete scalar recurrence, not any game
value bound. The derivation of that recurrence for games is separate. -/
theorem scalar_bound_6000 (p : ℕ → ℝ) (n : ℕ) {v ell : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hell : 1 ≤ ell)
    (hp0 : p 0 = 1) (hpnonneg : ∀ m, 0 ≤ p m)
    (hpmono : Antitone p) (hrec : ScalarRecurrence p n v ell) :
    p n ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / ell) := by
  have hell0 : 0 < ell := by linarith
  have hq0 : 0 ≤ (1 + v) / 2 := by linarith
  have hexp : 0 ≤ (n : ℝ) / ell := by positivity
  have hblock := block_contraction hv0 hv1
  have hweak : 1 - (1 - v) ^ 3 / 5850 ≤ 1 - (1 - v) ^ 3 / 6000 := by
    have : 0 ≤ (1 - v) ^ 3 := by positivity
    nlinarith
  calc
    p n ≤ ((1 + v) / 2) ^
        ((n : ℝ) * (1 - v) ^ 2 / (2925 * ell)) :=
      decay_to_cutoff p n hv0 hv1 hell hp0 hpnonneg hpmono hrec
    _ = (((1 + v) / 2) ^ ((1 - v) ^ 2 / 2925 : ℝ)) ^ ((n : ℝ) / ell) := by
      rw [← Real.rpow_mul hq0]
      congr 1
      ring
    _ ≤ (1 - (1 - v) ^ 3 / 6000) ^ ((n : ℝ) / ell) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hq0 _) (hblock.trans hweak) hexp

noncomputable def incidenceRate : ℝ := 1 - 1 / (100000 * 192 ^ 3)

theorem incidenceRate_pos : 0 < incidenceRate := by norm_num [incidenceRate]

theorem incidenceRate_lt_one : incidenceRate < 1 := by norm_num [incidenceRate]

/-- Exact rational arithmetic verifies the fourth-power comparison. -/
theorem incidenceRate_fourth :
    1 - (1 / 192 : ℝ) ^ 3 / 6000 ≤ incidenceRate ^ 4 := by
  norm_num [incidenceRate]

/-- Converting the real exponent `n/4` to an integral power loses only the
explicit slack already built into `incidenceRate`. -/
theorem incidence_rate_comparison (n : ℕ) :
    (1 - (1 / 192 : ℝ) ^ 3 / 6000) ^ ((n : ℝ) / 4) ≤ incidenceRate ^ n := by
  calc
    (1 - (1 / 192 : ℝ) ^ 3 / 6000) ^ ((n : ℝ) / 4)
        ≤ (incidenceRate ^ 4) ^ ((n : ℝ) / 4) :=
      Real.rpow_le_rpow (by norm_num) incidenceRate_fourth (by positivity)
    _ = incidenceRate ^ ((4 : ℝ) * ((n : ℝ) / 4)) :=
      (Real.rpow_natCast_mul incidenceRate_pos.le 4 ((n : ℝ) / 4)).symm
    _ = incidenceRate ^ (n : ℝ) := by congr 1; ring
    _ = incidenceRate ^ n := Real.rpow_natCast _ _

/-- The incidence-game rate follows from its concrete scalar recurrence.
The game-to-recurrence proof is deliberately not hidden in this statement. -/
theorem scalar_incidence_bound (p : ℕ → ℝ) (n : ℕ) {v : ℝ}
    (hv : v ≤ 1 - (1 / 192 : ℝ))
    (hp0 : p 0 = 1) (hpnonneg : ∀ m, 0 ≤ p m)
    (hpmono : Antitone p) (hrec : ScalarRecurrence p n v 4) :
    p n ≤ incidenceRate ^ n := by
  have hrec' : ScalarRecurrence p n (1 - (1 / 192 : ℝ)) 4 := by
    intro m hm
    exact (hrec m hm).trans (mul_le_mul_of_nonneg_left (by linarith) (hpnonneg m))
  have hbound := scalar_bound_6000 p n
    (v := 1 - (1 / 192 : ℝ)) (ell := 4)
    (by norm_num) (by norm_num) (by norm_num) hp0 hpnonneg hpmono hrec'
  norm_num only [sub_sub_cancel] at hbound
  have hcomparison := incidence_rate_comparison n
  norm_num at hcomparison
  exact hbound.trans hcomparison

end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.CollisionLemmas
section

namespace OAI

section

/-!
Finite conditional projection kernels for the Dinur--Steurer argument.
The outer distribution samples the right question and the inner distribution
samples the left question conditional on it. These are genuine normalized
finite distributions; no norm inequality or repetition claim is a field.
-/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

structure ProjectionKernel (Q₁ Q₂ A₁ A₂ : Type*)
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] where
  outer : FiniteDistribution Q₂
  inner : Q₂ → FiniteDistribution Q₁
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool
  projection : ∀ x y a b b', accepts x y a b = true →
    accepts x y a b' = true → b = b'

namespace ProjectionKernel
variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

def toGame (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : Game Q₁ Q₂ A₁ A₂ where
  questions :=
    { weight := fun q => K.outer.weight q.2 * (K.inner q.2).weight q.1
      nonnegative := fun q => mul_nonneg (K.outer.nonnegative _) ((K.inner _).nonnegative _)
      normalized := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, FiniteDistribution.normalized, mul_one]
        exact K.outer.normalized }
  accepts := K.accepts

theorem toGame_isProjection (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    IsProjection K.toGame := K.projection

/-- Apply the projection operator to an arbitrary real assignment table. -/
def apply (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) : ℝ :=
  ∑ x, (K.inner y).weight x * ∑ a, if K.accepts x y a b then f x a else 0

/-- Squared Hilbert norm, with the actual right-question marginal. -/
def energy (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (f : Q₁ → A₁ → ℝ) : ℝ :=
  ∑ y, K.outer.weight y * ∑ b, K.apply f y b ^ 2

def assignment (labels : Q₁ → A₁) (x : Q₁) (a : A₁) : ℝ := by
  classical
  exact if labels x = a then 1 else 0

def assignmentEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) : ℝ := K.energy (assignment labels)

/-- Maximum squared collision norm of an ordinary deterministic left strategy. -/
def collisionValue [Nonempty A₁] (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty K.assignmentEnergy

def vectorEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) : ℝ := ∑ ω, K.energy (f ω)

def vectorMass (f : Ω → Q₁ → A₁ → ℝ) (x : Q₁) : ℝ :=
  ∑ ω, (∑ a, f ω x a) ^ 2

theorem energy_nonneg (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) : 0 ≤ K.energy f := by
  exact Finset.sum_nonneg fun y _ => mul_nonneg (K.outer.nonnegative y)
    (Finset.sum_nonneg fun b _ => sq_nonneg _)

theorem assignmentEnergy_le_collisionValue [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (labels : Q₁ → A₁) :
    K.assignmentEnergy labels ≤ K.collisionValue := by
  classical
  exact Finset.le_sup' _ (Finset.mem_univ labels)

theorem collisionValue_le_iff [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (bound : ℝ) :
    K.collisionValue ≤ bound ↔ ∀ labels, K.assignmentEnergy labels ≤ bound := by
  classical
  simp [collisionValue, Finset.sup'_le_iff]

theorem exists_optimal_assignment [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    ∃ labels, K.assignmentEnergy labels = K.collisionValue := by
  classical
  obtain ⟨labels, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Q₁ → A₁))) Finset.univ_nonempty K.assignmentEnergy
  exact ⟨labels, h.symm⟩

theorem collisionValue_nonneg [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : 0 ≤ K.collisionValue := by
  obtain ⟨labels, h⟩ := K.exists_optimal_assignment
  rw [← h]
  exact K.energy_nonneg _

@[simp] theorem apply_assignment (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (y : Q₂) (b : A₂) :
    K.apply (assignment labels) y b =
      ∑ x, if K.accepts x y (labels x) b then (K.inner y).weight x else 0 := by
  classical
  unfold apply assignment
  apply Finset.sum_congr rfl
  intro x _
  have hsum : (∑ a, if K.accepts x y a b then
      (if labels x = a then (1 : ℝ) else 0) else 0) =
      if K.accepts x y (labels x) b then (1 : ℝ) else 0 := by
    have hpoint (a : A₁) :
        (if K.accepts x y a b then (if labels x = a then (1 : ℝ) else 0) else 0) =
        (if a = labels x then (if K.accepts x y a b then (1 : ℝ) else 0) else 0) := by
      by_cases h : a = labels x
      · subst a
        simp
      · simp [h, Ne.symm h]
    simp_rw [hpoint]
    simp
  rw [hsum]
  by_cases h : K.accepts x y (labels x) b = true <;> simp [h]

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-!
Every finite projection game has an exact conditional-kernel representation.
The right question uses its original marginal. Conditional left-question laws
are normalized original rows; zero rows use the original left marginal as a
fallback. Their zero outer weight makes the reconstruction identity valid on
all rows without positivity or support hypotheses.
-/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def leftQuestionMarginal (G : Game Q₁ Q₂ A₁ A₂) : FiniteDistribution Q₁ where
  weight x := ∑ y, G.questions.weight (x, y)
  nonnegative x := Finset.sum_nonneg fun y _ => G.questions.nonnegative (x, y)
  normalized := by
    rw [← Fintype.sum_prod_type]
    exact G.questions.normalized

def rightQuestionMarginal (G : Game Q₁ Q₂ A₁ A₂) : FiniteDistribution Q₂ where
  weight y := ∑ x, G.questions.weight (x, y)
  nonnegative y := Finset.sum_nonneg fun x _ => G.questions.nonnegative (x, y)
  normalized := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact G.questions.normalized

/-- The fallback exists even when the question types were not supplied with
`Nonempty` instances: it is a marginal of the game's actual probability law. -/
def leftGivenRight (G : Game Q₁ Q₂ A₁ A₂) (y : Q₂) : FiniteDistribution Q₁ :=
  UniqueGamesTheorem.Foundations.Repetition.normalizeOr
    (fun x => G.questions.weight (x, y))
    (fun x => G.questions.nonnegative (x, y)) (leftQuestionMarginal G)

/-- Exact disintegration, including right questions of marginal probability
zero. The conditional law is never assumed to reconstruct the question law. -/
theorem rightQuestionMarginal_mul_leftGivenRight
    (G : Game Q₁ Q₂ A₁ A₂) (x : Q₁) (y : Q₂) :
    (rightQuestionMarginal G).weight y * (leftGivenRight G y).weight x =
      G.questions.weight (x, y) :=
  UniqueGamesTheorem.Foundations.Repetition.sum_mul_normalizeOr
    (fun x => G.questions.weight (x, y))
    (fun x => G.questions.nonnegative (x, y)) (leftQuestionMarginal G) x

/-- A projection game's predicate and actual question distribution determine
the conditional kernel used by the collision argument. -/
def kernelOfGame (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) :
    ProjectionKernel Q₁ Q₂ A₁ A₂ where
  outer := rightQuestionMarginal G
  inner := leftGivenRight G
  accepts := G.accepts
  projection := hG

@[simp] theorem kernelOfGame_question_weight
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (q : Q₁ × Q₂) :
    (kernelOfGame G hG).toGame.questions.weight q = G.questions.weight q :=
  rightQuestionMarginal_mul_leftGivenRight G q.1 q.2

@[simp] theorem toGame_kernelOfGame
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) :
    (kernelOfGame G hG).toGame = G := by
  have hq : (kernelOfGame G hG).toGame.questions = G.questions :=
    FiniteDistribution.eq_of_weight_eq (kernelOfGame_question_weight G hG)
  calc
    _ = { questions := G.questions, accepts := G.accepts } := by
      change Game.mk (kernelOfGame G hG).toGame.questions G.accepts =
        Game.mk G.questions G.accepts
      rw [hq]
    _ = G := by cases G; rfl

@[simp] theorem kernelOfGame_success
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) :
    (kernelOfGame G hG).toGame.success strategy = G.success strategy := by
  rw [toGame_kernelOfGame]

@[simp] theorem kernelOfGame_value [Nonempty A₁] [Nonempty A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) :
    (kernelOfGame G hG).toGame.value = G.value := by
  rw [toGame_kernelOfGame]

end
end UniqueGamesTheorem.Repetition

end

section

/-!
Collision norms are unchanged by bijective encodings of either player's
questions and answers. The distributions, acceptance predicate, and assignment
tables are transported together. This provides the finite-tuple regrouping
needed to pass from one product step to arbitrary parallel repetition.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

/-- Transport both normalized question laws and the projection predicate. -/
def reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) : ProjectionKernel R₁ R₂ B₁ B₂ where
  outer := K.outer.transport eQ₂
  inner y := (K.inner (eQ₂.symm y)).transport eQ₁
  accepts x y a b := K.accepts (eQ₁.symm x) (eQ₂.symm y) (eA₁.symm a) (eA₂.symm b)
  projection := by
    intro x y a b b' hb hb'
    exact eA₂.symm.injective (K.projection _ _ _ _ _ hb hb')

/-- Reindexing the operator equals pulling back its assignment table. -/
theorem apply_reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂)
    (f : R₁ → B₁ → ℝ) (y : R₂) (b : B₂) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).apply f y b =
      K.apply (fun x a => f (eQ₁ x) (eA₁ a)) (eQ₂.symm y) (eA₂.symm b) := by
  classical
  unfold apply
  change (∑ x, (K.inner (eQ₂.symm y)).weight (eQ₁.symm x) *
    ∑ a, if K.accepts (eQ₁.symm x) (eQ₂.symm y) (eA₁.symm a) (eA₂.symm b)
      then f x a else 0) = _
  refine Fintype.sum_equiv eQ₁.symm _ _ ?_
  intro x
  simp only [Equiv.apply_symm_apply]
  congr 1
  refine Fintype.sum_equiv eA₁.symm _ _ ?_
  intro a
  simp only [Equiv.apply_symm_apply]

theorem energy_reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) (f : R₁ → B₁ → ℝ) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).energy f =
      K.energy (fun x a => f (eQ₁ x) (eA₁ a)) := by
  classical
  unfold energy
  simp_rw [apply_reindex]
  change (∑ y, K.outer.weight (eQ₂.symm y) *
    ∑ b, K.apply (fun x a => f (eQ₁ x) (eA₁ a)) (eQ₂.symm y) (eA₂.symm b) ^ 2) = _
  refine Fintype.sum_equiv eQ₂.symm _ _ ?_
  intro y
  congr 1
  exact Fintype.sum_equiv eA₂.symm _ _ (fun _ => rfl)

theorem assignmentEnergy_reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) (labels : R₁ → B₁) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).assignmentEnergy labels =
      K.assignmentEnergy (fun x => eA₁.symm (labels (eQ₁ x))) := by
  classical
  unfold assignmentEnergy
  rw [energy_reindex]
  congr 1
  funext x a
  unfold assignment
  have h : labels (eQ₁ x) = eA₁ a ↔ eA₁.symm (labels (eQ₁ x)) = a := by
    constructor
    · intro ha
      rw [ha, Equiv.symm_apply_apply]
    · intro ha
      calc
        labels (eQ₁ x) = eA₁ (eA₁.symm (labels (eQ₁ x))) :=
          (eA₁.apply_symm_apply _).symm
        _ = eA₁ a := congrArg eA₁ ha
  rw [h]

/-- No strategy is lost under bijective question and answer encodings. -/
theorem collisionValue_reindex [Nonempty A₁] [Nonempty B₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).collisionValue = K.collisionValue := by
  classical
  apply le_antisymm
  · apply ((K.reindex eQ₁ eQ₂ eA₁ eA₂).collisionValue_le_iff _).2
    intro labels
    rw [assignmentEnergy_reindex]
    exact K.assignmentEnergy_le_collisionValue _
  · apply (K.collisionValue_le_iff _).2
    intro labels
    have h := (K.reindex eQ₁ eQ₂ eA₁ eA₂).assignmentEnergy_le_collisionValue
      (fun x => eA₁ (labels (eQ₁.symm x)))
    simpa only [assignmentEnergy_reindex, Equiv.symm_apply_apply] using h

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-! A conjunction product cannot have greater classical value than either
factor. The proof freezes the other factor's question pair as a shared random
seed, obtaining ordinary local strategies and then using finite derandomization.
No assertion of independence of success events is used. -/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace FiniteLaw

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

theorem probability_product_eq_left_expectation
    (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ) (event : Ω × Γ → Bool) :
    (μ.product ν).probability event =
      μ.expectation (fun x => ν.probability (fun y => event (x, y))) := by
  simp only [FiniteDistribution.probability, FiniteDistribution.product,
    FiniteDistribution.expectation, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : event (x, y) = true <;> simp [h]

theorem probability_product_eq_right_expectation
    (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ) (event : Ω × Γ → Bool) :
    (μ.product ν).probability event =
      ν.expectation (fun y => μ.probability (fun x => event (x, y))) := by
  simp only [FiniteDistribution.probability, FiniteDistribution.product,
    FiniteDistribution.expectation, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : event (x, y) = true <;> simp [h, mul_comm]

theorem expectation_mono (μ : FiniteDistribution Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : μ.expectation f ≤ μ.expectation g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) (μ.nonnegative x)

end FiniteLaw

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

def leftFactorStrategy
    (s : Strategy (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂))
    (r : R₁ × R₂) : Strategy Q₁ Q₂ A₁ A₂ :=
  (fun x => (s.1 (x, r.1)).1, fun y => (s.2 (y, r.2)).1)

def rightFactorStrategy
    (s : Strategy (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂))
    (q : Q₁ × Q₂) : Strategy R₁ R₂ B₁ B₂ :=
  (fun x => (s.1 (q.1, x)).2, fun y => (s.2 (q.2, y)).2)

theorem success_product_le_left [Nonempty A₁] [Nonempty A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (s : Strategy (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂)) :
    (product G H).success s ≤ G.value := by
  change ((G.questions.product H.questions).transport productQuestionEquiv).probability _ ≤ _
  rw [FiniteDistribution.probability_transport,
    FiniteLaw.probability_product_eq_right_expectation]
  calc
    _ ≤ H.questions.expectation (fun r => G.success (leftFactorStrategy s r)) := by
      apply FiniteLaw.expectation_mono
      intro r
      apply FiniteDistribution.probability_mono
      intro q h
      exact (Bool.and_eq_true_iff.mp h).1
    _ ≤ G.value := G.randomized_success_le_value H.questions (leftFactorStrategy s)

theorem success_product_le_right [Nonempty B₁] [Nonempty B₂]
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (s : Strategy (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂)) :
    (product G H).success s ≤ H.value := by
  change ((G.questions.product H.questions).transport productQuestionEquiv).probability _ ≤ _
  rw [FiniteDistribution.probability_transport,
    FiniteLaw.probability_product_eq_left_expectation]
  calc
    _ ≤ G.questions.expectation (fun q => H.success (rightFactorStrategy s q)) := by
      apply FiniteLaw.expectation_mono
      intro q
      apply FiniteDistribution.probability_mono
      intro r h
      exact (Bool.and_eq_true_iff.mp h).2
    _ ≤ H.value := H.randomized_success_le_value G.questions (rightFactorStrategy s)

theorem product_value_le_min [Nonempty A₁] [Nonempty A₂]
    [Nonempty B₁] [Nonempty B₂]
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂) :
    (product G H).value ≤ min G.value H.value := by
  apply ((product G H).value_le_iff _).2
  intro s
  exact le_min (success_product_le_left G H s) (success_product_le_right G H s)

end
end UniqueGamesTheorem.Repetition

end

section

/-! Comparison of the actual classical game value with the squared collision
norm. Both directions are proved for the normalized conditional kernel, including
partial projection constraints and zero-weight questions. -/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

theorem sq_expectation_le_expectation_sq {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) (f : Ω → ℝ) :
    μ.expectation f ^ 2 ≤ μ.expectation (fun x => f x ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := (Finset.univ : Finset Ω))
    (r := fun x => μ.weight x * f x)
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (fun x _ => μ.nonnegative x)
    (fun x _ => mul_nonneg (μ.nonnegative x) (sq_nonneg _))
    (fun x _ => by ring_nf; exact le_rfl)
  simpa only [μ.normalized, one_mul, FiniteDistribution.expectation] using h

theorem apply_assignment_nonneg (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (y : Q₂) (b : A₂) :
    0 ≤ K.apply (assignment labels) y b := by
  rw [apply_assignment]
  exact (K.inner y).probability_nonnegative (fun x => K.accepts x y (labels x) b)

/-- The projected distribution has total mass at most one; missing mass is the
possibility that a partial projection rejects the chosen left answer. -/
theorem sum_apply_assignment_le_one (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (y : Q₂) :
    (∑ b, K.apply (assignment labels) y b) ≤ 1 := by
  classical
  simp only [apply_assignment]
  rw [Finset.sum_comm, ← (K.inner y).normalized]
  apply Finset.sum_le_sum
  intro x _
  by_cases hex : ∃ b, K.accepts x y (labels x) b = true
  · obtain ⟨b₀, hb₀⟩ := hex
    have hiff : ∀ b, K.accepts x y (labels x) b = true ↔ b = b₀ := by
      intro b
      constructor
      · intro hb
        exact K.projection x y (labels x) b b₀ hb hb₀
      · rintro rfl
        exact hb₀
    simp only [hiff]
    simp
  · have hnone : ∀ b, K.accepts x y (labels x) b ≠ true := by
      intro b hb
      exact hex ⟨b, hb⟩
    simpa [hnone] using (K.inner y).nonnegative x

theorem success_eq_outer_apply (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (s : Strategy Q₁ Q₂ A₁ A₂) :
    K.toGame.success s =
      K.outer.expectation (fun y => K.apply (assignment s.1) y (s.2 y)) := by
  classical
  simp only [Game.success, Game.wins, toGame, FiniteDistribution.probability,
    FiniteDistribution.expectation, apply_assignment, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : K.accepts x y (s.1 x) (s.2 y) = true <;> simp [h]

theorem success_sq_le_assignmentEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (s : Strategy Q₁ Q₂ A₁ A₂) :
    K.toGame.success s ^ 2 ≤ K.assignmentEnergy s.1 := by
  rw [success_eq_outer_apply]
  calc
    _ ≤ K.outer.expectation
        (fun y => K.apply (assignment s.1) y (s.2 y) ^ 2) :=
      sq_expectation_le_expectation_sq K.outer _
    _ ≤ K.assignmentEnergy s.1 := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.outer.nonnegative y)
      exact Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ (s.2 y))

theorem value_sq_le_collisionValue [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    K.toGame.value ^ 2 ≤ K.collisionValue := by
  obtain ⟨s, hs⟩ := K.toGame.exists_optimal_strategy
  rw [← hs]
  exact (K.success_sq_le_assignmentEnergy s).trans (K.assignmentEnergy_le_collisionValue s.1)

/-- Choose the actual best right answer separately at each right question. -/
theorem exists_best_response [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (labels : Q₁ → A₁) :
    ∃ answers : Q₂ → A₂, ∀ y b,
      K.apply (assignment labels) y b ≤ K.apply (assignment labels) y (answers y) := by
  classical
  have h : ∀ y, ∃ b : A₂, ∀ b',
      K.apply (assignment labels) y b' ≤ K.apply (assignment labels) y b := by
    intro y
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset A₂)) Finset.univ_nonempty
      (fun b => K.apply (assignment labels) y b)
    refine ⟨b, fun b' => ?_⟩
    rw [← hb]
    exact Finset.le_sup' _ (Finset.mem_univ b')
  exact ⟨fun y => Classical.choose (h y), fun y b => Classical.choose_spec (h y) b⟩

theorem assignmentEnergy_le_value [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (labels : Q₁ → A₁) :
    K.assignmentEnergy labels ≤ K.toGame.value := by
  obtain ⟨answers, hanswers⟩ := K.exists_best_response labels
  calc
    _ ≤ K.toGame.success (labels, answers) := by
      rw [success_eq_outer_apply]
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.outer.nonnegative y)
      calc
        _ ≤ ∑ b, K.apply (assignment labels) y b *
            K.apply (assignment labels) y (answers y) := by
          apply Finset.sum_le_sum
          intro b _
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hanswers y b)
            (K.apply_assignment_nonneg labels y b)
        _ = (∑ b, K.apply (assignment labels) y b) *
            K.apply (assignment labels) y (answers y) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * K.apply (assignment labels) y (answers y) :=
          mul_le_mul_of_nonneg_right (K.sum_apply_assignment_le_one labels y)
            (K.apply_assignment_nonneg labels y (answers y))
        _ = _ := one_mul _
    _ ≤ K.toGame.value := K.toGame.success_le_value _

theorem collisionValue_le_value [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    K.collisionValue ≤ K.toGame.value :=
  (K.collisionValue_le_iff _).mpr K.assignmentEnergy_le_value

theorem collisionValue_le_one [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : K.collisionValue ≤ 1 :=
  K.collisionValue_le_value.trans K.toGame.value_le_one

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-!
Determinization of a nonnegative vector with one label chosen per vertex.
Every vertex retains its total mass. The objective is an arbitrary nonnegative
weighted sum of squares of linear functionals, so coefficients may have either
sign. Sampling complete label tables gives the original vector as its mean;
finite variance and an attained maximum then supply a deterministic table.
-/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open UniqueGamesTheorem.Foundations.Games

noncomputable section

variable {V A T : Type*} [Fintype V] [Fintype A] [Fintype T]

/-- The mass at each vertex, before or after determinization. -/
def rowMass (h : V → A → ℝ) (v : V) : ℝ := ∑ a, h v a

/-- Move the full mass of each row to its selected label. -/
def deterministicVector [DecidableEq A] (h : V → A → ℝ) (labels : V → A)
    (v : V) (a : A) : ℝ :=
  if a = labels v then rowMass h v else 0

omit [Fintype V] in
@[simp] theorem deterministicVector_rowMass [DecidableEq A]
    (h : V → A → ℝ) (labels : V → A) (v : V) :
    rowMass (deterministicVector h labels) v = rowMass h v := by
  simp [rowMass, deterministicVector]

omit [Fintype V] in
theorem rowMass_nonnegative (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a) (v : V) :
    0 ≤ rowMass h v :=
  Finset.sum_nonneg (fun a _ => hh v a)

omit [Fintype V] in
theorem deterministicVector_nonnegative [DecidableEq A] (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (labels : V → A) (v : V) (a : A) :
    0 ≤ deterministicVector h labels v a := by
  unfold deterministicVector
  split
  · exact rowMass_nonnegative h hh v
  · exact le_rfl

@[simp] theorem deterministicVector_linear_image [DecidableEq A]
    (h : V → A → ℝ) (labels : V → A) (c : V → A → ℝ) :
    (∑ v, ∑ a, c v a * deterministicVector h labels v a) =
      ∑ v, c v (labels v) * rowMass h v := by
  simp [deterministicVector, mul_ite]

omit [Fintype V] in
theorem entry_eq_zero_of_rowMass_eq_zero (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (v : V) (hz : rowMass h v = 0) (a : A) :
    h v a = 0 := by
  have hle : h v a ≤ rowMass h v :=
    Finset.single_le_sum (fun b _ => hh v b) (Finset.mem_univ a)
  exact le_antisymm (hz ▸ hle) (hh v a)

/-- A zero row is harmless and uses a fixed fallback label. -/
def rowLaw [Nonempty A] (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (v : V) : FiniteDistribution A := by
  classical
  exact if hz : rowMass h v = 0 then
    { weight := fun a => if a = Classical.choice (inferInstance : Nonempty A) then 1 else 0
      nonnegative := fun a => by split <;> norm_num
      normalized := by simp }
  else
    { weight := fun a => h v a / rowMass h v
      nonnegative := fun a => div_nonneg (hh v a) (rowMass_nonnegative h hh v)
      normalized := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ hz }

omit [Fintype V] in
theorem rowLaw_expectation_mul_mass [Nonempty A] (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (v : V) (f : A → ℝ) :
    (rowLaw h hh v).expectation (fun a => f a * rowMass h v) =
      ∑ a, f a * h v a := by
  classical
  by_cases hz : rowMass h v = 0
  · have he : ∀ a, h v a = 0 := entry_eq_zero_of_rowMass_eq_zero h hh v hz
    simp [FiniteDistribution.expectation, hz, he]
  · simp only [rowLaw, hz, ↓reduceDIte, FiniteDistribution.expectation]
    apply Finset.sum_congr rfl
    intro a _
    field_simp [hz]

/-- Finite Jensen for the square, proved by expanding nonnegative variance. -/
theorem square_expectation_le {Ω : Type*} [Fintype Ω]
    (law : FiniteDistribution Ω) (f : Ω → ℝ) :
    law.expectation f ^ 2 ≤ law.expectation (fun x => f x ^ 2) := by
  let m := law.expectation f
  have h : 0 ≤ law.expectation (fun x => (f x - m) ^ 2) := by
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (law.nonnegative x) (sq_nonneg _)
  have he : law.expectation (fun x => (f x - m) ^ 2) =
      law.expectation (fun x => f x ^ 2) - m ^ 2 := by
    unfold FiniteDistribution.expectation
    calc
      _ = ∑ x, ((law.weight x * f x ^ 2 - 2 * m * (law.weight x * f x)) +
          law.weight x * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, law.normalized]
        change (law.expectation (fun x => f x ^ 2) - 2 * m * m) + 1 * m ^ 2 = _
        simp only [FiniteDistribution.expectation]
        ring
  rw [he] at h
  dsimp [m] at h
  linarith

theorem exists_expectation_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (law : FiniteDistribution Ω) (f : Ω → ℝ) :
    ∃ x, law.expectation f ≤ f x := by
  classical
  let M := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset Ω)) Finset.univ_nonempty f
  refine ⟨x, ?_⟩
  calc
    law.expectation f ≤ ∑ y, law.weight y * M := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' f (Finset.mem_univ y)) (law.nonnegative y)
    _ = M := by rw [← Finset.sum_mul, law.normalized, one_mul]
    _ = f x := hx

/-- One label per vertex preserves every row's mass and can only improve the
nonnegative weighted squared image under any fixed linear map. In particular,
the same theorem applies separately at each coordinate of a vector-valued
assignment; no product or independence property of those coordinates is used. -/
theorem exists_deterministic_preserving_mass [Nonempty A]
    (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (c : T → V → A → ℝ) :
    ∃ labels : V → A,
      (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
        ∑ t, w t * (∑ v, c t v (labels v) * rowMass h v) ^ 2 := by
  classical
  let law := FiniteDistribution.table (rowLaw h hh)
  let X (t : T) (labels : V → A) : ℝ :=
    ∑ v, c t v (labels v) * rowMass h v
  have hmean (t : T) : law.expectation (X t) = ∑ v, ∑ a, c t v a * h v a := by
    change (∑ labels : V → A, law.weight labels *
      ∑ v, c t v (labels v) * rowMass h v) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    change (FiniteDistribution.table (rowLaw h hh)).expectation
      (fun labels => c t v (labels v) * rowMass h v) = _
    exact (FiniteDistribution.expectation_table_eval (rowLaw h hh) v
      (fun a => c t v a * rowMass h v)).trans
        (rowLaw_expectation_mul_mass h hh v (c t v))
  have hjensen (t : T) : (∑ v, ∑ a, c t v a * h v a) ^ 2 ≤
      law.expectation (fun labels => X t labels ^ 2) := by
    rw [← hmean]
    exact square_expectation_le law (X t)
  have hsum : (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
      ∑ t, w t * law.expectation (fun labels => X t labels ^ 2) := by
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_left (hjensen t) (hw t)
  have heq : (∑ t, w t * law.expectation (fun labels => X t labels ^ 2)) =
      law.expectation (fun labels => ∑ t, w t * X t labels ^ 2) := by
    unfold FiniteDistribution.expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro labels _
    apply Finset.sum_congr rfl
    intro t _
    ring
  obtain ⟨labels, hlabels⟩ := exists_expectation_le law
    (fun labels => ∑ t, w t * X t labels ^ 2)
  rw [heq] at hsum
  exact ⟨labels, hsum.trans hlabels⟩

/-- The same conclusion stated directly as a deterministic nonnegative vector.
Its row masses are exactly those of the original vector. -/
theorem exists_deterministic_vector [Nonempty A] [DecidableEq A]
    (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (c : T → V → A → ℝ) :
    ∃ labels : V → A,
      (∀ v a, 0 ≤ deterministicVector h labels v a) ∧
      (∀ v, rowMass (deterministicVector h labels) v = rowMass h v) ∧
      (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
        ∑ t, w t * (∑ v, ∑ a, c t v a * deterministicVector h labels v a) ^ 2 := by
  obtain ⟨labels, hlabels⟩ := exists_deterministic_preserving_mass h hh w hw c
  refine ⟨labels, deterministicVector_nonnegative h hh labels,
    deterministicVector_rowMass h labels, ?_⟩
  simpa only [deterministicVector_linear_image] using hlabels

end

end UniqueGamesTheorem.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.RoundingPaddingLemmas
section

namespace OAI

section

/-! Finite vertex-specific padding of nonnegative vectors to unit squared row
mass. The new coordinates can only increase any nonnegative relation energy. -/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {V A Ω E : Type*} [Fintype V] [Fintype Ω] [Fintype E]

def rowSquareMass (f : V → Ω → ℝ) (v : V) : ℝ := ∑ ω, (f v ω) ^ 2

def paddedAmplitude [DecidableEq V] (f : V → Ω → ℝ) (v : V) : Ω ⊕ V → ℝ
  | Sum.inl ω => f v ω
  | Sum.inr w => if v = w then Real.sqrt (1 - rowSquareMass f v) else 0

def paddedLabel (a : V → Ω → A) (fallback : A) (v : V) : Ω ⊕ V → A
  | Sum.inl ω => a v ω
  | Sum.inr _ => fallback

omit [Fintype V] in
theorem paddedAmplitude_nonnegative [DecidableEq V] (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (v : V) (ω : Ω ⊕ V) :
    0 ≤ paddedAmplitude f v ω := by
  cases ω with
  | inl ω => exact hf v ω
  | inr w =>
      simp only [paddedAmplitude]
      split
      · exact Real.sqrt_nonneg _
      · exact le_rfl

theorem paddedAmplitude_row [DecidableEq V] (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v ≤ 1) (v : V) :
    rowSquareMass (paddedAmplitude f) v = 1 := by
  have hs : Real.sqrt (1 - rowSquareMass f v) ^ 2 = 1 - rowSquareMass f v :=
    Real.sq_sqrt (sub_nonneg.mpr (hrow v))
  simp only [rowSquareMass] at hs
  simp only [rowSquareMass, Fintype.sum_sum_type, paddedAmplitude]
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ v), hs]
  ring

def pairEnergy (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) : ℝ :=
  ν.expectation fun e => ∑ ω,
    if R e (a (left e) ω) (a (right e) ω)
      then f (left e) ω * f (right e) ω else 0

def pairOverlap (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) : ℝ :=
  ν.expectation fun e => ∑ ω,
    if R e (a (left e) ω) (a (right e) ω)
      then min ((f (left e) ω) ^ 2) ((f (right e) ω) ^ 2) else 0

omit [Fintype V] in
theorem pairEnergy_nonnegative (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) : 0 ≤ pairEnergy ν left right R a f := by
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg (ν.nonnegative e)
  apply Finset.sum_nonneg
  intro ω _
  split
  · exact mul_nonneg (hf (left e) ω) (hf (right e) ω)
  · exact le_rfl

theorem pairEnergy_le_padded [DecidableEq V] (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (fallback : A) :
    pairEnergy ν left right R a f ≤
      pairEnergy ν left right R (paddedLabel a fallback) (paddedAmplitude f) := by
  unfold pairEnergy FiniteDistribution.expectation
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (ν.nonnegative e)
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [paddedLabel, paddedAmplitude]
  have hnonneg : 0 ≤ ∑ w : V,
      if R e fallback fallback then
        (if left e = w then Real.sqrt (1 - rowSquareMass f (left e)) else 0) *
          (if right e = w then Real.sqrt (1 - rowSquareMass f (right e)) else 0)
      else 0 := by
    apply Finset.sum_nonneg
    intro w _
    split
    · exact mul_nonneg (paddedAmplitude_nonnegative f hf (left e) (Sum.inr w))
        (paddedAmplitude_nonnegative f hf (right e) (Sum.inr w))
    · exact le_rfl
  exact le_add_of_nonneg_right hnonneg

end
end UniqueGamesTheorem.Repetition

end

section

/-! Flatten the genuine finite occurrence law together with the auxiliary
coordinate into the Cheeger inequality. The occurrence may retain hidden
information; both endpoint label tables still depend only on their vertex. -/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {V A Ω E : Type*} [Fintype V] [Fintype Ω] [Fintype E]

omit [Fintype V] in
theorem pairQuadraticMass_eq_one (ν : FiniteDistribution E) (left right : E → V)
    (f : V → Ω → ℝ) (hrow : ∀ v, rowSquareMass f v = 1) :
    Analytic.quadraticMass (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2) = 1 := by
  unfold Analytic.quadraticMass
  rw [Fintype.sum_prod_type]
  have he (e : E) :
      (∑ ω, ν.weight e * ((f (left e) ω) ^ 2 + (f (right e) ω) ^ 2) / 2) =
        ν.weight e := by
    calc
      _ = ν.weight e *
          ((∑ ω, (f (left e) ω) ^ 2) + (∑ ω, (f (right e) ω) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, mul_add, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_mul]
      _ = ν.weight e := by
        change ν.weight e * (rowSquareMass f (left e) + rowSquareMass f (right e)) / 2 = _
        rw [hrow, hrow]
        ring
  simp_rw [he]
  exact ν.normalized

omit [Fintype V] in
theorem pairGatedCorrelation_eq_energy (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) :
    Analytic.gatedCorrelation (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
      (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2)) =
      pairEnergy ν left right R a f := by
  simp only [Analytic.gatedCorrelation, pairEnergy, FiniteDistribution.expectation,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

omit [Fintype V] in
theorem pairGatedMinimum_eq_overlap (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) :
    Analytic.gatedMinimum (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
      (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2)) =
      pairOverlap ν left right R a f := by
  simp only [Analytic.gatedMinimum, pairOverlap, FiniteDistribution.expectation,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero]

omit [Fintype V] in
theorem pairEnergy_le_one_of_unit_rows (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v = 1) : pairEnergy ν left right R a f ≤ 1 := by
  have h := Analytic.gatedCorrelation_le_mass (fun p : E × Ω => ν.weight p.1)
    (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
    (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2))
    (fun p => ν.nonnegative p.1)
  rw [pairGatedCorrelation_eq_energy, pairQuadraticMass_eq_one ν left right f hrow] at h
  exact h

omit [Fintype V] in
/-- The overlap used by finite threshold sampling is large whenever the
actual weighted occurrence energy is large. -/
theorem pairOverlap_ge_energy (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v = 1) :
    1 - Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
      pairOverlap ν left right R a f := by
  have h := Analytic.gatedMinimum_unit_mass (fun p : E × Ω => ν.weight p.1)
    (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
    (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2))
    (fun p => ν.nonnegative p.1) (fun p => hf (left p.1) p.2)
    (fun p => hf (right p.1) p.2) (pairQuadraticMass_eq_one ν left right f hrow)
  rw [pairGatedCorrelation_eq_energy, pairGatedMinimum_eq_overlap] at h
  exact h

end
end UniqueGamesTheorem.Repetition

end

section

/-!
The collision norm as an actual finite distribution on symmetrized edges.
An edge retains the hidden common right question, while each label remains a
function of its own left question.  Projection uniqueness turns the sum over
common right answers into a Boolean compatibility predicate exactly.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open Foundations.Games
open scoped BigOperators

noncomputable section

open scoped Classical

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

abbrev SymmetricEdge (Q₁ Q₂ : Type*) := Q₂ × Q₁ × Q₁

def symmetricLeft (e : SymmetricEdge Q₁ Q₂) : Q₁ := e.2.1

def symmetricRight (e : SymmetricEdge Q₁ Q₂) : Q₁ := e.2.2

def symmetricDistribution (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    FiniteDistribution (SymmetricEdge Q₁ Q₂) where
  weight e := K.outer.weight e.1 * (K.inner e.1).weight e.2.1 *
    (K.inner e.1).weight e.2.2
  nonnegative e := mul_nonneg
    (mul_nonneg (K.outer.nonnegative _) ((K.inner _).nonnegative _))
    ((K.inner _).nonnegative _)
  normalized := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ y, K.outer.weight y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ x, K.outer.weight y * (K.inner y).weight x := by
            apply Finset.sum_congr rfl
            intro x _
            dsimp only
            rw [← Finset.mul_sum, (K.inner y).normalized, mul_one]
          _ = K.outer.weight y := by
            rw [← Finset.mul_sum, (K.inner y).normalized, mul_one]
      _ = 1 := K.outer.normalized

def symmetricAccept (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (e : SymmetricEdge Q₁ Q₂) (a a' : A₁) : Bool := by
  classical
  exact decide (∃ b, K.accepts e.2.1 e.1 a b = true ∧
    K.accepts e.2.2 e.1 a' b = true)

/-- A coordinate has one possible nonzero label at each question. -/
def singleLabelVector (a : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ)
    (ω : Ω) (x : Q₁) (b : A₁) : ℝ := by
  classical
  exact if a x ω = b then f x ω else 0

theorem sum_projection_gates (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (y : Q₂) (x x' : Q₁) (a a' : A₁) (r s : ℝ) :
    (∑ b, (if K.accepts x y a b then r else 0) *
      (if K.accepts x' y a' b then s else 0)) =
        if K.symmetricAccept (y, x, x') a a' then r * s else 0 := by
  classical
  by_cases hex : ∃ b, K.accepts x y a b = true ∧ K.accepts x' y a' b = true
  · obtain ⟨b₀, hb₀, hb₀'⟩ := hex
    have hex' : ∃ b, K.accepts x y a b = true ∧ K.accepts x' y a' b = true :=
      ⟨b₀, hb₀, hb₀'⟩
    simp only [symmetricAccept, hex', decide_true, ite_true]
    calc
      _ = (if K.accepts x y a b₀ then r else 0) *
          (if K.accepts x' y a' b₀ then s else 0) := by
        apply Finset.sum_eq_single b₀
        · intro b _ hne
          have hb : K.accepts x y a b ≠ true := by
            intro hb
            exact hne (K.projection x y a b b₀ hb hb₀)
          simp [hb]
        · simp
      _ = r * s := by simp [hb₀, hb₀']
  · simp only [symmetricAccept, hex, decide_false, Bool.false_eq_true, ite_false]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : K.accepts x y a b = true
    · have hb' : K.accepts x' y a' b ≠ true := fun hb' => hex ⟨b, hb, hb'⟩
      simp [hb']
    · simp [hb]

theorem apply_single_label (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (f : Q₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => if labels x = a then f x else 0) y b =
      ∑ x, (K.inner y).weight x * (if K.accepts x y (labels x) b then f x else 0) := by
  classical
  unfold apply
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  calc
    _ = ∑ a, if labels x = a then
        (if K.accepts x y (labels x) b then f x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : labels x = a
      · subst a
        simp
      · simp [ha]
    _ = _ := by simp

theorem energy_single_label (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (f : Q₁ → ℝ) :
    K.energy (fun x a => if labels x = a then f x else 0) =
      K.symmetricDistribution.expectation (fun e =>
        if K.symmetricAccept e (labels (symmetricLeft e)) (labels (symmetricRight e))
          then f (symmetricLeft e) * f (symmetricRight e) else 0) := by
  classical
  have hexpand (y : Q₂) :
      (∑ b, (∑ x, (K.inner y).weight x *
        (if K.accepts x y (labels x) b then f x else 0)) ^ 2) =
      ∑ x, ∑ x', (K.inner y).weight x * (K.inner y).weight x' *
        (if K.symmetricAccept (y, x, x') (labels x) (labels x')
          then f x * f x' else 0) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    calc
      _ = (K.inner y).weight x * (K.inner y).weight x' *
          ∑ b, (if K.accepts x y (labels x) b then f x else 0) *
            (if K.accepts x' y (labels x') b then f x' else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [K.sum_projection_gates]
  unfold energy
  simp_rw [K.apply_single_label, hexpand]
  simp only [FiniteDistribution.expectation, symmetricDistribution,
    Fintype.sum_prod_type, symmetricLeft, symmetricRight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro x' _
  simp only [mul_assoc]
  rfl

/-- Coordinate expansion and the symmetrized edge law agree exactly. -/
theorem vectorEnergy_singleLabelVector (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (a : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ) :
    K.vectorEnergy (singleLabelVector a f) =
      pairEnergy K.symmetricDistribution symmetricLeft symmetricRight K.symmetricAccept a f := by
  classical
  unfold vectorEnergy singleLabelVector
  simp_rw [K.energy_single_label]
  unfold pairEnergy FiniteDistribution.expectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]

/-- Ordinary deterministic labelings give the collision assignment energy. -/
theorem symmetric_probability_eq_assignmentEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) :
    K.symmetricDistribution.probability (fun e =>
      K.symmetricAccept e (labels (symmetricLeft e)) (labels (symmetricRight e))) =
        K.assignmentEnergy labels := by
  classical
  change _ = K.energy (fun x a => if labels x = a then (1 : ℝ) else 0)
  rw [K.energy_single_label]
  simp only [FiniteDistribution.probability, FiniteDistribution.expectation,
    mul_ite, mul_one, mul_zero]

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-!
Apply finite positive-vector determinization to the actual projection kernel.
The target coordinates retain both the right question and the right answer.
The selected label may depend on the auxiliary coordinate, but only on its own
left question. Every question's squared vector mass is preserved exactly.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open scoped BigOperators

noncomputable section

open scoped Classical

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

/-- Explicit matrix coefficients of the projection operator. -/
def linearCoefficient (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (t : Q₂ × A₂) (x : Q₁) (a : A₁) : ℝ :=
  (K.inner t.1).weight x * (if K.accepts x t.1 a t.2 then 1 else 0)

theorem apply_eq_linearCoefficient_sum (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply h y b = ∑ x, ∑ a, K.linearCoefficient (y, b) x a * h x a := by
  unfold apply
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : K.accepts x y a b = true <;> simp [linearCoefficient, ha]

theorem energy_eq_linearCoefficient_sum (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) :
    K.energy h = ∑ t : Q₂ × A₂, K.outer.weight t.1 *
      (∑ x, ∑ a, K.linearCoefficient t x a * h x a) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← K.apply_eq_linearCoefficient_sum, ← Finset.mul_sum]
  rfl

/-- Scalar kernel determinization preserves the whole mass at every question. -/
theorem exists_energy_le_deterministicVector [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) (hh : ∀ x a, 0 ≤ h x a) :
    ∃ labels : Q₁ → A₁,
      K.energy h ≤ K.energy (deterministicVector h labels) := by
  classical
  obtain ⟨labels, _, _, hlabels⟩ := exists_deterministic_vector h hh
    (fun t : Q₂ × A₂ => K.outer.weight t.1)
    (fun t => K.outer.nonnegative t.1) K.linearCoefficient
  refine ⟨labels, ?_⟩
  rw [K.energy_eq_linearCoefficient_sum, K.energy_eq_linearCoefficient_sum]
  exact hlabels

/-- The amplitude at a question is the sum of its original label entries. -/
def vectorAmplitude (h : Ω → Q₁ → A₁ → ℝ) (x : Q₁) (ω : Ω) : ℝ :=
  rowMass (h ω) x

omit [Fintype Q₁] [Fintype Ω] in
theorem vectorAmplitude_nonnegative (h : Ω → Q₁ → A₁ → ℝ)
    (hh : ∀ ω x a, 0 ≤ h ω x a) (x : Q₁) (ω : Ω) :
    0 ≤ vectorAmplitude h x ω :=
  rowMass_nonnegative (h ω) (hh ω) x

omit [Fintype Q₁] in
@[simp] theorem rowSquareMass_vectorAmplitude (h : Ω → Q₁ → A₁ → ℝ) (x : Q₁) :
    rowSquareMass (vectorAmplitude h) x = vectorMass h x := rfl

/-- Auxiliary coordinates are determinized separately; they need not be
independent, normalized, or nonempty. -/
theorem exists_vectorEnergy_le_singleLabelVector [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Ω → Q₁ → A₁ → ℝ) (hh : ∀ ω x a, 0 ≤ h ω x a) :
    ∃ labels : Q₁ → Ω → A₁,
      K.vectorEnergy h ≤ K.vectorEnergy (singleLabelVector labels (vectorAmplitude h)) := by
  classical
  have hex (ω : Ω) := K.exists_energy_le_deterministicVector (h ω) (hh ω)
  let labels (ω : Ω) : Q₁ → A₁ := Classical.choose (hex ω)
  have hlabels (ω : Ω) : K.energy (h ω) ≤
      K.energy (deterministicVector (h ω) (labels ω)) := Classical.choose_spec (hex ω)
  refine ⟨fun x ω => labels ω x, ?_⟩
  apply Finset.sum_le_sum
  intro ω _
  have heq : deterministicVector (h ω) (labels ω) =
      singleLabelVector (fun x ω => labels ω x) (vectorAmplitude h) ω := by
    funext x a
    by_cases ha : a = labels ω x
    · simp [deterministicVector, singleLabelVector, vectorAmplitude, ha]
    · simp [deterministicVector, singleLabelVector, ha, Ne.symm ha]
  exact heq ▸ hlabels ω

/-- Package the deterministic labels, amplitudes, exact mass preservation, and
energy inequality for use by the finite threshold-rounding construction. -/
theorem exists_mass_preserving_singleLabelVector [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Ω → Q₁ → A₁ → ℝ) (hh : ∀ ω x a, 0 ≤ h ω x a) :
    ∃ (labels : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ),
      (∀ x ω, 0 ≤ f x ω) ∧
      (∀ x, rowSquareMass f x = vectorMass h x) ∧
      K.vectorEnergy h ≤ K.vectorEnergy (singleLabelVector labels f) := by
  obtain ⟨labels, hlabels⟩ := K.exists_vectorEnergy_le_singleLabelVector h hh
  exact ⟨labels, vectorAmplitude h, vectorAmplitude_nonnegative h hh,
    rowSquareMass_vectorAmplitude h, hlabels⟩

end

end UniqueGamesTheorem.Repetition.ProjectionKernel

end

end OAI
end


section
namespace OAI.UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games
noncomputable section
universe u
def TraceSeed (σ : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => σ × TraceSeed σ n
instance traceSeedFintype {σ : Type*} [Fintype σ] (n : Nat) : Fintype (TraceSeed σ n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (σ × TraceSeed σ n))
instance traceSeedUniqueZero {σ : Type*} : Unique (TraceSeed σ 0) :=
  inferInstanceAs (Unique PUnit)
def traceList {σ : Type*} : (n : Nat) → TraceSeed σ n → List σ
  | 0, _ => []
  | n + 1, seed => seed.1 :: traceList n seed.2
def traceSeedLaw {σ : Type*} [Fintype σ] (μ : FiniteDistribution σ) :
    (n : Nat) → FiniteDistribution (TraceSeed σ n)
  | 0 => { weight := fun _ => 1, nonnegative := by intro; norm_num,
           normalized := by simp }
  | n + 1 => μ.product (traceSeedLaw μ n)
theorem traceSeedLaw_expectation {σ : Type*} [Fintype σ]
    (μ : FiniteDistribution σ) (n : Nat) (f : List σ → ℝ) :
    (traceSeedLaw μ n).expectation (fun seed => f (traceList n seed)) =
      CorrelatedSampling.traceAverage μ.weight n f := by
  induction n generalizing f with
  | zero => simp [traceSeedLaw, traceList, FiniteDistribution.expectation,
      CorrelatedSampling.traceAverage]
  | succ n ih =>
      change (μ.product (traceSeedLaw μ n)).expectation
        (fun seed => f (seed.1 :: traceList n seed.2)) = _
      rw [FiniteDistribution.expectation_product]
      simp only [CorrelatedSampling.traceAverage, FiniteDistribution.expectation]
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      exact ih (fun xs => f (s :: xs))
end
end OAI.UniqueGamesTheorem.Foundations.Repetition
end

-- OAI.Computability.UniqueGames.Repetition.RoundingSampling
section

namespace OAI

section

/-!
Correlated rounding of finite partial assignments of equal density. A common
finite list of seeds is scanned locally at every vertex. An edge succeeds when
the first seed accepted by either endpoint is a jointly accepted good seed.
The finite truncation error is at most `(1 - density)^n`. Maximizing over the finite
set of deterministic labelings removes that error. No infinite random seed or
assumed rounding principle is used.
-/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open UniqueGamesTheorem.Foundations.CorrelatedSampling
open UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators

noncomputable section

variable {V S A : Type*} [Fintype V] [Fintype S] [Fintype A]

def partialPairMass (μ : FiniteDistribution S) (accept : V → S → Bool)
    (label : V → S → A) (R : V → V → A → A → Bool) (x y : V) : ℝ :=
  μ.probability (fun s => accept x s && accept y s && R x y (label x s) (label y s))

def partialEdgeMass {E : Type*} (μ : FiniteDistribution S) (accept : V → S → Bool)
    (label : V → S → A) (left right : E → V) (R : E → A → A → Bool) (e : E) : ℝ :=
  μ.probability (fun s => accept (left e) s && accept (right e) s &&
    R e (label (left e) s) (label (right e) s))

def partialLabelScore {E : Type*} [Fintype E] (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool) (f : V → A) : ℝ :=
  ν.probability (fun e => R e (f (left e)) (f (right e)))

def partialSample (accept : V → S → Bool) (label : V → S → A)
    (fallback : A) (proposals : List S) (v : V) : A :=
  localSample (accept v) (label v) fallback proposals

private theorem expectation_mono' {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expectation f ≤ μ.expectation g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) (μ.nonnegative x)

private theorem expectation_const' {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) (c : ℝ) : μ.expectation (fun _ => c) = c := by
  simp [FiniteDistribution.expectation, ← Finset.sum_mul, μ.normalized]

omit [Fintype V] [Fintype S] [Fintype A] in
private theorem first_good_relation_le (accept : V → S → Bool)
    (label : V → S → A) (R : V → V → A → A → Bool)
    (fallback : A) (x y : V) (proposals : List S) :
    goodFirstIndicator (fun s => accept x s || accept y s)
      (fun s => accept x s && accept y s && R x y (label x s) (label y s)) proposals ≤
    (if R x y (partialSample accept label fallback proposals x)
      (partialSample accept label fallback proposals y) then 1 else 0) := by
  classical
  cases hfirst : firstAccepted (fun s => accept x s || accept y s) proposals with
  | none =>
      simp only [goodFirstIndicator, hfirst]
      split <;> norm_num
  | some s =>
      by_cases hg : (accept x s && accept y s && R x y (label x s) (label y s)) = true
      · have hp : (accept x s = true ∧ accept y s = true) ∧
            R x y (label x s) (label y s) = true := by simpa using hg
        have hs := first_union_common (accept x) (accept y) proposals s hfirst hp.1.1 hp.1.2
        simp [goodFirstIndicator, hfirst, partialSample, localSample,
          hs.1, hs.2, hp.1.1, hp.1.2, hp.2]
      · simp only [goodFirstIndicator, hfirst, hg, Bool.false_eq_true, ite_false]
        split <;> norm_num

omit [Fintype V] [Fintype A] in
private theorem partial_mass_bounds (μ : FiniteDistribution S)
    (accept : V → S → Bool) (label : V → S → A)
    (R : V → V → A → A → Bool) (density : ℝ)
    (hdensity : ∀ v, μ.probability (accept v) = density) (x y : V) :
    0 ≤ partialPairMass μ accept label R x y ∧
    partialPairMass μ accept label R x y ≤ density ∧
    density ≤ μ.probability (fun s => accept x s || accept y s) ∧
    μ.probability (fun s => accept x s || accept y s) +
      partialPairMass μ accept label R x y ≤ 2 * density := by
  refine ⟨μ.probability_nonnegative _, ?_, ?_, ?_⟩
  · rw [← hdensity x]
    apply μ.probability_mono
    intro s hs
    have hp : (accept x s = true ∧ accept y s = true) ∧
        R x y (label x s) (label y s) = true := by simpa using hs
    exact hp.1.1
  · rw [← hdensity x]
    exact μ.probability_mono (fun s hs => by simp [hs])
  · calc
      _ ≤ μ.probability (accept x) + μ.probability (accept y) := by
        unfold partialPairMass FiniteDistribution.probability
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro s _
        cases hx : accept x s <;> cases hy : accept y s <;>
          cases hr : R x y (label x s) (label y s) <;>
          simp [hx, hy, hr]
        linarith [μ.nonnegative s]
      _ = 2 * density := by rw [hdensity x, hdensity y]; ring

private theorem partial_ratio_bound {g u density : ℝ} (hdensity : 0 < density)
    (hg : 0 ≤ g) (hlu : density ≤ u) (hug : u + g ≤ 2 * density) :
    2 * (g / density) - 1 ≤ g / u := by
  have hu : 0 < u := lt_of_lt_of_le hdensity hlu
  apply (le_div_iff₀ hu).2
  by_cases hsgn : 2 * (g / density) - 1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hsgn hu.le).trans hg
  · have hcoeff : 0 ≤ 2 * g - density := by
      have hd : 1 < 2 * g / density := by
        rw [mul_div_assoc]
        linarith
      have := (lt_div_iff₀ hdensity).mp hd
      linarith
    have hm := mul_le_mul_of_nonneg_left hug hcoeff
    have heq : (2 * (g / density) - 1) * u = ((2 * g - density) * u) / density := by
      field_simp [ne_of_gt hdensity]
    rw [heq]
    apply (div_le_iff₀ hdensity).2
    nlinarith [sq_nonneg (density - g)]

omit [Fintype V] [Fintype A] in
/-- Pointwise success bound for the actual shared finite first-accept sampler.
The relation may depend on the ordered pair and need not be symmetric. -/
theorem partialSample_pair_lower (μ : FiniteDistribution S)
    (accept : V → S → Bool) (label : V → S → A)
    (R : V → V → A → A → Bool) (fallback : A) (density : ℝ)
    (hdensity₀ : 0 < density) (hdensity : ∀ v, μ.probability (accept v) = density)
    (x y : V) (n : Nat) :
    2 * (partialPairMass μ accept label R x y / density) - 1 - (1 - density) ^ n ≤
      traceAverage μ.weight n (fun proposals =>
        if R x y (partialSample accept label fallback proposals x)
          (partialSample accept label fallback proposals y) then 1 else 0) := by
  classical
  let union : S → Bool := fun s => accept x s || accept y s
  let good : S → Bool := fun s =>
    accept x s && accept y s && R x y (label x s) (label y s)
  obtain ⟨hg, _, hlu, hug⟩ := partial_mass_bounds μ accept label R density hdensity x y
  have hu : 0 < eventMass μ.weight union := lt_of_lt_of_le hdensity₀ hlu
  have hm : eventMass μ.weight (fun s => union s && good s) =
      partialPairMass μ accept label R x y := by
    unfold eventMass partialPairMass FiniteDistribution.probability
    apply Finset.sum_congr rfl
    intro s _
    cases hx : accept x s <;> cases hy : accept y s <;> simp [union, good, hx, hy]
  have hfirst := goodFirstMass_lower_bound μ.weight union good
    μ.nonnegative μ.normalized hu n
  rw [hm] at hfirst
  have hactual := traceAverage_mono μ.weight μ.nonnegative n _ _
    (first_good_relation_le accept label R fallback x y)
  rw [goodFirstIndicator_law μ.weight _ _ μ.normalized n] at hactual
  have hcompl := eventMass_complement μ.weight union μ.normalized
  have hre : eventMass μ.weight (fun s => !(union s)) ≤ 1 - density := by
    change density ≤ eventMass μ.weight union at hlu
    linarith
  have hp := pow_le_pow_left₀
    (eventMass_nonneg μ.weight (fun s => !(union s)) μ.nonnegative) hre n
  have hr := partial_ratio_bound hdensity₀ hg hlu hug
  change 2 * (partialPairMass μ accept label R x y / density) - 1 ≤
    partialPairMass μ accept label R x y / eventMass μ.weight union at hr
  change goodFirstMass μ.weight union good n ≤ _ at hactual
  linarith

private theorem expectation_partial_lower {E : Type*} [Fintype E]
    (ν : FiniteDistribution E) (g : E → ℝ) (density tail : ℝ) :
    ν.expectation (fun xy => 2 * (g xy / density) - 1 - tail) =
      2 * (ν.expectation g / density) - 1 - tail := by
  unfold FiniteDistribution.expectation
  calc
    _ = ∑ xy, (2 / density * (ν.weight xy * g xy) - (1 + tail) * ν.weight xy) := by
      apply Finset.sum_congr rfl
      intro xy _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ν.normalized]
      ring

/-- Finite partial-assignment correlated rounding. Every vertex has acceptance
probability `density`. The normalized accepted good-pair mass `T` gives an actual
deterministic labeling with success at least `2*T - 1`. -/
theorem exists_labeling_ge_partial {E : Type*} [Fintype E] [Nonempty V] [Nonempty A]
    (μ : FiniteDistribution S) (ν : FiniteDistribution E)
    (accept : V → S → Bool) (label : V → S → A)
    (left right : E → V) (R : E → A → A → Bool) (density : ℝ) (hdensity₀ : 0 < density)
    (hdensity : ∀ v, μ.probability (accept v) = density) :
    ∃ f : V → A,
      2 * (ν.expectation (partialEdgeMass μ accept label left right R) / density) - 1 ≤
        partialLabelScore ν left right R f := by
  classical
  let fallback : A := Classical.choice inferInstance
  obtain ⟨best, _, hbest⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (V → A))) Finset.univ_nonempty (partialLabelScore ν left right R)
  have hmax (f : V → A) :
      partialLabelScore ν left right R f ≤ partialLabelScore ν left right R best := by
    rw [← hbest]
    exact Finset.le_sup' (partialLabelScore ν left right R) (Finset.mem_univ f)
  have hbounded (n : Nat) :
      2 * (ν.expectation (partialEdgeMass μ accept label left right R) / density) - 1 -
        (1 - density) ^ n ≤ partialLabelScore ν left right R best := by
    let seeds := traceSeedLaw μ n
    let sample := fun seed => partialSample accept label fallback (traceList n seed)
    have hpoint (e : E) := partialSample_pair_lower μ accept label (fun _ _ => R e)
      fallback density hdensity₀ hdensity (left e) (right e) n
    change ∀ e : E, 2 * (partialEdgeMass μ accept label left right R e / density) - 1 -
      (1 - density) ^ n ≤ traceAverage μ.weight n (fun proposals =>
        if R e (partialSample accept label fallback proposals (left e))
          (partialSample accept label fallback proposals (right e)) then 1 else 0) at hpoint
    have hlower := expectation_mono' ν hpoint
    rw [expectation_partial_lower] at hlower
    have hswitch :
        ν.expectation (fun e => traceAverage μ.weight n (fun proposals =>
          if R e (partialSample accept label fallback proposals (left e))
            (partialSample accept label fallback proposals (right e)) then 1 else 0)) =
        seeds.expectation (fun seed => partialLabelScore ν left right R (sample seed)) := by
      simp_rw [← traceSeedLaw_expectation μ n]
      rw [FiniteDistribution.expectation_comm]
      apply FiniteDistribution.expectation_congr
      intro seed
      simp [partialLabelScore, FiniteDistribution.probability,
        FiniteDistribution.expectation, sample, mul_ite]
    rw [hswitch] at hlower
    have hupper := expectation_mono' seeds (fun seed => hmax (sample seed))
    rw [expectation_const'] at hupper
    exact hlower.trans hupper
  refine ⟨best, ?_⟩
  have hdensity₁ : density ≤ 1 := by
    rw [← hdensity (Classical.choice (inferInstance : Nonempty V))]
    exact μ.probability_le_one _
  by_contra hn
  have hgap : 0 <
      (2 * (ν.expectation (partialEdgeMass μ accept label left right R) / density) - 1) -
        partialLabelScore ν left right R best := sub_pos.mpr (lt_of_not_ge hn)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - density)
    (by linarith : 1 - density < 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hgap)).exists
  linarith [hbounded n]

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.RoundingThresholdLemmas
section

namespace OAI

section

/-!
Exact finite threshold expansion for unit vectors.  A shared seed chooses one
coordinate and one atom of the common threshold partition.  Squared amplitudes
are acceptance probabilities, and joint acceptance has the coordinatewise
minimum law.  The construction permits arbitrary vertex-dependent labels and
arbitrary relations between their labels.
-/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations Games CorrelatedSampling

noncomputable section

variable {V Ω A : Type*} [Fintype V] [Fintype Ω]

/-- All squared amplitudes, including repetitions, determine a single shared
finite threshold partition. -/
def thresholdLevels (f : V → Ω → ℝ) : List ℝ := by
  classical
  exact (Finset.univ : Finset (V × Ω)).toList.map (fun p => f p.1 p.2 ^ 2)

theorem square_mem_thresholdLevels (f : V → Ω → ℝ) (x : V) (ω : Ω) :
    f x ω ^ 2 ∈ thresholdLevels f := by
  classical
  apply List.mem_map.mpr
  exact ⟨(x, ω), by simp, rfl⟩

/-- The seed is a coordinate and a finite threshold interval. -/
abbrev ThresholdSeed (f : V → Ω → ℝ) := RectangleSeed (thresholdLevels f) Ω

def thresholdDistribution [Nonempty Ω] (f : V → Ω → ℝ) :
    FiniteDistribution (ThresholdSeed f) := rectangleDistribution (thresholdLevels f)

theorem thresholdSeed_nonempty [Nonempty Ω] (f : V → Ω → ℝ) :
    Nonempty (ThresholdSeed f) := by
  have hsum : (∑ seed, (thresholdDistribution f).weight seed) ≠ 0 := by
    rw [(thresholdDistribution f).normalized]
    norm_num
  obtain ⟨seed, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨seed⟩

def thresholdAccept (f : V → Ω → ℝ) (x : V) : ThresholdSeed f → Bool :=
  rectangleAccept (thresholdLevels f) (fun ω => f x ω ^ 2)

/-- Labels use only the local vertex and the shared coordinate. -/
def thresholdLabel (f : V → Ω → ℝ) (a : V → Ω → A) (x : V)
    (seed : ThresholdSeed f) : A := a x seed.1

def thresholdRate (Ω : Type*) [Fintype Ω] : ℝ := 1 / Fintype.card Ω

theorem thresholdRate_positive [Nonempty Ω] : 0 < thresholdRate Ω := by
  unfold thresholdRate
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Ω))

omit [Fintype V] in
theorem square_le_one_of_row_norm (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (x : V) (ω : Ω) : f x ω ^ 2 ≤ 1 := by
  calc
    _ ≤ ∑ t, f x t ^ 2 :=
      Finset.single_le_sum (fun t _ => sq_nonneg (f x t)) (Finset.mem_univ ω)
    _ = 1 := hnorm x

/-- Every vertex accepts with the same positive mass, independently of its
unit vector.  Nonnegativity of the amplitudes is unnecessary for this lemma. -/
theorem threshold_acceptance_mass [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (x : V) :
    (thresholdDistribution f).probability (thresholdAccept f x) = thresholdRate Ω := by
  change eventMass (rectangleWeight (thresholdLevels f))
    (rectangleAccept (thresholdLevels f) (fun ω => f x ω ^ 2)) = _
  rw [rectangle_acceptance_mass (thresholdLevels f) _
    (square_mem_thresholdLevels f x) (fun ω => sq_nonneg (f x ω))
    (square_le_one_of_row_norm f hnorm x), hnorm x]
  rfl

/-- Joint acceptance with any relation on the two local labels has exactly the
minimum-overlap mass.  Both vertices use the same coordinate and threshold. -/
theorem threshold_good_pair_mass [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (a : V → Ω → A)
    (x y : V) (R : A → A → Prop) [DecidableRel R] :
    (thresholdDistribution f).probability (fun seed =>
      (thresholdAccept f x seed && thresholdAccept f y seed) &&
        decide (R (thresholdLabel f a x seed) (thresholdLabel f a y seed))) =
      thresholdRate Ω * ∑ ω,
        if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0 := by
  classical
  change (∑ seed : RectangleSeed (thresholdLevels f) Ω,
    if (rectangleAccept (thresholdLevels f) (fun ω => f x ω ^ 2) seed &&
        rectangleAccept (thresholdLevels f) (fun ω => f y ω ^ 2) seed) &&
        decide (R (a x seed.1) (a y seed.1)) then
      rectangleWeight (thresholdLevels f) seed else 0) = _
  have hand := congrFun (rectangle_and (thresholdLevels f)
    (fun ω => f x ω ^ 2) (fun ω => f y ω ^ 2))
  simp_rw [hand]
  rw [Fintype.sum_prod_type]
  have hrow (ω : Ω) :
      (∑ i : Fin (thresholdPartition (thresholdLevels f)).length,
        if rectangleAccept (thresholdLevels f)
            (fun t => min (f x t ^ 2) (f y t ^ 2)) (ω, i) &&
            decide (R (a x ω) (a y ω)) then
          rectangleWeight (thresholdLevels f) (ω, i) else 0) =
        (if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0) /
          (Fintype.card Ω : ℝ) := by
    by_cases hR : R (a x ω) (a y ω)
    · simpa only [hR, decide_true, Bool.and_true, ite_true] using
        rectangle_row_mass (thresholdLevels f)
          (fun t => min (f x t ^ 2) (f y t ^ 2)) ω
          (min_mem_thresholds _ (square_mem_thresholdLevels f x ω)
            (square_mem_thresholdLevels f y ω))
          (le_min (sq_nonneg _) (sq_nonneg _))
          ((min_le_left _ _).trans (square_le_one_of_row_norm f hnorm x ω))
    · simp [hR]
  simp_rw [hrow]
  simp only [thresholdRate, div_eq_mul_inv, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  exact mul_comm _ _

/-- Boolean-predicate form used by finite games and the shared sampler. -/
theorem threshold_good_pair_mass_bool [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (a : V → Ω → A)
    (x y : V) (R : A → A → Bool) :
    (thresholdDistribution f).probability (fun seed =>
      (thresholdAccept f x seed && thresholdAccept f y seed) &&
        R (thresholdLabel f a x seed) (thresholdLabel f a y seed)) =
      thresholdRate Ω * ∑ ω,
        if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0 := by
  simpa only [Bool.decide_eq_true] using
    threshold_good_pair_mass f hnorm a x y (fun b c => R b c = true)

end

end UniqueGamesTheorem.Repetition

end

section

/-! High-value rounding of finite nonnegative vectors. The finite threshold
partition and bounded shared rejection sampler produce an ordinary deterministic
labeling. The auxiliary edge sample may retain hidden constraint information;
the labeling receives only its local vertex. -/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {V E A Ω : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype Ω]
  [Nonempty V] [Nonempty A] [Nonempty Ω]

omit [Fintype A] [Nonempty V] [Nonempty A] in
theorem threshold_average_good_mass (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v = 1) :
    ν.expectation (partialEdgeMass (thresholdDistribution f)
      (thresholdAccept f) (thresholdLabel f a) left right R) =
      thresholdRate Ω * pairOverlap ν left right R a f := by
  unfold partialEdgeMass pairOverlap FiniteDistribution.expectation
  simp_rw [threshold_good_pair_mass_bool f hrow a]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Unit squared row mass converts a large collision energy into a genuinely
local deterministic labeling. All randomness used by the proof is independent
of the sampled constraint, and the final answer has no random seed. -/
theorem exists_labeling_high_value (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v = 1) :
    ∃ labels : V → A,
      1 - 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
        partialLabelScore ν left right R labels := by
  obtain ⟨labels, hlabels⟩ := exists_labeling_ge_partial
    (thresholdDistribution f) ν (thresholdAccept f) (thresholdLabel f a)
    left right R (thresholdRate Ω) thresholdRate_positive
    (threshold_acceptance_mass f hrow)
  rw [threshold_average_good_mass ν left right R a f hrow,
    mul_div_cancel_left₀ _ (ne_of_gt (thresholdRate_positive (Ω := Ω)))] at hlabels
  have hoverlap := pairOverlap_ge_energy ν left right R a f hf hrow
  refine ⟨labels, ?_⟩
  linarith

omit [Nonempty Ω] in
/-- Rows of mass at most one are completed by private vertex coordinates.
Their nonnegative contribution only improves the collision energy. -/
theorem exists_labeling_high_value_of_rows_le_one (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v ≤ 1) :
    ∃ labels : V → A,
      1 - 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
        partialLabelScore ν left right R labels := by
  classical
  let fallback : A := Classical.choice inferInstance
  obtain ⟨labels, hlabels⟩ := exists_labeling_high_value ν left right R
    (paddedLabel a fallback) (paddedAmplitude f)
    (paddedAmplitude_nonnegative f hf) (paddedAmplitude_row f hrow)
  have henergy := pairEnergy_le_padded ν left right R a f hf fallback
  have hsqrt := Real.sqrt_le_sqrt (show
      2 * (1 - pairEnergy ν left right R (paddedLabel a fallback) (paddedAmplitude f)) ≤
        2 * (1 - pairEnergy ν left right R a f) by linarith)
  exact ⟨labels, (by linarith :
    1 - 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
      1 - 2 * Real.sqrt
        (2 * (1 - pairEnergy ν left right R (paddedLabel a fallback)
          (paddedAmplitude f)))).trans hlabels⟩

omit [Nonempty Ω] in
/-- A genuine gap for every deterministic labeling bounds the vector energy
by an alphabet-independent quadratic gap. -/
theorem pairEnergy_le_of_labeling_gap (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v ≤ 1)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ labels : V → A, partialLabelScore ν left right R labels ≤ 1 - g) :
    pairEnergy ν left right R a f ≤ 1 - g ^ 2 / 8 := by
  obtain ⟨labels, hlabels⟩ := exists_labeling_high_value_of_rows_le_one
    ν left right R a f hf hrow
  have hbound := hlabels.trans (hgap labels)
  have he : pairEnergy ν left right R a f ≤ 1 := by
    by_contra h
    have hneg : 2 * (1 - pairEnergy ν left right R a f) ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hneg] at hbound
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (1 - pairEnergy ν left right R a f) by linarith)
  have hgs : g ≤ 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) := by
    linarith
  have hsq := mul_self_le_mul_self hg.le hgs
  nlinarith

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.RoundingKernel
section

namespace OAI

section

/-! The alphabet-independent high-value bound for the actual projection
operator. Positive vectors are determinized, padded, and rounded using proved
finite constructions. No rounding or repetition hypothesis is exposed. -/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

private theorem distribution_nonempty {T : Type*} [Fintype T]
    (μ : FiniteDistribution T) : Nonempty T := by
  by_contra h
  have : IsEmpty T := not_nonempty_iff.mp h
  have hz : (∑ t, μ.weight t) = 0 := by simp
  linarith [μ.normalized]

/-- Unit mass form of the Dinur--Steurer positive-vector approximation bound.
The loss is independent of both alphabets and of the auxiliary dimension. -/
theorem vectorEnergy_le_gap_rate [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (f : Ω → Q₁ → A₁ → ℝ)
    (hf : ∀ ω x a, 0 ≤ f ω x a) (hmass : ∀ x, vectorMass f x ≤ 1)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - g) :
    K.vectorEnergy f ≤ 1 - g ^ 2 / 8 := by
  classical
  let : Nonempty Q₂ := distribution_nonempty K.outer
  let : Nonempty Q₁ := distribution_nonempty
    (K.inner (Classical.choice (inferInstance : Nonempty Q₂)))
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · let : IsEmpty Ω := hΩ
    have hzero : K.vectorEnergy f = 0 := by simp [vectorEnergy]
    rw [hzero]
    have hsq : g * g ≤ (1 : ℝ) * 1 := mul_le_mul hg1 hg1 hg0 (by norm_num)
    nlinarith
  · let : Nonempty Ω := hΩ
    obtain ⟨labels, hdet⟩ := K.exists_vectorEnergy_le_singleLabelVector f hf
    have hnonneg := vectorAmplitude_nonnegative f hf
    have hrow : ∀ x, rowSquareMass (vectorAmplitude f) x ≤ 1 := by
      intro x
      rw [rowSquareMass_vectorAmplitude]
      exact hmass x
    rw [K.vectorEnergy_singleLabelVector] at hdet
    by_cases hg : g = 0
    · subst g
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
      let fallback : A₁ := Classical.choice inferInstance
      have hpad := pairEnergy_le_padded K.symmetricDistribution symmetricLeft
        symmetricRight K.symmetricAccept labels (vectorAmplitude f) hnonneg fallback
      have hone := pairEnergy_le_one_of_unit_rows K.symmetricDistribution
        symmetricLeft symmetricRight K.symmetricAccept
        (paddedLabel labels fallback) (paddedAmplitude (vectorAmplitude f))
        (paddedAmplitude_row (vectorAmplitude f) hrow)
      exact hdet.trans (hpad.trans hone)
    · have hgpos : 0 < g := lt_of_le_of_ne hg0 (Ne.symm hg)
      have hscore (a : Q₁ → A₁) :
          partialLabelScore K.symmetricDistribution symmetricLeft symmetricRight
            K.symmetricAccept a ≤ 1 - g := by
        unfold partialLabelScore
        rw [K.symmetric_probability_eq_assignmentEnergy]
        exact (K.assignmentEnergy_le_collisionValue a).trans
          (K.collisionValue_le_value.trans hvalue)
      exact hdet.trans (pairEnergy_le_of_labeling_gap K.symmetricDistribution
        symmetricLeft symmetricRight K.symmetricAccept labels (vectorAmplitude f)
        hnonneg hrow hgpos hscore)

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

end OAI
end

-- OAI.Computability.UniqueGames.Repetition.TensorAlgebraLemmas
section

namespace OAI

section

/-!
Finite-sum tensor factorization used by projection-game collision operators.
No restriction to coordinatewise strategies occurs: `f` below is an arbitrary
function of both input questions and both input answers.
-/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators

noncomputable section

variable {X A Y B U D Z C I : Type*}
  [Fintype X] [Fintype A] [Fintype U] [Fintype D] [Fintype I]

/-- Apply a finite real kernel. Output indices need no finiteness assumption. -/
def kernelApply (K : Y → B → X → A → ℝ) (f : X → A → ℝ) (y : Y) (b : B) : ℝ :=
  ∑ x, ∑ a, K y b x a * f x a

/-- Independent tensor of two kernels. -/
def tensorKernel (K : Y → B → X → A → ℝ) (L : Z → C → U → D → ℝ)
    (yz : Y × Z) (bc : B × C) (xu : X × U) (ad : A × D) : ℝ :=
  K yz.1 bc.1 xu.1 ad.1 * L yz.2 bc.2 xu.2 ad.2

/-- Applying the tensor first applies `L` separately for every fixed input of
`K`, and then applies `K`. This is valid for arbitrary coupled inputs. -/
theorem kernelApply_tensor
    (K : Y → B → X → A → ℝ) (L : Z → C → U → D → ℝ)
    (f : (X × U) → (A × D) → ℝ) (y : Y) (z : Z) (b : B) (c : C) :
    kernelApply (tensorKernel K L) f (y,z) (b,c) =
      kernelApply K (fun x a => kernelApply L (fun u d => f (x,u) (a,d)) z c) y b := by
  classical
  simp only [kernelApply, tensorKernel, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum, mul_assoc]

theorem kernelApply_nonnegative
    (K : Y → B → X → A → ℝ) (f : X → A → ℝ)
    (hK : ∀ y b x a, 0 ≤ K y b x a) (hf : ∀ x a, 0 ≤ f x a)
    (y : Y) (b : B) : 0 ≤ kernelApply K f y b := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (hK y b x a) (hf x a)

/-- Summing a family of input functions commutes with the finite operator. -/
theorem kernelApply_sum
    (K : Y → B → X → A → ℝ) (f : I → X → A → ℝ) (y : Y) (b : B) :
    kernelApply K (fun x a => ∑ i, f i x a) y b =
      ∑ i, kernelApply K (f i) y b := by
  classical
  simp only [kernelApply, Finset.mul_sum]
  calc
    (∑ x, ∑ a, ∑ i, K y b x a * f i x a) =
        ∑ x, ∑ i, ∑ a, K y b x a * f i x a := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

theorem kernelApply_smul
    (K : Y → B → X → A → ℝ) (f : X → A → ℝ) (r : ℝ) (y : Y) (b : B) :
    kernelApply K (fun x a => r * f x a) y b = r * kernelApply K f y b := by
  simp only [kernelApply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _

omit [Fintype X] in
/-- Marginalizing the first answer of a joint input strategy after applying
the second kernel is the same as applying the kernel to the answer marginal. -/
theorem kernelApply_slice_mass
    (L : Z → C → U → D → ℝ) (f : (X × U) → (A × D) → ℝ)
    (x : X) (z : Z) (c : C) :
    (∑ a, kernelApply L (fun u d => f (x,u) (a,d)) z c) =
      kernelApply L (fun u d => ∑ a, f (x,u) (a,d)) z c := by
  symm
  exact kernelApply_sum L (fun a u d => f (x,u) (a,d)) z c

end
end UniqueGamesTheorem.Repetition

end

section

/-! Exact tensor identities for normalized finite projection kernels. -/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ I : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂] [Fintype I]

/-- The coefficient form of the conditional projection operator. -/
def coefficients (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (y : Q₂) (b : A₂) (x : Q₁) (a : A₁) : ℝ :=
  (K.inner y).weight x * if K.accepts x y a b then 1 else 0

theorem apply_eq_kernelApply (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply f y b = kernelApply K.coefficients f y b := by
  classical
  unfold apply kernelApply coefficients
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : K.accepts x y a b = true <;> simp [h]

theorem apply_nonnegative (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (hf : ∀ x a, 0 ≤ f x a) (y : Q₂) (b : A₂) :
    0 ≤ K.apply f y b := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg ((K.inner y).nonnegative x)
  apply Finset.sum_nonneg
  intro a _
  split
  · exact hf x a
  · exact le_rfl

theorem apply_sum (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : I → Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => ∑ i, f i x a) y b = ∑ i, K.apply (f i) y b := by
  simp_rw [apply_eq_kernelApply]
  exact kernelApply_sum _ _ _ _

theorem apply_smul (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (r : ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => r * f x a) y b = r * K.apply f y b := by
  simp_rw [apply_eq_kernelApply]
  exact kernelApply_smul _ _ _ _ _

/-- Independent product of the outer and conditional laws. -/
def product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) :
    ProjectionKernel (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂) where
  outer := K.outer.product H.outer
  inner q := (K.inner q.1).product (H.inner q.2)
  accepts x y a b := K.accepts x.1 y.1 a.1 b.1 && H.accepts x.2 y.2 a.2 b.2
  projection x y a b b' hb hb' := by
    have h₁ := Bool.and_eq_true_iff.mp hb
    have h₂ := Bool.and_eq_true_iff.mp hb'
    exact Prod.ext (K.projection _ _ _ _ _ h₁.1 h₂.1)
      (H.projection _ _ _ _ _ h₁.2 h₂.2)

theorem coefficients_product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) :
    (K.product H).coefficients = tensorKernel K.coefficients H.coefficients := by
  funext yz bc xu ad
  unfold coefficients product tensorKernel FiniteDistribution.product
  by_cases hk : K.accepts xu.1 yz.1 ad.1 bc.1 = true <;>
    by_cases hh : H.accepts xu.2 yz.2 ad.2 bc.2 = true <;> simp [hk, hh]

/-- Arbitrary product inputs factor through the second game operator. -/
theorem apply_product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (f : (Q₁ × R₁) → (A₁ × B₁) → ℝ)
    (y : Q₂) (z : R₂) (b : A₂) (c : B₂) :
    (K.product H).apply f (y,z) (b,c) =
      K.apply (fun x a => H.apply (fun u d => f (x,u) (a,d)) z c) y b := by
  simp_rw [apply_eq_kernelApply]
  rw [coefficients_product]
  exact kernelApply_tensor _ _ _ _ _ _ _

/-- The kernel tensor realizes the ordinary independent conjunction game. -/
theorem toGame_product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) :
    (K.product H).toGame = UniqueGamesTheorem.Repetition.product K.toGame H.toGame := by
  have hquestions : (K.product H).toGame.questions =
      (UniqueGamesTheorem.Repetition.product K.toGame H.toGame).questions := by
    apply FiniteDistribution.eq_of_weight_eq
    intro q
    change (K.outer.weight q.2.1 * H.outer.weight q.2.2) *
      ((K.inner q.2.1).weight q.1.1 * (H.inner q.2.2).weight q.1.2) =
      (K.outer.weight q.2.1 * (K.inner q.2.1).weight q.1.1) *
        (H.outer.weight q.2.2 * (H.inner q.2.2).weight q.1.2)
    ring
  exact congrArg
    (fun questions : FiniteDistribution ((Q₁ × R₁) × (Q₂ × R₂)) =>
      ({ questions := questions
         accepts := fun x y a b =>
           K.accepts x.1 y.1 a.1 b.1 && H.accepts x.2 y.2 a.2 b.2 } :
        Game (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂))) hquestions

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-!
Independent repetitions of the actual conditional projection kernel. The
resulting game has precisely the original game's product question law. A
successor tuple is a reindexed independent product, so collision bounds on the
product apply to unrestricted strategies on whole tuples.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def repetition (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    ProjectionKernel (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { outer := K.outer.iid n
      inner := fun y => FiniteDistribution.table (fun i : Fin n => K.inner (y i))
      accepts := fun x y a b => decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true)
      projection := by
        intro x y a b b' hb hb'
        simp only [decide_eq_true_eq] at hb hb'
        funext i
        exact K.projection _ _ _ _ _ (hb i) (hb' i) }

@[simp] theorem repetition_accepts_iff (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat)
    (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) :
    (K.repetition n).accepts x y a b = true ↔
      ∀ i, K.accepts (x i) (y i) (a i) (b i) = true := by
  classical
  simp [repetition]

@[simp] theorem toGame_repetition (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    (K.repetition n).toGame = K.toGame.repetition n := by
  classical
  have hq : (K.repetition n).toGame.questions = (K.toGame.repetition n).questions := by
    apply FiniteDistribution.eq_of_weight_eq
    intro q
    change ((∏ i, K.outer.weight (q.2 i)) *
        (∏ i, (K.inner (q.2 i)).weight (q.1 i))) =
      ∏ i, K.outer.weight (q.2 i) * (K.inner (q.2 i)).weight (q.1 i)
    exact Finset.prod_mul_distrib.symm
  change Game.mk (K.repetition n).toGame.questions
      (fun (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) =>
        decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true)) =
    Game.mk (K.toGame.repetition n).questions
      (fun (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) =>
        decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true))
  rw [hq]

theorem eq_of_data_eq {K H : ProjectionKernel Q₁ Q₂ A₁ A₂}
    (houter : K.outer = H.outer) (hinner : K.inner = H.inner)
    (haccepts : K.accepts = H.accepts) : K = H := by
  cases K
  cases H
  cases houter
  cases hinner
  cases haccepts
  rfl

/-- Separate the first coordinate without restricting answer dependence on
any coordinate of the complete local question tuple. -/
theorem repetition_succ (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    K.repetition (n + 1) =
      (K.product (K.repetition n)).reindex
        (Fin.consEquiv (fun _ : Fin (n + 1) => Q₁))
        (Fin.consEquiv (fun _ : Fin (n + 1) => Q₂))
        (Fin.consEquiv (fun _ : Fin (n + 1) => A₁))
        (Fin.consEquiv (fun _ : Fin (n + 1) => A₂)) := by
  classical
  apply eq_of_data_eq
  · apply FiniteDistribution.eq_of_weight_eq
    intro y
    change (∏ i : Fin (n + 1), K.outer.weight (y i)) =
      K.outer.weight (y 0) * ∏ i : Fin n, K.outer.weight (y i.succ)
    exact Fin.prod_univ_succ _
  · funext y
    apply FiniteDistribution.eq_of_weight_eq
    intro x
    change (∏ i : Fin (n + 1), (K.inner (y i)).weight (x i)) =
      (K.inner (y 0)).weight (x 0) *
        ∏ i : Fin n, (K.inner (y i.succ)).weight (x i.succ)
    exact Fin.prod_univ_succ _
  · funext x y a b
    apply Bool.eq_iff_iff.mpr
    change (decide (∀ i : Fin (n + 1), K.accepts (x i) (y i) (a i) (b i) = true) = true) ↔
      (K.accepts (x 0) (y 0) (a 0) (b 0) &&
        decide (∀ i : Fin n, K.accepts (x i.succ) (y i.succ) (a i.succ) (b i.succ) = true)) = true
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩
    · rintro ⟨hzero, hsucc⟩ i
      exact Fin.cases hzero hsucc i

theorem collisionValue_repetition_succ [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    (K.repetition (n + 1)).collisionValue =
      (K.product (K.repetition n)).collisionValue := by
  rw [repetition_succ, collisionValue_reindex]

theorem collisionValue_repetition_zero_le_one [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    (K.repetition 0).collisionValue ≤ 1 :=
  (K.repetition 0).collisionValue_le_one

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-!
The tensor-domination reduction before the Dinur--Steurer rounding theorem.
Every deterministic strategy for the product gives a nonnegative vector table
for the first kernel. Its energy is exactly the product collision energy, and
each input-question mass is bounded by the second kernel's collision value.
-/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

/-- Apply the second game to a fixed first question and first answer. The
square-root factor changes its weighted output space into counting measure. -/
def tensorSlice (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁))
    (ω : R₂ × B₂) (x : Q₁) (a : A₁) : ℝ :=
  Real.sqrt (H.outer.weight ω.1) *
    H.apply (fun u d => assignment labels (x,u) (a,d)) ω.1 ω.2

omit [Fintype Q₁] [Fintype A₁] in
theorem tensorSlice_nonnegative (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (ω : R₂ × B₂) (x : Q₁) (a : A₁) :
    0 ≤ H.tensorSlice labels ω x a := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply H.apply_nonnegative
  intro u d
  unfold assignment
  split
  · exact zero_le_one
  · exact le_rfl

omit [Fintype Q₁] [Fintype R₁] [Fintype B₁] in
/-- Marginalizing the first label of a deterministic product strategy leaves
the deterministic second-label strategy. -/
theorem sum_assignment_product (labels : (Q₁ × R₁) → (A₁ × B₁))
    (x : Q₁) (u : R₁) (d : B₁) :
    (∑ a, assignment labels (x,u) (a,d)) =
      assignment (fun r => (labels (x,r)).2) u d := by
  classical
  by_cases h : (labels (x,u)).2 = d <;> simp [assignment, Prod.ext_iff, h]

omit [Fintype Q₁] in
theorem tensorSlice_label_mass (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (ω : R₂ × B₂) (x : Q₁) :
    (∑ a, H.tensorSlice labels ω x a) =
      Real.sqrt (H.outer.weight ω.1) *
        H.apply (assignment (fun r => (labels (x,r)).2)) ω.1 ω.2 := by
  unfold tensorSlice
  rw [← Finset.mul_sum, ← apply_sum]
  simp_rw [sum_assignment_product]

omit [Fintype Q₁] in
/-- The fiber mass is an actual collision energy of the second game, not a
free normalization assumption. -/
theorem vectorMass_tensorSlice (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (x : Q₁) :
    vectorMass (H.tensorSlice labels) x =
      H.assignmentEnergy (fun r => (labels (x,r)).2) := by
  classical
  unfold vectorMass assignmentEnergy energy
  simp_rw [tensorSlice_label_mass, mul_pow]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Real.sq_sqrt (H.outer.nonnegative y), Finset.mul_sum]

omit [Fintype Q₁] in
theorem vectorMass_tensorSlice_le [Nonempty B₁]
    (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (x : Q₁) :
    vectorMass (H.tensorSlice labels) x ≤ H.collisionValue := by
  rw [vectorMass_tensorSlice]
  exact H.assignmentEnergy_le_collisionValue _

/-- Exact Hilbert-norm factorization, with every marginal weight retained. -/
theorem vectorEnergy_tensorSlice (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) :
    K.vectorEnergy (H.tensorSlice labels) = (K.product H).assignmentEnergy labels := by
  classical
  let p := fun y z b c =>
    K.apply (fun x a => H.apply (fun u d => assignment labels (x,u) (a,d)) z c) y b ^ 2
  have hlhs : K.vectorEnergy (H.tensorSlice labels) =
      ∑ z, ∑ c, ∑ y, ∑ b, K.outer.weight y * H.outer.weight z * p y z b c := by
    simp only [vectorEnergy, energy, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change K.outer.weight y *
      (K.apply (fun x a => Real.sqrt (H.outer.weight z) *
        H.apply (fun u d => assignment labels (x,u) (a,d)) z c) y b) ^ 2 = _
    rw [apply_smul, mul_pow, Real.sq_sqrt (H.outer.nonnegative z)]
    exact (mul_assoc _ _ _).symm
  have hrhs : (K.product H).assignmentEnergy labels =
      ∑ y, ∑ z, ∑ b, ∑ c, K.outer.weight y * H.outer.weight z * p y z b c := by
    simp only [assignmentEnergy, energy, product, FiniteDistribution.product,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    exact congrArg (fun r : ℝ => r ^ 2)
      (apply_product K H (assignment labels) y z b c)
  rw [hlhs, hrhs]
  calc
    (∑ z, ∑ c, ∑ y, ∑ b, K.outer.weight y * H.outer.weight z * p y z b c) =
        ∑ z, ∑ y, ∑ b, ∑ c, K.outer.weight y * H.outer.weight z * p y z b c := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-! Homogeneous normalization for finite nonnegative vector assignments. -/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel
open scoped BigOperators
noncomputable section

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

omit [Fintype Q₁] in
theorem vectorMass_smul (f : Ω → Q₁ → A₁ → ℝ) (r : ℝ) (x : Q₁) :
    vectorMass (fun ω x a => r * f ω x a) x = r ^ 2 * vectorMass f x := by
  unfold vectorMass
  simp_rw [← Finset.mul_sum, mul_pow]
  exact (Finset.mul_sum _ _ _).symm

theorem energy_smul (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (r : ℝ) :
    K.energy (fun x a => r * f x a) = r ^ 2 * K.energy f := by
  unfold energy
  simp_rw [apply_smul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_left_comm _ _ _

theorem vectorEnergy_smul (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) (r : ℝ) :
    K.vectorEnergy (fun ω x a => r * f ω x a) = r ^ 2 * K.vectorEnergy f := by
  unfold vectorEnergy
  simp_rw [energy_smul]
  exact (Finset.mul_sum _ _ _).symm

omit [Fintype Q₁] in
theorem entry_eq_zero_of_vectorMass_nonpositive
    (f : Ω → Q₁ → A₁ → ℝ) (hf : ∀ ω x a, 0 ≤ f ω x a)
    (hmass : ∀ x, vectorMass f x ≤ 0) (ω : Ω) (x : Q₁) (a : A₁) :
    f ω x a = 0 := by
  classical
  have hsquare : (∑ b, f ω x b) ^ 2 ≤ vectorMass f x :=
    Finset.single_le_sum (fun τ _ => sq_nonneg (∑ b, f τ x b)) (Finset.mem_univ ω)
  have hsum : ∑ b, f ω x b = 0 := by
    nlinarith [hmass x, sq_nonneg (∑ b, f ω x b)]
  have hentry : f ω x a ≤ ∑ b, f ω x b :=
    Finset.single_le_sum (fun b _ => hf ω x b) (Finset.mem_univ a)
  rw [hsum] at hentry
  exact le_antisymm hentry (hf ω x a)

theorem vectorEnergy_eq_zero_of_mass_nonpositive
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) (hf : ∀ ω x a, 0 ≤ f ω x a)
    (hmass : ∀ x, vectorMass f x ≤ 0) : K.vectorEnergy f = 0 := by
  have hfzero : f = fun _ _ _ => 0 := by
    funext ω x a
    exact entry_eq_zero_of_vectorMass_nonpositive f hf hmass ω x a
  rw [hfzero]
  simp [vectorEnergy, energy, apply]

/-- A unit-mass estimate extends to any nonnegative mass bound, including
zero. The hypothesis is precisely the unit-mass analytic estimate being
normalized; the normalization itself assumes no repetition bound. -/
theorem vectorEnergy_le_of_unit_bound
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (ρ C : ℝ)
    (unit_bound : ∀ f : Ω → Q₁ → A₁ → ℝ,
      (∀ ω x a, 0 ≤ f ω x a) → (∀ x, vectorMass f x ≤ 1) → K.vectorEnergy f ≤ ρ)
    (hC : 0 ≤ C) (f : Ω → Q₁ → A₁ → ℝ)
    (hf : ∀ ω x a, 0 ≤ f ω x a) (hmass : ∀ x, vectorMass f x ≤ C) :
    K.vectorEnergy f ≤ ρ * C := by
  rcases eq_or_lt_of_le hC with hzero | hpositive
  · have hCzero : C = 0 := hzero.symm
    subst C
    rw [K.vectorEnergy_eq_zero_of_mass_nonpositive f hf hmass, mul_zero]
  · have hsqrt : 0 ≤ (Real.sqrt C)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg C)
    have hscale : ((Real.sqrt C)⁻¹) ^ 2 = C⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hC]
    have hnorm : ∀ x, vectorMass (fun ω x a => (Real.sqrt C)⁻¹ * f ω x a) x ≤ 1 := by
      intro x
      rw [vectorMass_smul, hscale]
      have h := mul_le_mul_of_nonneg_left (hmass x) (inv_nonneg.mpr hC)
      simpa [ne_of_gt hpositive] using h
    have hbound := unit_bound (fun ω x a => (Real.sqrt C)⁻¹ * f ω x a)
      (fun ω x a => mul_nonneg hsqrt (hf ω x a)) hnorm
    rw [vectorEnergy_smul, hscale] at hbound
    have h := mul_le_mul_of_nonneg_left hbound hC
    simpa [← mul_assoc, ne_of_gt hpositive, mul_comm C ρ] using h

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-!
Alphabet-independent repetition of ordinary finite projection games.

The game is the actual finite question distribution and its local acceptance
predicate. The proof bounds nonnegative vector assignments by finite
thresholding and correlated sampling, factors each unrestricted product
strategy through that bound, and iterates the resulting collision contraction.
No repetition bound, decoder certificate, or alphabet-size budget is a premise.

The deterministic-predicate game interface permits arbitrary real question
weights. Distinct hidden constraints on the same question pair are not encoded
by this interface. Both v2 uses have a unique predicate for each question pair:
the distinct-position equation--variable game and the final simple graph.
-/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
noncomputable section

namespace ProjectionKernel
variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]
  [Nonempty A₁] [Nonempty A₂] [Nonempty B₁] [Nonempty B₂]

omit [Nonempty B₂] in
theorem collisionValue_product_le_gap_rate
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - gap) :
    (K.product H).collisionValue ≤ (1 - gap ^ 2 / 8) * H.collisionValue := by
  apply ((K.product H).collisionValue_le_iff _).2
  intro labels
  rw [← vectorEnergy_tensorSlice]
  apply K.vectorEnergy_le_of_unit_bound (1 - gap ^ 2 / 8) H.collisionValue
    (fun f hf hmass => K.vectorEnergy_le_gap_rate f hf hmass hgap₀ hgap₁ hvalue)
    H.collisionValue_nonneg (H.tensorSlice labels)
    (H.tensorSlice_nonnegative labels) (H.vectorMass_tensorSlice_le labels)

theorem repetition_value_le_dsRate
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - gap) (n : ℕ) :
    (K.toGame.repetition n).value ≤ dsRate gap ^ n := by
  have hstep : ∀ m, (K.repetition (m + 1)).collisionValue ≤
      (1 - gap ^ 2 / 8) * (K.repetition m).collisionValue := by
    intro m
    rw [K.collisionValue_repetition_succ]
    exact K.collisionValue_product_le_gap_rate (K.repetition m) hgap₀ hgap₁ hvalue
  have h := rate_of_squared_collision_recurrence hgap₀ hgap₁
    (fun m => (K.repetition m).collisionValue)
    (fun m => (K.repetition m).toGame.value)
    K.collisionValue_repetition_zero_le_one hstep
    (fun m => (K.repetition m).value_sq_le_collisionValue) n
  simpa only [toGame_repetition] using h

end ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]

/-- The v2 projection-repetition estimate, including the empty product.
The repetition exponent is independent of all question and answer cardinalities. -/
theorem projection_repetition_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (n : ℕ)
    {gap : ℝ} (hgap₀ : 0 < gap) (hgap₁ : gap < 1)
    (hvalue : G.value ≤ 1 - gap) :
    (G.repetition n).value ≤ (1 - gap ^ 2 / 16) ^ n := by
  have h := (kernelOfGame G hG).repetition_value_le_dsRate hgap₀.le hgap₁.le
    (by simpa only [kernelOfGame_value] using hvalue) n
  simpa only [toGame_kernelOfGame, dsRate] using h

theorem projection_repetition_success
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (n : ℕ)
    {gap : ℝ} (hgap₀ : 0 < gap) (hgap₁ : gap < 1)
    (hvalue : G.value ≤ 1 - gap)
    (strategy : Strategy (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂)) :
    (G.repetition n).success strategy ≤ (1 - gap ^ 2 / 16) ^ n :=
  ((G.repetition n).success_le_value strategy).trans
    (projection_repetition_value G hG n hgap₀ hgap₁ hvalue)

theorem clean_repetition_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (n : ℕ)
    (hvalue : G.value ≤ (14 : ℝ) / 15) :
    (G.repetition n).value ≤ (1 - (1 : ℝ) / 3600) ^ n := by
  have hv : G.value ≤ 1 - (1 : ℝ) / 15 := by
    convert hvalue using 1
    norm_num
  have h := projection_repetition_value G hG n
    (gap := (1 : ℝ) / 15) (by norm_num) (by norm_num) hv
  norm_num at h ⊢
  exact h

theorem final_repetition_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (n : ℕ)
    (hvalue : G.value ≤ 1 - (1 : ℝ) / 800) :
    (G.repetition n).value ≤ (1 - (1 : ℝ) / 10240000) ^ n := by
  have h := projection_repetition_value G hG n
    (gap := (1 : ℝ) / 800) (by norm_num) (by norm_num) hvalue
  norm_num at h ⊢
  exact h

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- OAI.Computability.UniqueGames.Foundations.KernelSampling
section

namespace OAI

section

/-!
Exact sampling of two conditional kernels from one finite weighted shared seed.
The seed consists of independent full response tables and is independent of the
questions. Supported-coordinate repairs preserve the sampled laws and enforce
the designated coordinate even on seeds of weight zero. The seed is not claimed
to be uniform: the kernel weights may be arbitrary real numbers.
-/

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators
noncomputable section

namespace FiniteDistribution

theorem pushforward_eq_of_agree_on_support
    {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteDistribution Ω) (f g : Ω → Γ)
    (h : ∀ x, μ.weight x ≠ 0 → f x = g x) :
    μ.pushforward f = μ.pushforward g := by
  classical
  apply eq_of_weight_eq
  intro y
  simp only [pushforward]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : μ.weight x = 0
  · simp [hx]
  · rw [h x hx]

/-- Applying separate maps to independent samples preserves their independence. -/
theorem product_pushforward
    {Ω Γ A B : Type*} [Fintype Ω] [Fintype Γ] [Fintype A] [Fintype B]
    (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ)
    (f : Ω → A) (g : Γ → B) :
    (μ.product ν).pushforward (fun z => (f z.1, g z.2)) =
      (μ.pushforward f).product (ν.pushforward g) := by
  classical
  apply eq_of_weight_eq
  rintro ⟨a, b⟩
  simp only [pushforward, product]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx, hy]

/-- A full response table of nonzero weight uses a supported answer in every row. -/
theorem table_row_weight_ne_zero
    {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q]
    (responses : Q → FiniteDistribution A) (answers : Q → A)
    (h : (table responses).weight answers ≠ 0) (q : Q) :
    (responses q).weight (answers q) ≠ 0 := by
  intro hq
  apply h
  change (∏ r, (responses r).weight (answers r)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ q) hq

/-- Repairing table entries only off each row's support leaves its exact law intact. -/
theorem table_repair_pushforward
    {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q]
    (responses : Q → FiniteDistribution A) (repair : Q → A → A)
    (hrepair : ∀ q a, (responses q).weight a ≠ 0 → repair q a = a) (q : Q) :
    (table responses).pushforward (fun answers => repair q (answers q)) =
      responses q := by
  calc
    _ = (table responses).pushforward (fun answers => answers q) := by
      apply pushforward_eq_of_agree_on_support
      intro answers h
      exact hrepair q (answers q) (table_row_weight_ne_zero responses answers h q)
    _ = responses q := table_eval_pushforward responses q

end FiniteDistribution

namespace KernelSampling

/-- A single seed supplies a full local table to each side. -/
abbrev Seed (Q₁ Q₂ A B : Type*) := (Q₁ → A) × (Q₂ → B)

def readLeft {Q₁ Q₂ A B : Type*} (seed : Seed Q₁ Q₂ A B) (q : Q₁) : A := seed.1 q
def readRight {Q₁ Q₂ A B : Type*} (seed : Seed Q₁ Q₂ A B) (q : Q₂) : B := seed.2 q

/-- The fixed weighted seed law; it does not depend on the sampled questions. -/
def seedLaw {Q₁ Q₂ A B : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A] [Fintype B]
    [DecidableEq Q₁] [DecidableEq Q₂]
    (left : Q₁ → FiniteDistribution A) (right : Q₂ → FiniteDistribution B) :
    FiniteDistribution (Seed Q₁ Q₂ A B) :=
  (FiniteDistribution.table left).product (FiniteDistribution.table right)

/-- The two reads have exactly the product of the requested conditional laws. -/
theorem read_joint_pushforward {Q₁ Q₂ A B : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A] [Fintype B]
    [DecidableEq Q₁] [DecidableEq Q₂]
    (left : Q₁ → FiniteDistribution A) (right : Q₂ → FiniteDistribution B)
    (x : Q₁) (y : Q₂) :
    (seedLaw left right).pushforward (fun seed => (readLeft seed x, readRight seed y)) =
      (left x).product (right y) := by
  unfold seedLaw readLeft readRight
  rw [FiniteDistribution.product_pushforward
      (FiniteDistribution.table left) (FiniteDistribution.table right)
      (fun answers => answers x) (fun answers => answers y),
    FiniteDistribution.table_eval_pushforward, FiniteDistribution.table_eval_pushforward]

/-- Separate supported repairs retain the exact joint product law. -/
theorem repaired_joint_pushforward {Q₁ Q₂ A B : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A] [Fintype B]
    [DecidableEq Q₁] [DecidableEq Q₂]
    (left : Q₁ → FiniteDistribution A) (right : Q₂ → FiniteDistribution B)
    (repairLeft : Q₁ → A → A) (repairRight : Q₂ → B → B)
    (hleft : ∀ x a, (left x).weight a ≠ 0 → repairLeft x a = a)
    (hright : ∀ y b, (right y).weight b ≠ 0 → repairRight y b = b)
    (x : Q₁) (y : Q₂) :
    (seedLaw left right).pushforward (fun seed =>
      (repairLeft x (readLeft seed x), repairRight y (readRight seed y))) =
      (left x).product (right y) := by
  unfold seedLaw readLeft readRight
  rw [FiniteDistribution.product_pushforward
      (FiniteDistribution.table left) (FiniteDistribution.table right)
      (fun answers => repairLeft x (answers x)) (fun answers => repairRight y (answers y)),
    FiniteDistribution.table_repair_pushforward left repairLeft hleft,
    FiniteDistribution.table_repair_pushforward right repairRight hright]

section Completion

variable {I A B S : Type*} [DecidableEq I]

/-- Restore the designated coordinate on every left table read. -/
def completedLeft (j : I)
    (seed : Seed (A × S) (B × S) (I → A) (I → B)) (q : A × S) : I → A :=
  Function.update (readLeft seed q) j q.1

/-- Restore the designated coordinate on every right table read. -/
def completedRight (j : I)
    (seed : Seed (A × S) (B × S) (I → A) (I → B)) (q : B × S) : I → B :=
  Function.update (readRight seed q) j q.1

@[simp] theorem completedLeft_coordinate (j : I)
    (seed : Seed (A × S) (B × S) (I → A) (I → B)) (q : A × S) :
    completedLeft j seed q j = q.1 := by simp [completedLeft]

@[simp] theorem completedRight_coordinate (j : I)
    (seed : Seed (A × S) (B × S) (I → A) (I → B)) (q : B × S) :
    completedRight j seed q j = q.1 := by simp [completedRight]

private theorem update_eq_of_coordinate (xs : I → A) (j : I) (a : A)
    (h : xs j = a) : Function.update xs j a = xs := by
  funext i
  by_cases hi : i = j <;> simp [Function.update, hi, h]

/-- Exact conditional completion from a finite weighted shared seed. The reads
always restore the specified coordinates, including on seeds of weight zero;
the support hypotheses ensure that this repair preserves the requested laws. -/
theorem completed_joint_pushforward
    [Fintype I] [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq A] [DecidableEq B] [DecidableEq S]
    (left : (A × S) → FiniteDistribution (I → A))
    (right : (B × S) → FiniteDistribution (I → B)) (j : I)
    (hleft : ∀ q xs, (left q).weight xs ≠ 0 → xs j = q.1)
    (hright : ∀ q ys, (right q).weight ys ≠ 0 → ys j = q.1)
    (x : A × S) (y : B × S) :
    (seedLaw left right).pushforward
        (fun seed => (completedLeft j seed x, completedRight j seed y)) =
      (left x).product (right y) := by
  apply repaired_joint_pushforward left right
    (fun q xs => Function.update xs j q.1) (fun q ys => Function.update ys j q.1)
  · intro q xs h
    exact update_eq_of_coordinate xs j q.1 (hleft q xs h)
  · intro q ys h
    exact update_eq_of_coordinate ys j q.1 (hright q ys h)

end Completion

end KernelSampling
end
end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- OAI.Computability.UniqueGames.Games.FinishBoundsLemmas
section

namespace OAI

section

/-!
Scalar estimates for the construction. These lemmas
only perform the stated rounding/subdivision/repetition arithmetic; they do
not assume or assert an unproved repetition theorem or hardness result.
-/

namespace UniqueGamesTheorem.Explicit.FinishBounds

theorem exists_reciprocal_tolerance (ε : ℚ) (hε : 0 < ε) (t : Nat) (ht : 0 < t) :
    ∃ C : Nat, 200 ≤ C ∧ (0 : ℚ) < 1 / C ∧
      1 / (C : ℚ) ≤ 1 / 200 ∧ 1 / (C : ℚ) ≤ ε / t := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℚ) / ε)
  let C := n + 200
  have hC : (0 : ℚ) < C := by dsimp [C]; positivity
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hCn : (n : ℚ) ≤ C := by dsimp [C]; exact_mod_cast Nat.le_add_right n 200
  have hbound : (t : ℚ) / ε < C := lt_of_lt_of_le hn hCn
  have hbudget : (t : ℚ) ≤ ε * C := by
    have he := (div_lt_iff₀ hε).mp hbound
    nlinarith
  refine ⟨C, by dsimp [C]; omega, one_div_pos.mpr hC, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 200)
    dsimp [C]
    exact_mod_cast Nat.le_add_left 200 n
  · apply (div_le_div_iff₀ hC ht').mpr
    simpa [mul_comm] using hbudget

theorem subdivision_completeness (vH vB d τ : ℝ)
    (hH : 1 - d ≤ vH)
    (hround : |vB - (1 - (1 - vH) / 4)| ≤ τ / 4) :
    1 - (d + τ) / 4 ≤ vB := by
  have h := (abs_le.mp hround).1
  linarith

theorem subdivision_soundness (vH vB τ : ℝ)
    (hH : vH ≤ 99 / 100) (hτ : τ ≤ 1 / 200)
    (hround : |vB - (1 - (1 - vH) / 4)| ≤ τ / 4) :
    vB ≤ 1 - 1 / 800 := by
  have h := (abs_le.mp hround).2
  linarith

/-- The full completeness loss after the coordinatewise product labeling. -/
theorem final_completeness (vB vG d τ ε₀ ε : ℝ) (t : Nat) (ht : 0 < t)
    (hB : 1 - (d + τ) / 4 ≤ vB)
    (hG : 1 - (t : ℝ) * (1 - vB) ≤ vG)
    (hd : d ≤ ε₀ / t) (hτ : τ ≤ ε₀ / t)
    (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) :
    1 - ε ≤ vG := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hd' := (le_div_iff₀ ht').mp hd
  have hτ' := (le_div_iff₀ ht').mp hτ
  have hB' : (t : ℝ) * (1 - vB) ≤ t * ((d + τ) / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) ht'.le
  nlinarith

end UniqueGamesTheorem.Explicit.FinishBounds

end

section

/-!
Finite occurrence presentations used by the rounding/subdivision construction.
An occurrence has its own identifier: its endpoints need not be distinct and
different occurrences may have the same endpoints. The bipartite target records
injectivity of the pair of endpoints, which is precisely the required simplicity.
No hardness or analytic premise enters these structures.
-/

namespace UniqueGamesTheorem.Explicit

structure OccurrenceGame (V E A : Type*) where
  source : E → V
  target : E → V
  permutation : E → Equiv.Perm A

structure BipartiteGame (L R E A : Type*) where
  left : E → L
  right : E → R
  permutation : E → Equiv.Perm A
  simple : Function.Injective (fun e => (left e, right e))

namespace OccurrenceGame

def Satisfied {V E A : Type*} (G : OccurrenceGame V E A)
    (labeling : V → A) (e : E) : Prop :=
  labeling (G.target e) = G.permutation e (labeling (G.source e))

instance satisfiedDecidable {V E A : Type*} [DecidableEq A]
    (G : OccurrenceGame V E A) (labeling : V → A) (e : E) :
    Decidable (G.Satisfied labeling e) := inferInstanceAs (Decidable (_ = _))

def IsTranslation {V E A : Type*} [Add A] (G : OccurrenceGame V E A) : Prop :=
  ∃ offset : E → A, ∀ e a, G.permutation e a = a + offset e

end OccurrenceGame

namespace BipartiteGame

def Satisfied {L R E A : Type*} (G : BipartiteGame L R E A)
    (leftLabeling : L → A) (rightLabeling : R → A) (e : E) : Prop :=
  rightLabeling (G.right e) = G.permutation e (leftLabeling (G.left e))

instance satisfiedDecidable {L R E A : Type*} [DecidableEq A]
    (G : BipartiteGame L R E A) (a : L → A) (b : R → A) (e : E) :
    Decidable (G.Satisfied a b e) := inferInstanceAs (Decidable (_ = _))

def IsTranslation {L R E A : Type*} [Add A] (G : BipartiteGame L R E A) : Prop :=
  ∃ offset : E → A, ∀ e a, G.permutation e a = a + offset e

end BipartiteGame

end UniqueGamesTheorem.Explicit

end

section

/-!
The four-edge subdivision.
Every input occurrence has its own three interior vertices, even when
the original endpoints coincide or another occurrence has the same endpoints.
The left/right presentation inverts the permutation on the fourth edge.
-/

namespace UniqueGamesTheorem.Explicit

open scoped BigOperators

namespace OccurrenceGame

variable {V E A : Type*} [Fintype E] [DecidableEq A]

def satisfiedCount (g : OccurrenceGame V E A) (a : V → A) : Nat :=
  ∑ e, if g.permutation e (a (g.source e)) = a (g.target e) then 1 else 0

theorem satisfiedCount_eq_sum_satisfied (g : OccurrenceGame V E A) (a : V → A) :
    satisfiedCount g a = ∑ e, if g.Satisfied a e then 1 else 0 := by
  classical
  unfold satisfiedCount
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : g.Satisfied a e
  · have h' : g.permutation e (a (g.source e)) = a (g.target e) := Eq.symm h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ g.permutation e (a (g.source e)) = a (g.target e) :=
      fun he => h he.symm
    rw [ite_eq_right h', ite_eq_right h]

variable [Fintype V] [Fintype A]

noncomputable def maxSatisfied (g : OccurrenceGame V E A) : Nat := by
  classical
  exact Finset.univ.sup (satisfiedCount g)

noncomputable def value (g : OccurrenceGame V E A) : ℝ :=
  (maxSatisfied g : ℝ) / Fintype.card E

theorem satisfiedCount_le_maxSatisfied (g : OccurrenceGame V E A) (a : V → A) :
    satisfiedCount g a ≤ maxSatisfied g := by
  classical
  exact Finset.le_sup (f := satisfiedCount g) (Finset.mem_univ a)

theorem maxSatisfied_attained [Nonempty A] (g : OccurrenceGame V E A) :
    ∃ a, satisfiedCount g a = maxSatisfied g := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (satisfiedCount g)
  exact ⟨a, ha.symm⟩

end OccurrenceGame

namespace BipartiteGame

variable {L R E A : Type*} [Fintype E] [DecidableEq A]

def satisfiedCount (g : BipartiteGame L R E A) (a : L → A) (b : R → A) : Nat :=
  ∑ e, if g.permutation e (a (g.left e)) = b (g.right e) then 1 else 0

theorem satisfiedCount_eq_sum_satisfied (g : BipartiteGame L R E A)
    (a : L → A) (b : R → A) :
    satisfiedCount g a b = ∑ e, if g.Satisfied a b e then 1 else 0 := by
  classical
  unfold satisfiedCount
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : g.Satisfied a b e
  · have h' : g.permutation e (a (g.left e)) = b (g.right e) := Eq.symm h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ g.permutation e (a (g.left e)) = b (g.right e) :=
      fun he => h he.symm
    rw [ite_eq_right h', ite_eq_right h]

variable [Fintype L] [Fintype R] [Fintype A]

noncomputable def maxSatisfied (g : BipartiteGame L R E A) : Nat := by
  classical
  exact Finset.univ.sup (fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)

noncomputable def value (g : BipartiteGame L R E A) : ℝ :=
  (maxSatisfied g : ℝ) / Fintype.card E

theorem satisfiedCount_le_maxSatisfied (g : BipartiteGame L R E A)
    (a : L → A) (b : R → A) : satisfiedCount g a b ≤ maxSatisfied g := by
  classical
  exact Finset.le_sup (f := fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)
    (Finset.mem_univ (a, b))

theorem maxSatisfied_attained [Nonempty A] (g : BipartiteGame L R E A) :
    ∃ a b, satisfiedCount g a b = maxSatisfied g := by
  classical
  obtain ⟨⟨a, b⟩, _, hab⟩ := Finset.exists_mem_eq_sup Finset.univ
    Finset.univ_nonempty
    (fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)
  exact ⟨a, b, hab.symm⟩

end BipartiteGame

namespace Subdivision

variable {V E A : Type*}

/-- Original vertices and the middle vertices `q_e`. -/
abbrev Left (V E : Type*) := V ⊕ E

/-- `false` is `p_e`, and `true` is `r_e`. -/
abbrev Right (E : Type*) := E × Bool

abbrev Edge (E : Type*) := E × Fin 4

def left (g : OccurrenceGame V E A) (ei : Edge E) : Left V E :=
  if ei.2 = 0 then Sum.inl (g.source ei.1)
  else if ei.2 = 3 then Sum.inl (g.target ei.1)
  else Sum.inr ei.1

def right (ei : Edge E) : Right E := (ei.1, decide (2 ≤ ei.2.val))

def permutation (g : OccurrenceGame V E A) (ei : Edge E) : Equiv.Perm A :=
  if ei.2 = 3 then (g.permutation ei.1).symm else Equiv.refl A

/-- The private occurrence identifier prevents parallel edges after subdivision.
This also handles a loop, which becomes a genuine four-cycle. -/
theorem endpoints_injective (g : OccurrenceGame V E A) :
    Function.Injective (fun ei : Edge E => (left g ei, right ei)) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have hef : e = f := congrArg (fun x => x.2.1) h
  subst f
  fin_cases i <;> fin_cases j <;> simp_all [left, right]

def game (g : OccurrenceGame V E A) :
    BipartiteGame (Left V E) (Right E) (Edge E) A where
  left := left g
  right := right
  permutation := permutation g
  simple := endpoints_injective g

/-- Reversing the last edge negates its translation offset. -/
theorem isTranslation [AddGroup A] (g : OccurrenceGame V E A)
    (hg : g.IsTranslation) : (game g).IsTranslation := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun ei => if ei.2 = 3 then -(c ei.1) else 0, ?_⟩
  intro ei a
  by_cases hi : ei.2 = 3
  · simp only [game, permutation, hi, ite_eq_left]
    apply (g.permutation ei.1).injective
    rw [(g.permutation ei.1).apply_symm_apply, hc]
    simp
  · simp [game, permutation, hi]

/-- In a binary additive alphabet the inverse offset is the original offset. -/
theorem binary_translation_offsets [AddGroup A]
    (hbinary : ∀ a : A, a + a = 0) (g : OccurrenceGame V E A)
    (c : E → A) (hc : ∀ e a, g.permutation e a = a + c e) :
    ∀ ei a, (game g).permutation ei a =
      a + (if ei.2 = 3 then c ei.1 else 0) := by
  intro ei a
  by_cases hi : ei.2 = 3
  · simp only [game, permutation, hi, ite_eq_left]
    apply (g.permutation ei.1).injective
    rw [(g.permutation ei.1).apply_symm_apply, hc, add_assoc, hbinary, add_zero]
  · simp [game, permutation, hi]

/-- Restrict any output labeling to the original vertices. -/
def restrict (a : Left V E → A) : V → A := fun v => a (Sum.inl v)

def extendLeft (g : OccurrenceGame V E A) (a : V → A) : Left V E → A :=
  Sum.elim a (fun e => a (g.source e))

def extendRight (g : OccurrenceGame V E A) (a : V → A) : Right E → A :=
  fun eb => a (g.source eb.1)

@[simp] theorem restrict_extendLeft (g : OccurrenceGame V E A) (a : V → A) :
    restrict (extendLeft g a) = a := rfl

/-- All four equations along the path force the original permutation equation. -/
theorem four_satisfied_implies_original (ρ : Equiv.Perm A) (u p q r v : A)
    (h₀ : u = p) (h₁ : q = p) (h₂ : q = r) (h₃ : ρ.symm v = r) :
    ρ u = v := by
  have h : u = r := h₀.trans (h₁.symm.trans h₂)
  rw [h, ← h₃, ρ.apply_symm_apply]

variable [DecidableEq A]

/-- The strongest possible path score for fixed endpoint labels is exactly
three plus the old satisfaction indicator. -/
theorem local_count_le (ρ : Equiv.Perm A) (u p q r v : A) :
    (if u = p then 1 else 0) + (if q = p then 1 else 0) +
      (if q = r then 1 else 0) + (if ρ.symm v = r then 1 else 0) ≤
        3 + (if ρ u = v then 1 else 0 : Nat) := by
  by_cases h₀ : u = p <;> by_cases h₁ : q = p <;>
    by_cases h₂ : q = r <;> by_cases h₃ : ρ.symm v = r <;>
    by_cases h : ρ u = v <;> simp_all [Equiv.symm_apply_eq]

theorem local_count_extend (ρ : Equiv.Perm A) (u v : A) :
    (if u = u then 1 else 0) + (if u = u then 1 else 0) +
      (if u = u then 1 else 0) + (if ρ.symm v = u then 1 else 0) =
        3 + (if ρ u = v then 1 else 0 : Nat) := by
  by_cases h : ρ u = v
  · have h' : ρ.symm v = u := by rw [← h, ρ.symm_apply_apply]
    simp [h, h']
  · have h' : ρ.symm v ≠ u := by
      intro he
      apply h
      rw [← he, ρ.apply_symm_apply]
    simp [h, h']

theorem count_on_occurrence_le (g : OccurrenceGame V E A)
    (a : Left V E → A) (b : Right E → A) (e : E) :
    (∑ i : Fin 4, if (game g).permutation (e, i) (a ((game g).left (e, i))) =
        b ((game g).right (e, i)) then 1 else 0) ≤
      3 + (if g.permutation e (restrict a (g.source e)) =
        restrict a (g.target e) then 1 else 0 : Nat) := by
  rw [Fin.sum_univ_four]
  exact local_count_le (g.permutation e)
      (a (Sum.inl (g.source e))) (b (e, false)) (a (Sum.inr e))
      (b (e, true)) (a (Sum.inl (g.target e)))

theorem count_on_occurrence_extend (g : OccurrenceGame V E A) (a : V → A) (e : E) :
    (∑ i : Fin 4, if (game g).permutation (e, i)
      (extendLeft g a ((game g).left (e, i))) =
        extendRight g a ((game g).right (e, i)) then 1 else 0) =
      3 + (if g.permutation e (a (g.source e)) = a (g.target e) then 1 else 0 : Nat) := by
  rw [Fin.sum_univ_four]
  simpa [game, permutation, left, right, extendLeft, extendRight] using
    local_count_extend (g.permutation e) (a (g.source e)) (a (g.target e))

variable [Fintype E]

theorem satisfiedCount_le (g : OccurrenceGame V E A)
    (a : Left V E → A) (b : Right E → A) :
    (game g).satisfiedCount a b ≤
      3 * Fintype.card E + g.satisfiedCount (restrict a) := by
  unfold BipartiteGame.satisfiedCount OccurrenceGame.satisfiedCount
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ e, (3 + (if g.permutation e (restrict a (g.source e)) =
        restrict a (g.target e) then 1 else 0 : Nat)) :=
      Finset.sum_le_sum (fun e _ => count_on_occurrence_le g a b e)
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

/-- Fresh interiors can be assigned independently, so the upper bound is attained. -/
theorem satisfiedCount_extend (g : OccurrenceGame V E A) (a : V → A) :
    (game g).satisfiedCount (extendLeft g a) (extendRight g a) =
      3 * Fintype.card E + g.satisfiedCount a := by
  unfold BipartiteGame.satisfiedCount OccurrenceGame.satisfiedCount
  rw [Fintype.sum_prod_type]
  simp_rw [count_on_occurrence_extend]
  simp [Finset.sum_add_distrib, Nat.mul_comm]

@[simp] theorem edge_count : Fintype.card (Edge E) = 4 * Fintype.card E := by
  simp [Edge, Nat.mul_comm]

@[simp] theorem left_count [Fintype V] :
    Fintype.card (Left V E) = Fintype.card V + Fintype.card E := by
  simp [Left]

@[simp] theorem right_count : Fintype.card (Right E) = 2 * Fintype.card E := by
  simp [Right, Nat.mul_comm]

variable [Fintype V] [Fintype A] [Nonempty A]

theorem maxSatisfied_eq (g : OccurrenceGame V E A) :
    (game g).maxSatisfied = 3 * Fintype.card E + g.maxSatisfied := by
  classical
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro ab _
    exact (satisfiedCount_le g ab.1 ab.2).trans
      (Nat.add_le_add_left (g.satisfiedCount_le_maxSatisfied (restrict ab.1)) _)
  · obtain ⟨a, ha⟩ := g.maxSatisfied_attained
    rw [← ha, ← satisfiedCount_extend]
    exact BipartiteGame.satisfiedCount_le_maxSatisfied _ _ _

theorem value_eq [Nonempty E] (g : OccurrenceGame V E A) :
    (game g).value = 1 - (1 - g.value) / 4 := by
  have hE : (Fintype.card E : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [BipartiteGame.value, maxSatisfied_eq, edge_count, OccurrenceGame.value]
  push_cast
  field_simp [hE]
  ring

end Subdivision

end UniqueGamesTheorem.Explicit

end

section

/-! Exact composition identities for finite distribution maps. -/
namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution
open scoped BigOperators
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem weight_eq_probability_singleton [DecidableEq A] (μ : FiniteDistribution A) (a : A) :
    μ.weight a = μ.probability (fun x => decide (x = a)) := by
  classical
  simp [probability]

theorem pushforward_comp (μ : FiniteDistribution A) (f : A → B) (g : B → C) :
    (μ.pushforward f).pushforward g = μ.pushforward (fun a => g (f a)) := by
  classical
  apply eq_of_weight_eq
  intro c
  rw [weight_eq_probability_singleton, weight_eq_probability_singleton]
  simp only [probability_pushforward]

theorem transport_eq_pushforward (μ : FiniteDistribution A) (e : A ≃ B) :
    μ.transport e = μ.pushforward e := by
  classical
  apply eq_of_weight_eq
  intro b
  rw [weight_eq_probability_singleton, weight_eq_probability_singleton,
    probability_transport, probability_pushforward]

theorem expectation_pushforward (μ : FiniteDistribution A) (f : A → B) (h : B → ℝ) :
    (μ.pushforward f).expectation h = μ.expectation (fun a => h (f a)) := by
  classical
  simp only [expectation, pushforward, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

theorem pushforward_mixture (μ : FiniteDistribution A) (ν : A → FiniteDistribution B)
    (f : B → C) :
    (μ.mixture ν).pushforward f = μ.mixture (fun a => (ν a).pushforward f) := by
  classical
  apply eq_of_weight_eq
  intro c
  rw [weight_eq_probability_singleton, weight_eq_probability_singleton]
  simp only [probability_pushforward, probability_mixture]

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

end OAI
end

-- ProductLemmas (BipartiteGame.product & relabel)
section
namespace OAI

noncomputable section

/-!
The independent graph product in the last step of the reduction.

Edges are tuples of actual base edges.  The endpoint maps remain injective,
the edge law is exactly uniform, and the associated game agrees with ordinary
parallel repetition for every pair of local strategies, including strategies
depending on their whole question tuples.  Only the completeness lower bound
uses coordinatewise strategies; no repetition soundness bound is assumed here.
-/

namespace UniqueGamesTheorem.Explicit

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

namespace BipartiteGame

variable {L R E A : Type*}

/-- Independent tuples of edges and labels.  The two endpoint types keep the
two parts separate, even when the base sets happen to have the same type. -/
def product (G : BipartiteGame L R E A) (t : ℕ) :
    BipartiteGame (Fin t → L) (Fin t → R) (Fin t → E) (Fin t → A) where
  left e i := G.left (e i)
  right e i := G.right (e i)
  permutation e :=
    { toFun := fun a i => G.permutation (e i) (a i)
      invFun := fun a i => (G.permutation (e i)).symm (a i)
      left_inv := fun a => by funext i; exact (G.permutation (e i)).left_inv (a i)
      right_inv := fun a => by funext i; exact (G.permutation (e i)).right_inv (a i) }
  simple := by
    intro e f h
    funext i
    apply G.simple
    exact Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)

@[simp] theorem product_left (G : BipartiteGame L R E A) (t : ℕ)
    (e : Fin t → E) (i : Fin t) : (G.product t).left e i = G.left (e i) := rfl

@[simp] theorem product_right (G : BipartiteGame L R E A) (t : ℕ)
    (e : Fin t → E) (i : Fin t) : (G.product t).right e i = G.right (e i) := rfl

@[simp] theorem product_permutation (G : BipartiteGame L R E A) (t : ℕ)
    (e : Fin t → E) (a : Fin t → A) (i : Fin t) :
    (G.product t).permutation e a i = G.permutation (e i) (a i) := rfl

theorem product_isTranslation [Add A] (G : BipartiteGame L R E A)
    (hG : G.IsTranslation) (t : ℕ) : (G.product t).IsTranslation := by
  obtain ⟨offset, hoffset⟩ := hG
  refine ⟨fun e i => offset (e i), ?_⟩
  intro e a
  funext i
  exact hoffset (e i) (a i)

theorem product_edge_card [Fintype E] (t : ℕ) :
    Fintype.card (Fin t → E) = Fintype.card E ^ t := by simp

theorem product_left_card [Fintype L] (t : ℕ) :
    Fintype.card (Fin t → L) = Fintype.card L ^ t := by simp

theorem product_right_card [Fintype R] (t : ℕ) :
    Fintype.card (Fin t → R) = Fintype.card R ^ t := by simp

theorem product_edges_nonempty [Nonempty E] (t : ℕ) :
    Nonempty (Fin t → E) := inferInstance

section

variable [Fintype L] [Fintype R] [Fintype E] [Fintype A] [Nonempty E]

/-- Each actual edge has equal weight. Simplicity makes the acceptance
predicate at its endpoint pair exactly its permutation constraint. -/
def toGame (G : BipartiteGame L R E A) : Game L R A A := by
  classical
  exact
    { questions := (FiniteDistribution.uniform E).pushforward
        (fun e => (G.left e, G.right e))
      accepts := fun x y a b => decide
        (∃ e, G.left e = x ∧ G.right e = y ∧ b = G.permutation e a) }

@[simp] theorem toGame_accepts_on_edge (G : BipartiteGame L R E A)
    (e : E) (a b : A) :
    G.toGame.accepts (G.left e) (G.right e) a b = true ↔
      b = G.permutation e a := by
  classical
  simp only [toGame, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hleft, hright, h⟩
    have hf : f = e := G.simple (Prod.ext hleft hright)
    simpa [hf] using h
  · intro h
    exact ⟨e, rfl, rfl, h⟩

/-- At most one accepting right answer exists for each local question pair
and left answer, including question pairs with zero edge weight. -/
theorem toGame_isProjection (G : BipartiteGame L R E A) :
    UniqueGamesTheorem.Repetition.IsProjection G.toGame := by
  classical
  intro x y a b b' hb hb'
  simp only [toGame, decide_eq_true_eq] at hb hb'
  obtain ⟨e, heL, heR, he⟩ := hb
  obtain ⟨f, hfL, hfR, hf⟩ := hb'
  have hef : e = f := G.simple (Prod.ext (heL.trans hfL.symm) (heR.trans hfR.symm))
  subst f
  exact he.trans hf.symm

/-- Acceptance probability directly on the uniform occurrence set. -/
def occurrenceSuccess (G : BipartiteGame L R E A)
    (strategy : Strategy L R A A) : ℝ := by
  classical
  exact (FiniteDistribution.uniform E).probability
    (fun e => decide (G.Satisfied strategy.1 strategy.2 e))

theorem toGame_success (G : BipartiteGame L R E A)
    (strategy : Strategy L R A A) :
    G.toGame.success strategy = G.occurrenceSuccess strategy := by
  classical
  unfold Game.success occurrenceSuccess
  change ((FiniteDistribution.uniform E).pushforward _).probability _ = _
  rw [FiniteDistribution.probability_pushforward]
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  change G.toGame.accepts (G.left e) (G.right e)
      (strategy.1 (G.left e)) (strategy.2 (G.right e)) = true ↔
    decide (G.Satisfied strategy.1 strategy.2 e) = true
  constructor
  · intro h
    exact decide_eq_true ((G.toGame_accepts_on_edge e _ _).mp h)
  · intro h
    exact (G.toGame_accepts_on_edge e _ _).mpr (of_decide_eq_true h)

/-- The probabilistic game evaluates the same unweighted edge fraction as
the explicit graph's integer occurrence counter. -/
theorem toGame_success_eq_satisfiedCount [DecidableEq A]
    (G : BipartiteGame L R E A) (strategy : Strategy L R A A) :
    G.toGame.success strategy =
      (G.satisfiedCount strategy.1 strategy.2 : ℝ) / Fintype.card E := by
  classical
  rw [toGame_success, satisfiedCount_eq_sum_satisfied]
  unfold occurrenceSuccess FiniteDistribution.probability FiniteDistribution.uniform
  simp only [decide_eq_true_eq, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.Satisfied strategy.1 strategy.2 e <;> simp [h]

/-- Independent uniform draws of base edges are exactly the uniform product
edge law, without reweighting or collapsing occurrences. -/
theorem product_uniform_edge_law (t : ℕ) :
    (FiniteDistribution.uniform E).iid t =
      FiniteDistribution.uniform (Fin t → E) :=
  FiniteDistribution.iid_uniform t

/-- The graph construction agrees with the ordinary independent repeated
game for arbitrary local tuple strategies. This is the soundness interface. -/
theorem product_success_eq_repetition (G : BipartiteGame L R E A) (t : ℕ)
    (strategy : Strategy (Fin t → L) (Fin t → R) (Fin t → A) (Fin t → A)) :
    (G.product t).toGame.success strategy = (G.toGame.repetition t).success strategy := by
  classical
  let : DecidableEq (Fin t → A) := fun a b => Classical.propDecidable (a = b)
  rw [toGame_success]
  unfold occurrenceSuccess Game.success
  change (FiniteDistribution.uniform (Fin t → E)).probability _ =
    ((G.toGame.questions.iid t).transport (Game.tupleQuestionEquiv t)).probability _
  rw [FiniteDistribution.probability_transport]
  change _ = (((FiniteDistribution.uniform E).pushforward
    (fun e => (G.left e, G.right e))).iid t).probability _
  rw [FiniteDistribution.iid_pushforward, FiniteDistribution.probability_pushforward,
    FiniteDistribution.iid_uniform]
  congr 1
  funext edges
  apply Bool.eq_iff_iff.mpr
  change _ ↔
    (G.toGame.repetition t).accepts (fun i => G.left (edges i))
      (fun i => G.right (edges i))
      (strategy.1 (fun i => G.left (edges i)))
      (strategy.2 (fun i => G.right (edges i))) = true
  rw [decide_eq_true_eq, Game.repetition_accepts_iff]
  constructor
  · intro h i
    apply (G.toGame_accepts_on_edge (edges i) _ _).mpr
    exact congrFun h i
  · intro h
    funext i
    exact (G.toGame_accepts_on_edge (edges i) _ _).mp (h i)

theorem product_coordinate_success (G : BipartiteGame L R E A) (t : ℕ)
    (strategy : Strategy L R A A) :
    (G.product t).toGame.success (Game.repeatStrategy strategy t) =
      G.toGame.success strategy ^ t := by
  rw [product_success_eq_repetition, Game.success_repeatStrategy]

/-- Scalar union bound, proved for the actual base success probability. -/
theorem one_sub_mul_one_sub_le_pow {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (t : ℕ) :
    1 - (t : ℝ) * (1 - p) ≤ p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hmul := mul_le_mul_of_nonneg_right ih hp0
      have hnonneg : 0 ≤ (t : ℝ) * (1 - p) ^ 2 := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- The coordinatewise honest labeling loses at most `t` times the base
error. This does not restrict the strategies covered by the soundness bridge. -/
theorem product_coordinate_completeness (G : BipartiteGame L R E A) (t : ℕ)
    (strategy : Strategy L R A A) {error : ℝ}
    (hcomplete : 1 - error ≤ G.toGame.success strategy) :
    1 - (t : ℝ) * error ≤
      (G.product t).toGame.success (Game.repeatStrategy strategy t) := by
  rw [product_coordinate_success]
  have hbound := one_sub_mul_one_sub_le_pow
    (G.toGame.success_nonnegative strategy) (G.toGame.success_le_one strategy) t
  have hmul := mul_le_mul_of_nonneg_left hcomplete (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  linarith

variable [Nonempty A]

/-- The finite maximum over arbitrary local strategies is exactly the
explicit graph value used by the subdivision identity. -/
theorem toGame_value [DecidableEq A] (G : BipartiteGame L R E A) :
    G.toGame.value = G.value := by
  apply le_antisymm
  · apply (G.toGame.value_le_iff _).2
    intro strategy
    rw [toGame_success_eq_satisfiedCount, value]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (G.satisfiedCount_le_maxSatisfied strategy.1 strategy.2))
      (Nat.cast_nonneg _)
  · obtain ⟨a, b, hab⟩ := G.maxSatisfied_attained
    have hs := G.toGame.success_le_value (a, b)
    rw [toGame_success_eq_satisfiedCount, hab] at hs
    exact hs

theorem product_value_eq_repetition (G : BipartiteGame L R E A) (t : ℕ) :
    (G.product t).toGame.value = (G.toGame.repetition t).value := by
  apply le_antisymm
  · apply ((G.product t).toGame.value_le_iff _).2
    intro strategy
    rw [product_success_eq_repetition]
    exact (G.toGame.repetition t).success_le_value strategy
  · apply ((G.toGame.repetition t).value_le_iff _).2
    intro strategy
    rw [← product_success_eq_repetition]
    exact (G.product t).toGame.success_le_value strategy

theorem product_completeness (G : BipartiteGame L R E A) (t : ℕ) {error : ℝ}
    (hcomplete : 1 - error ≤ G.toGame.value) :
    1 - (t : ℝ) * error ≤ (G.product t).toGame.value := by
  obtain ⟨strategy, hstrategy⟩ := G.toGame.exists_optimal_strategy
  have hs := G.product_coordinate_completeness t strategy (hstrategy.symm ▸ hcomplete)
  exact hs.trans ((G.product t).toGame.success_le_value _)

end

/-- A change of alphabet coordinates keeps endpoints and edge identities. -/
def relabel {B : Type*} (G : BipartiteGame L R E A) (e : A ≃ B) :
    BipartiteGame L R E B where
  left := G.left
  right := G.right
  permutation f := e.symm.trans ((G.permutation f).trans e)
  simple := G.simple

theorem relabel_isTranslation {B : Type*} [Add A] [Add B]
    (G : BipartiteGame L R E A) (e : A ≃+ B) (hG : G.IsTranslation) :
    (G.relabel e.toEquiv).IsTranslation := by
  obtain ⟨offset, hoffset⟩ := hG
  refine ⟨fun f => e (offset f), ?_⟩
  intro f b
  change e (G.permutation f (e.symm b)) = b + e (offset f)
  rw [hoffset, map_add, e.apply_symm_apply]

section

variable {B : Type*} [Fintype L] [Fintype R] [Fintype E]
  [Fintype A] [Fintype B] [Nonempty E]

/-- Alphabet coordinates are changed locally at each endpoint. -/
theorem relabel_success (G : BipartiteGame L R E A) (e : A ≃ B)
    (strategy : Strategy L R B B) :
    (G.relabel e).toGame.success strategy =
      G.toGame.success (fun x => e.symm (strategy.1 x), fun y => e.symm (strategy.2 y)) := by
  classical
  rw [toGame_success, toGame_success]
  unfold occurrenceSuccess
  congr 1
  funext f
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have h' := of_decide_eq_true h
    apply decide_eq_true
    apply e.injective
    simpa only [Satisfied, relabel, Equiv.trans_apply, Equiv.apply_symm_apply] using h'
  · intro h
    have h' := of_decide_eq_true h
    apply decide_eq_true
    simpa only [Satisfied, relabel, Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg e h'

theorem relabel_success_forward (G : BipartiteGame L R E A) (e : A ≃ B)
    (strategy : Strategy L R A A) :
    (G.relabel e).toGame.success
      (fun x => e (strategy.1 x), fun y => e (strategy.2 y)) =
      G.toGame.success strategy := by
  rw [relabel_success]
  congr 1
  apply Prod.ext <;> funext x <;> simp

theorem relabel_value [Nonempty A] [Nonempty B]
    (G : BipartiteGame L R E A) (e : A ≃ B) :
    (G.relabel e).toGame.value = G.toGame.value := by
  apply le_antisymm
  · apply ((G.relabel e).toGame.value_le_iff _).2
    intro strategy
    rw [relabel_success]
    exact G.toGame.success_le_value _
  · apply (G.toGame.value_le_iff _).2
    intro strategy
    rw [← G.relabel_success_forward e strategy]
    exact (G.relabel e).toGame.success_le_value _

end

end BipartiteGame
end UniqueGamesTheorem.Explicit
end
end OAI
end

-- ProductSoundness (product_explicit_soundness)
section
namespace OAI

section

/-!
The final graph product inherits the alphabet-independent repetition estimate
through its proved uniform occurrence law and arbitrary-local-strategy bridge.
The only input soundness premise is the base graph's actual finite maximum.
-/

namespace UniqueGamesTheorem.Explicit.BipartiteGame


open UniqueGamesTheorem.Foundations.Games

noncomputable section

variable {L R E A : Type*}
  [Fintype L] [Fintype R] [Fintype E] [Fintype A]
  [Nonempty E] [Nonempty A]

theorem product_soundness_rate (G : BipartiteGame L R E A) (t : ℕ)
    (hvalue : G.toGame.value ≤ 1 - (1 : ℝ) / 800) :
    (G.product t).toGame.value ≤ (1 - (1 : ℝ) / 10240000) ^ t := by
  rw [product_value_eq_repetition]
  exact UniqueGamesTheorem.Repetition.final_repetition_value
    G.toGame G.toGame_isProjection t hvalue

theorem product_soundness (G : BipartiteGame L R E A) (t : ℕ) {δ : ℝ}
    (hcount : (1 - (1 : ℝ) / 10240000) ^ t ≤ δ)
    (hvalue : G.toGame.value ≤ 1 - (1 : ℝ) / 800) :
    (G.product t).toGame.value ≤ δ :=
  (G.product_soundness_rate t hvalue).trans hcount

theorem product_explicit_soundness [DecidableEq A]
    (G : BipartiteGame L R E A) (t : ℕ) {δ : ℝ}
    (hcount : (1 - (1 : ℝ) / 10240000) ^ t ≤ δ)
    (hvalue : G.value ≤ 1 - (1 : ℝ) / 800) :
    (G.product t).value ≤ δ := by
  classical
  rw [← toGame_value]
  exact G.product_soundness t hcount (by simpa only [toGame_value] using hvalue)

end
end UniqueGamesTheorem.Explicit.BipartiteGame
end
end OAI
end

-- AmplifyBridge

section
namespace AmplifyBridge

open scoped BigOperators
open OMA.S_wp_unique_games_conjecture
open Compact.WS
open OAI.UniqueGamesTheorem.Explicit

abbrev Mat (q : ℕ) := (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}

def matWords {q : ℕ} (G : Mat q) : List ℕ :=
  [G.1, q, G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val

def mb {q : ℕ} (G : Mat q) : List Bool :=
  (matWords G).flatMap unary

noncomputable def frac {q : ℕ} (G : Mat q) (a : Fin G.1 → Fin q) : ℝ :=
  (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length

def trans {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) : Prop :=
  ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v

lemma flatMap_unary_eq_ugWords (ws : List ℕ) : ws.flatMap unary = ugWords ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, unary, ugWords,
      OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords,
      OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord]
    rw [ih]

lemma zmod2_vec_add_self {s : ℕ} (v : Fin s → ZMod 2) : v + v = 0 := by
  funext j
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h (v j)

lemma perm_symm_eq_self {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    (π : Equiv.Perm (Fin q)) (htr : ∃ v, ∀ i, c (π i) = c i + v) :
    π.symm = π := by
  obtain ⟨v, hv⟩ := htr
  refine Equiv.ext fun i => ?_
  apply π.injective
  rw [π.apply_symm_apply]
  apply c.injective
  rw [hv (π i), hv i, add_assoc, zmod2_vec_add_self, add_zero]

/-! ### 1. Generic rendering of a `BipartiteGame` to `OMA.S_wp_unique_games_conjecture.Instance` -/

lemma filter_length_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih]

lemma countP_nodup_univ {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (hmem : ∀ x : α, x ∈ l) (p : α → Bool) :
    l.countP p = ∑ x : α, if p x then 1 else 0 := by
  have hto : l.toFinset = Finset.univ := by
    ext x
    simp [hmem x]
  rw [← hto]
  clear hto hmem
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp hnodup
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.countP_cons, ih hnd]
    cases p a <;> simp [Nat.add_comm]

lemma length_nodup_univ {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (hmem : ∀ x : α, x ∈ l) :
    l.length = Fintype.card α := by
  have h := countP_nodup_univ l hnodup hmem (fun _ => true)
  simpa using h

def renderOMA {L R E : Type*} {N K : ℕ}
    (B : BipartiteGame L R E (Fin K))
    (vEquiv : (L ⊕ R) ≃ Fin N)
    (eList : List E) (hne : eList ≠ []) (hnodup : eList.Nodup) : Instance K where
  n := N
  edges := eList.map fun e =>
    (vEquiv (Sum.inl (B.left e)), vEquiv (Sum.inr (B.right e)), B.permutation e)
  nonempty := by simpa using hne
  simple := by
    rw [List.map_map]
    refine hnodup.map ?_
    intro e₁ e₂ h
    dsimp at h
    have h1 := Sum.inl.inj (vEquiv.injective (congrArg Prod.fst h))
    have h2 := Sum.inr.inj (vEquiv.injective (congrArg Prod.snd h))
    exact B.simple (Prod.ext h1 h2)

lemma renderOMA_satisfied {L R E : Type*} [Fintype E] [DecidableEq E] {N K : ℕ}
    (B : BipartiteGame L R E (Fin K))
    (vEquiv : (L ⊕ R) ≃ Fin N)
    (eList : List E) (hne : eList ≠ []) (hnodup : eList.Nodup) (hmem : ∀ e : E, e ∈ eList)
    (a : Fin N → Fin K) :
    (renderOMA B vEquiv eList hne hnodup).satisfied a =
      B.satisfiedCount (fun l => a (vEquiv (Sum.inl l))) (fun r => a (vEquiv (Sum.inr r))) := by
  unfold Instance.satisfied renderOMA BipartiteGame.satisfiedCount
  dsimp only
  rw [filter_length_eq_countP, List.countP_map, countP_nodup_univ eList hnodup hmem]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [Function.comp]
  by_cases h : B.permutation e (a (vEquiv (Sum.inl (B.left e)))) = a (vEquiv (Sum.inr (B.right e)))
  · have h' : decide (a (vEquiv (Sum.inr (B.right e))) =
        B.permutation e (a (vEquiv (Sum.inl (B.left e))))) = true := decide_eq_true h.symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ decide (a (vEquiv (Sum.inr (B.right e))) =
        B.permutation e (a (vEquiv (Sum.inl (B.left e))))) = true := by
      simp only [decide_eq_true_eq]
      exact fun he => h he.symm
    rw [if_neg h', if_neg h]

lemma renderOMA_fraction_le {L R E : Type*} [Fintype L] [Fintype R] [Fintype E] [DecidableEq E]
    {N K : ℕ} (B : BipartiteGame L R E (Fin K))
    (vEquiv : (L ⊕ R) ≃ Fin N)
    (eList : List E) (hne : eList ≠ []) (hnodup : eList.Nodup) (hmem : ∀ e : E, e ∈ eList)
    (a : Fin N → Fin K) :
    (renderOMA B vEquiv eList hne hnodup).fraction a ≤ B.value := by
  unfold Instance.fraction BipartiteGame.value
  rw [renderOMA_satisfied B vEquiv eList hne hnodup hmem a]
  have hlen : (renderOMA B vEquiv eList hne hnodup).edges.length = Fintype.card E := by
    simp [renderOMA, length_nodup_univ eList hnodup hmem]
  rw [hlen]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (B.satisfiedCount_le_maxSatisfied _ _))
    (Nat.cast_nonneg _)

lemma renderOMA_exists_fraction_ge {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    [DecidableEq E] {N K : ℕ} [Nonempty (Fin K)] (B : BipartiteGame L R E (Fin K))
    (vEquiv : (L ⊕ R) ≃ Fin N)
    (eList : List E) (hne : eList ≠ []) (hnodup : eList.Nodup) (hmem : ∀ e : E, e ∈ eList)
    {c : ℝ} (hc : c ≤ B.value) :
    ∃ a : Fin N → Fin K, c ≤ (renderOMA B vEquiv eList hne hnodup).fraction a := by
  obtain ⟨aL, aR, hmax⟩ := B.maxSatisfied_attained
  let a : Fin N → Fin K := fun v => Sum.elim aL aR (vEquiv.symm v)
  refine ⟨a, hc.trans ?_⟩
  unfold Instance.fraction BipartiteGame.value
  rw [renderOMA_satisfied B vEquiv eList hne hnodup hmem a]
  have hL : (fun l => a (vEquiv (Sum.inl l))) = aL := by funext l; simp [a]
  have hR : (fun r => a (vEquiv (Sum.inr r))) = aR := by funext r; simp [a]
  have hlen : (renderOMA B vEquiv eList hne hnodup).edges.length = Fintype.card E := by
    simp [renderOMA, length_nodup_univ eList hnodup hmem]
  rw [hL, hR, hmax, hlen]

/-! ### 2. OccurrenceGame, Subdivision, and Product Value Lemmas -/

def occGame {q : ℕ} (G : Mat q) : OccurrenceGame (Fin G.1) (Fin G.2.val.length) (Fin q) where
  source i := G.2.val[i].1
  target i := G.2.val[i].2.1
  permutation i := G.2.val[i].2.2

lemma list_countP_eq_sum_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = ∑ i : Fin l.length, if p l[i] then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih]
    symm
    change (∑ i : Fin (xs.length + 1), if p (x :: xs)[i.val] then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      Fin.getElem_fin]
    exact Nat.add_comm _ _

lemma occGame_satisfiedCount {q : ℕ} (G : Mat q) (a : Fin G.1 → Fin q) :
    (occGame G).satisfiedCount a =
      G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) := by
  unfold OccurrenceGame.satisfiedCount occGame
  rw [list_countP_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.getElem_fin]
  by_cases h : G.2.val[i.val].2.2 (a G.2.val[i.val].1) = a G.2.val[i.val].2.1
  · have h' : decide (a G.2.val[i.val].2.1 = G.2.val[i.val].2.2 (a G.2.val[i.val].1)) = true :=
      decide_eq_true h.symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ decide (a G.2.val[i.val].2.1 = G.2.val[i.val].2.2 (a G.2.val[i.val].1)) = true := by
      simp only [decide_eq_true_eq]
      exact fun he => h he.symm
    rw [if_neg h, if_neg h']

lemma occGame_value_ge {q : ℕ} (G : Mat q) {c : ℝ}
    (h : ∃ a, c ≤ frac G a) : c ≤ (occGame G).value := by
  obtain ⟨a, ha⟩ := h
  refine ha.trans ?_
  unfold frac OccurrenceGame.value
  rw [← occGame_satisfiedCount G a, Fintype.card_fin]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((occGame G).satisfiedCount_le_maxSatisfied a))
    (Nat.cast_nonneg _)

lemma occGame_value_le {q : ℕ} [Nonempty (Fin q)] (G : Mat q) {s : ℝ}
    (h : ∀ a, frac G a ≤ s) : (occGame G).value ≤ s := by
  obtain ⟨a, ha⟩ := (occGame G).maxSatisfied_attained
  unfold OccurrenceGame.value
  rw [← ha, occGame_satisfiedCount G a, Fintype.card_fin]
  exact h a

def subGame {q : ℕ} (G : Mat q) := Subdivision.game (occGame G)

def prodGame {q : ℕ} (G : Mat q) (t : ℕ) :=
  ((subGame G).product t).relabel (finFunctionFinEquiv : (Fin t → Fin q) ≃ Fin (q ^ t))

lemma prodGame_completeness {q : ℕ} (hq : 2 ≤ q) (G : Mat q) (t : ℕ)
    {d δ : ℝ} (hbud : (t : ℝ) * (d / 4) ≤ δ) (hc : ∃ a, 1 - d ≤ frac G a) :
    1 - δ ≤ (prodGame G t).value := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (q ^ t)) := ⟨⟨0, pow_pos (by omega) t⟩⟩
  have hm : 0 < G.2.val.length := List.length_pos_of_ne_nil G.2.property
  have : Nonempty (Fin G.2.val.length) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin G.2.val.length × Fin 4) := ⟨(⟨0, hm⟩, 0)⟩
  have hocc : 1 - d ≤ (occGame G).value := occGame_value_ge G hc
  have hsub : 1 - d / 4 ≤ (subGame G).value := by
    unfold subGame
    rw [Subdivision.value_eq]
    linarith
  have hsub' : 1 - d / 4 ≤ (subGame G).toGame.value := by
    rwa [BipartiteGame.toGame_value]
  have hprod := (subGame G).product_completeness t hsub'
  have hval : (prodGame G t).value = ((subGame G).product t).toGame.value := by
    rw [← BipartiteGame.toGame_value, prodGame, BipartiteGame.relabel_value]
  rw [hval]
  linarith

lemma prodGame_soundness {q : ℕ} (hq : 2 ≤ q) (G : Mat q) (t : ℕ)
    {ε : ℝ} (hrate : (1 - (1 : ℝ) / 10240000) ^ t ≤ ε)
    (hs : ∀ a, frac G a ≤ 99 / 100) :
    (prodGame G t).value ≤ ε := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (q ^ t)) := ⟨⟨0, pow_pos (by omega) t⟩⟩
  have hm : 0 < G.2.val.length := List.length_pos_of_ne_nil G.2.property
  have : Nonempty (Fin G.2.val.length) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin G.2.val.length × Fin 4) := ⟨(⟨0, hm⟩, 0)⟩
  have hocc : (occGame G).value ≤ 99 / 100 := occGame_value_le G hs
  have hsub : (subGame G).toGame.value ≤ 1 - (1 : ℝ) / 800 := by
    rw [BipartiteGame.toGame_value]
    unfold subGame
    rw [Subdivision.value_eq]
    linarith
  have hprod := (subGame G).product_soundness t hrate hsub
  have hval : (prodGame G t).value = ((subGame G).product t).toGame.value := by
    rw [← BipartiteGame.toGame_value, prodGame, BipartiteGame.relabel_value]
  rwa [hval]

/-! ### 3. Explicit Vertex Equivalences and Edge Tuple List -/

def leftBaseEquiv (n m : ℕ) : (Fin n ⊕ Fin m) ≃ Fin (n + m) := finSumFinEquiv

def rightSplitEquiv (m : ℕ) : (Fin m × Bool) ≃ (Fin m ⊕ Fin m) where
  toFun ib := if ib.2 then Sum.inr ib.1 else Sum.inl ib.1
  invFun := Sum.elim (fun i => (i, false)) (fun i => (i, true))
  left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv := fun x => by cases x <;> rfl

def rightBaseEquiv (m : ℕ) : (Fin m × Bool) ≃ Fin (m + m) :=
  (rightSplitEquiv m).trans finSumFinEquiv

def tupleEquiv {X : Type*} {d : ℕ} (e : X ≃ Fin d) (t : ℕ) : (Fin t → X) ≃ Fin (d ^ t) :=
  (Equiv.piCongrRight fun _ : Fin t => e).trans finFunctionFinEquiv

def prodVertexEquiv (n m t : ℕ) :
    ((Fin t → (Fin n ⊕ Fin m)) ⊕ (Fin t → (Fin m × Bool))) ≃
      Fin ((n + m) ^ t + (m + m) ^ t) :=
  (Equiv.sumCongr (tupleEquiv (leftBaseEquiv n m) t) (tupleEquiv (rightBaseEquiv m) t)).trans
    finSumFinEquiv

lemma prodVertexEquiv_left_val (n m t : ℕ) (x : Fin t → (Fin n ⊕ Fin m)) :
    (prodVertexEquiv n m t (Sum.inl x)).val =
      ∑ j : Fin t, (leftBaseEquiv n m (x j)).val * (n + m) ^ j.val := by
  simp [prodVertexEquiv, tupleEquiv]

lemma prodVertexEquiv_right_val (n m t : ℕ) (y : Fin t → (Fin m × Bool)) :
    (prodVertexEquiv n m t (Sum.inr y)).val =
      (n + m) ^ t + ∑ j : Fin t, (rightBaseEquiv m (y j)).val * (m + m) ^ j.val := by
  simp [prodVertexEquiv, tupleEquiv]

def baseSlots (m : ℕ) (i : Fin m) : List (Fin m × Fin 4) :=
  [(i, 0), (i, 1), (i, 2), (i, 3)]

def baseEdgeList (m : ℕ) : List (Fin m × Fin 4) :=
  (List.finRange m).flatMap (baseSlots m)

lemma baseEdgeList_mem {m : ℕ} (x : Fin m × Fin 4) : x ∈ baseEdgeList m := by
  rcases x with ⟨i, s⟩
  rw [baseEdgeList, List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  fin_cases s <;> simp [baseSlots]

lemma baseSlots_nodup (m : ℕ) (i : Fin m) : (baseSlots m i).Nodup := by
  simp [baseSlots, List.nodup_cons]

lemma baseEdgeList_nodup (m : ℕ) : (baseEdgeList m).Nodup := by
  rw [baseEdgeList, List.nodup_flatMap]
  refine ⟨fun i _ => baseSlots_nodup m i,
    (List.nodup_finRange m).pairwise_of_forall_ne fun i _ j _ hij => ?_⟩
  intro x hxi hxj
  have hi : x.1 = i := by
    simp only [baseSlots, List.mem_cons, List.not_mem_nil, or_false] at hxi
    rcases hxi with rfl | rfl | rfl | rfl <;> rfl
  have hj : x.1 = j := by
    simp only [baseSlots, List.mem_cons, List.not_mem_nil, or_false] at hxj
    rcases hxj with rfl | rfl | rfl | rfl <;> rfl
  exact hij (hi.symm.trans hj)

lemma baseEdgeList_ne_nil {m : ℕ} (hm : 0 < m) : baseEdgeList m ≠ [] := by
  intro h
  have := baseEdgeList_mem (⟨0, hm⟩, (0 : Fin 4))
  rw [h] at this
  cases this

def tupleList {α : Type*} : (r : ℕ) → List α → List (Fin r → α)
  | 0, _ => [Fin.elim0]
  | r + 1, xs => xs.flatMap fun a => (tupleList r xs).map fun f => Fin.cons a f

lemma tupleList_mem {α : Type*} : ∀ (r : ℕ) {xs : List α} (_ : ∀ a : α, a ∈ xs) (f : Fin r → α),
    f ∈ tupleList r xs
  | 0, _, _, f => by
    simp only [tupleList, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | r + 1, xs, hxs, f => by
    rw [tupleList, List.mem_flatMap]
    refine ⟨f 0, hxs (f 0), List.mem_map.mpr ⟨Fin.tail f, tupleList_mem r hxs (Fin.tail f), ?_⟩⟩
    exact Fin.cons_self_tail f

lemma fin_cons_inj {α : Type*} {r : ℕ} {a₁ a₂ : α} {f₁ f₂ : Fin r → α}
    (h : (Fin.cons a₁ f₁ : Fin (r + 1) → α) = Fin.cons a₂ f₂) : a₁ = a₂ ∧ f₁ = f₂ := by
  refine ⟨by simpa using congrFun h 0, funext fun j => ?_⟩
  simpa using congrFun h j.succ

lemma tupleList_nodup {α : Type*} : ∀ (r : ℕ) {xs : List α}, xs.Nodup → (tupleList r xs).Nodup
  | 0, _, _ => List.nodup_singleton _
  | r + 1, xs, hnd => by
    rw [tupleList, List.nodup_flatMap]
    refine ⟨fun a _ => (tupleList_nodup r hnd).map fun f₁ f₂ h => (fin_cons_inj h).2, ?_⟩
    exact hnd.pairwise_of_forall_ne fun a₁ _ a₂ _ hne g hg₁ hg₂ => by
      obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨f₂, _, heq⟩ := List.mem_map.mp hg₂
      exact hne (fin_cons_inj heq).1.symm

lemma tupleList_ne_nil {α : Type*} : ∀ (r : ℕ) {xs : List α}, xs ≠ [] → tupleList r xs ≠ []
  | 0, _, _ => List.cons_ne_nil _ _
  | r + 1, xs, hne => by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [tupleList, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
      intro h
      exact tupleList_ne_nil r (List.cons_ne_nil a rest) h.1

def buildInstance {q : ℕ} (G : Mat q) (t : ℕ) : Instance (q ^ t) :=
  have hm : 0 < G.2.val.length := List.length_pos_of_ne_nil G.2.property
  renderOMA (prodGame G t)
    (prodVertexEquiv G.1 G.2.val.length t)
    (tupleList t (baseEdgeList G.2.val.length))
    (tupleList_ne_nil t (baseEdgeList_ne_nil hm))
    (tupleList_nodup t (baseEdgeList_nodup G.2.val.length))

/-! ### 4. Word-Stream Machine (`Compact.WS`) for `buildInstance` -/

lemma flatMap_fixed_len_getD {α : Type*} :
    ∀ (es : List α) (f : α → List ℕ) (L : ℕ),
      (∀ e ∈ es, (f e).length = L) →
      ∀ (i : Fin es.length) (r : ℕ), r < L →
        (es.flatMap f).getD (L * i.val + r) 0 = (f es[i]).getD r 0
  | [], _, _, _, i, _, _ => Fin.elim0 i
  | e :: rest, f, L, hL, i, r, hr => by
    have heL : (f e).length = L := hL e (List.Mem.head _)
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, List.flatMap_cons,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      rfl
    · intro j
      simp only [Fin.val_succ, List.flatMap_cons, List.getD_eq_getElem?_getD]
      have hidx : L * (j.val + 1) + r = (f e).length + (L * j.val + r) := by rw [heL]; ring
      rw [hidx, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact flatMap_fixed_len_getD rest f L (fun x hx => hL x (List.Mem.tail _ hx)) j r hr

lemma cntW_mb_n {q : ℕ} (G : Mat q) : cntW (mb G) 0 = G.1 := by
  rw [mb, flatMap_unary_eq_ugWords, cntW_words]
  rfl

lemma cntW_mb_m {q : ℕ} (G : Mat q) : cntW (mb G) 2 = G.2.val.length := by
  rw [mb, flatMap_unary_eq_ugWords, cntW_words]
  rfl

lemma getD_cons3 (a b c : ℕ) (xs : List ℕ) (k : ℕ) :
    (a :: b :: c :: xs).getD (3 + k) 0 = xs.getD k 0 := by
  have h : 3 + k = k + 1 + 1 + 1 := by omega
  rw [h]
  simp [List.getD_eq_getElem?_getD]

lemma matWords_edge_getD {q : ℕ} (G : Mat q) (i : Fin G.2.val.length) (r : ℕ) (hr : r < q + 2) :
    cntW (mb G) (3 + (q + 2) * i.val + r) =
      ([G.2.val[i].1.val, G.2.val[i].2.1.val] ++
        (List.finRange q).map fun j => (G.2.val[i].2.2 j).val).getD r 0 := by
  rw [mb, flatMap_unary_eq_ugWords, cntW_words]
  unfold matWords
  have h1 : 3 + (q + 2) * i.val + r = 3 + ((q + 2) * i.val + r) := by omega
  rw [h1]
  simp only [List.cons_append, List.nil_append, getD_cons3]
  exact flatMap_fixed_len_getD G.2.val
    (fun e => e.1.val :: e.2.1.val :: (List.finRange q).map fun j => (e.2.2 j).val)
    (q + 2) (fun e _ => by simp) i r hr

lemma cntW_mb_u {q : ℕ} (G : Mat q) (i : Fin G.2.val.length) :
    cntW (mb G) (3 + (q + 2) * i.val) = G.2.val[i].1.val := by
  simpa using matWords_edge_getD G i 0 (by omega)

lemma cntW_mb_v {q : ℕ} (G : Mat q) (i : Fin G.2.val.length) :
    cntW (mb G) (3 + (q + 2) * i.val + 1) = G.2.val[i].2.1.val := by
  simpa using matWords_edge_getD G i 1 (by omega)

lemma cntW_mb_perm {q : ℕ} (G : Mat q) (i : Fin G.2.val.length) (j : Fin q) :
    cntW (mb G) (3 + (q + 2) * i.val + (2 + j.val)) = (G.2.val[i].2.2 j).val := by
  have h := matWords_edge_getD G i (2 + j.val) (by omega)
  rw [h]
  have h2 : 2 + j.val = j.val + 1 + 1 := by omega
  rw [h2]
  simp [List.getD_eq_getElem?_getD, j.isLt]

def addE {α : Type} (a b : E α) : E α := .bin .add a b
def mulE {α : Type} (a b : E α) : E α := .bin .mul a b

@[simp] lemma val_addE {α : Type} (a b : E α) (x : List Bool) (v : α → ℕ) :
    (addE a b).val x v = a.val x v + b.val x v := rfl

@[simp] lemma val_mulE {α : Type} (a b : E α) (x : List Bool) (v : α → ℕ) :
    (mulE a b).val x v = a.val x v * b.val x v := rfl

def powE {α : Type} (base : E α) : ℕ → E α
  | 0 => .const 1
  | r + 1 => mulE (powE base r) base

@[simp] lemma val_powE {α : Type} (base : E α) (r : ℕ) (x : List Bool) (v : α → ℕ) :
    (powE base r).val x v = (base.val x v) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [powE, pow_succ, ih]

def sumFinE {α : Type} : {r : ℕ} → (Fin r → E α) → E α
  | 0, _ => .const 0
  | _ + 1, f => addE (f 0) (sumFinE fun j => f j.succ)

@[simp] lemma val_sumFinE {α : Type} {r : ℕ} (f : Fin r → E α) (x : List Bool) (v : α → ℕ) :
    (sumFinE f).val x v = ∑ j : Fin r, (f j).val x v := by
  induction r with
  | zero => simp [sumFinE, E.val]
  | succ r ih => rw [Fin.sum_univ_succ]; simp [sumFinE, ih]

def catListW {α : Type} : List (W α) → W α
  | [] => .nil
  | w :: ws => .cat w (catListW ws)

@[simp] lemma eval_catListW {α : Type} (ws : List (W α)) (x : List Bool) (v : α → ℕ) :
    (catListW ws).eval x v = ws.flatMap fun w => w.eval x v := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [catListW, W.eval, ih]

def nE {α : Type} : E α := E.wordE (.const 0)
def mE {α : Type} : E α := E.wordE (.const 2)
def nmE {α : Type} : E α := addE nE mE
def mmE {α : Type} : E α := addE mE mE

def leftCoordE {α : Type} (q : ℕ) (idxE : E α) : Fin 4 → E α
  | 0 => E.wordE (addE (.const 3) (mulE (.const (q + 2)) idxE))
  | 1 => addE nE idxE
  | 2 => addE nE idxE
  | 3 => E.wordE (addE (addE (.const 3) (mulE (.const (q + 2)) idxE)) (.const 1))

def rightCoordE {α : Type} (idxE : E α) : Fin 4 → E α
  | 0 => idxE
  | 1 => idxE
  | 2 => addE mE idxE
  | 3 => addE mE idxE

def permCoordE {α : Type} (q : ℕ) (idxE : E α) (slot : Fin 4) (lbl : Fin q) : E α :=
  if slot = 3 then
    E.wordE (addE (addE (.const 3) (mulE (.const (q + 2)) idxE)) (.const (2 + lbl.val)))
  else
    .const lbl.val

def rowW {α : Type} (q t : ℕ) (tup : Fin t → E α × Fin 4) : W α :=
  let src := sumFinE fun j : Fin t => mulE (leftCoordE q (tup j).1 (tup j).2) (powE nmE j.val)
  let dst := addE (powE nmE t)
    (sumFinE fun j : Fin t => mulE (rightCoordE (tup j).1 (tup j).2) (powE mmE j.val))
  let imgs := (List.finRange (q ^ t)).map fun a : Fin (q ^ t) =>
    W.word (sumFinE fun j : Fin t =>
      mulE (permCoordE q (tup j).1 (tup j).2 (finFunctionFinEquiv.symm a j)) (.const (q ^ j.val)))
  catListW ([W.word src, W.word dst] ++ imgs)

def genLoop : (r : ℕ) → ∀ {α : Type},
    (∀ {β : Type}, (α → β) → (Fin r → E β × Fin 4) → W β) → W α
  | 0, _, k => k id Fin.elim0
  | r + 1, α, k =>
      W.range mE <|
        let step (s : Fin 4) : W (Option α) :=
          genLoop r (α := Option α) fun {_} lift rest =>
            k (lift ∘ some) (Fin.cons (E.var (lift none), s) rest)
        W.cat (W.cat (step 0) (step 1)) (W.cat (step 2) (step 3))

lemma list_range_flatMap_eq_finRange {β : Type*} (m : ℕ) (f : ℕ → List β) :
    (List.range m).flatMap f = (List.finRange m).flatMap (fun i : Fin m => f i.val) := by
  have h : List.range m = (List.finRange m).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [h, List.flatMap_map]

lemma flatMap_assoc_local {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatMap_append, ih]

lemma flatMap_eq_of_forall {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ a, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

lemma eval_genLoop {q : ℕ} (G : Mat q) :
    ∀ (r : ℕ) {α : Type}
      (k : ∀ {β : Type}, (α → β) → (Fin r → E β × Fin 4) → W β)
      (sem : (α → ℕ) → (Fin r → Fin G.2.val.length × Fin 4) → List ℕ),
      (∀ {β : Type} (lift : α → β) (tup : Fin r → E β × Fin 4) (env : β → ℕ)
          (_ : ∀ a : α, env (lift a) < G.2.val.length)
          (hbound : ∀ j : Fin r, (tup j).1.val (mb G) env < G.2.val.length),
        (k lift tup).eval (mb G) env =
          sem (env ∘ lift) (fun j => (⟨(tup j).1.val (mb G) env, hbound j⟩, (tup j).2))) →
      ∀ (env : α → ℕ) (_ : ∀ a : α, env a < G.2.val.length),
        (genLoop r k).eval (mb G) env =
          (tupleList r (baseEdgeList G.2.val.length)).flatMap (sem env)
  | 0, α, k, sem, hk, env, henv => by
    simp only [genLoop, tupleList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hk id Fin.elim0 env henv (fun j => Fin.elim0 j)]
    congr 2
    funext j
    exact Fin.elim0 j
  | r + 1, α, k, sem, hk, env, henv => by
    have hm_eval : (mE : E α).val (mb G) env = G.2.val.length := by
      simp [mE, val_wordE, E.val, cntW_mb_m]
    simp only [genLoop, W.eval, hm_eval]
    rw [list_range_flatMap_eq_finRange]
    have hstep : ∀ (s : Fin 4) (i : Fin G.2.val.length),
        (genLoop r (α := Option α) (fun {_} lift rest =>
          k (lift ∘ some) (Fin.cons (E.var (lift none), s) rest))).eval
            (mb G) (fun o => o.elim i.val env) =
          (tupleList r (baseEdgeList G.2.val.length)).flatMap fun f =>
            sem env (Fin.cons (i, s) f) := by
      intro s i
      let sem' : (Option α → ℕ) → (Fin r → Fin G.2.val.length × Fin 4) → List ℕ :=
        fun env1 f =>
          if hlt : env1 none < G.2.val.length then
            sem (env1 ∘ some) (Fin.cons (⟨env1 none, hlt⟩, s) f)
          else []
      have henv1 : ∀ o : Option α, (fun o => o.elim i.val env) o < G.2.val.length := by
        rintro (_ | a)
        · exact i.isLt
        · exact henv a
      have hrw := eval_genLoop G r
        (fun {_} lift rest => k (lift ∘ some) (Fin.cons (E.var (lift none), s) rest))
        sem'
        (by
          intro β lift tup env' henv' hbound
          have hnone : env' (lift none) < G.2.val.length := henv' none
          have hb' : ∀ j : Fin (r + 1),
              ((Fin.cons (E.var (lift none), s) tup : Fin (r + 1) → E β × Fin 4) j).1.val
                (mb G) env' < G.2.val.length := by
            refine Fin.cases ?_ ?_
            · simpa [E.val] using hnone
            · intro j; simpa using hbound j
          rw [hk (lift ∘ some) (Fin.cons (E.var (lift none), s) tup) env'
            (fun a => henv' (some a)) hb']
          simp only [sem', Function.comp_apply, hnone, ↓reduceDIte]
          congr 2
          funext j
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro _; rfl)
        (fun o => o.elim i.val env) henv1
      rw [hrw]
      apply flatMap_eq_of_forall
      intro f
      simp only [sem', Option.elim, i.isLt, ↓reduceDIte]
      rfl
    rw [tupleList, flatMap_assoc_local, baseEdgeList, flatMap_assoc_local]
    apply flatMap_eq_of_forall
    intro i
    simp only [baseSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map, List.append_assoc]
    rw [hstep 0 i, hstep 1 i, hstep 2 i, hstep 3 i]
    rfl

lemma val_leftCoordE {α : Type} {q : ℕ} (G : Mat q) (idxE : E α) (slot : Fin 4)
    (env : α → ℕ) (hidx : idxE.val (mb G) env < G.2.val.length) :
    (leftCoordE q idxE slot).val (mb G) env =
      (leftBaseEquiv G.1 G.2.val.length
        ((subGame G).left (⟨idxE.val (mb G) env, hidx⟩, slot))).val := by
  set i : Fin G.2.val.length := ⟨idxE.val (mb G) env, hidx⟩
  have hn : (nE : E α).val (mb G) env = G.1 := by simp [nE, val_wordE, E.val, cntW_mb_n]
  fin_cases slot
  · simp [leftCoordE, val_wordE, E.val, cntW_mb_u G i, subGame, Subdivision.game,
      Subdivision.left, occGame, leftBaseEquiv, i]
  · simp [leftCoordE, hn, subGame, Subdivision.game, Subdivision.left, leftBaseEquiv, i]
  · simp [leftCoordE, hn, subGame, Subdivision.game, Subdivision.left, leftBaseEquiv, i]
  · simp only [leftCoordE, val_wordE, val_addE, val_mulE, E.val]
    change cntW (mb G) (3 + (q + 2) * i.val + 1) = _
    rw [cntW_mb_v G i]
    simp [subGame, Subdivision.game, Subdivision.left, occGame, leftBaseEquiv]

lemma val_rightCoordE {α : Type} {q : ℕ} (G : Mat q) (idxE : E α) (slot : Fin 4)
    (env : α → ℕ) (hidx : idxE.val (mb G) env < G.2.val.length) :
    (rightCoordE idxE slot).val (mb G) env =
      (rightBaseEquiv G.2.val.length
        ((subGame G).right (⟨idxE.val (mb G) env, hidx⟩, slot))).val := by
  set i : Fin G.2.val.length := ⟨idxE.val (mb G) env, hidx⟩
  have hm : (mE : E α).val (mb G) env = G.2.val.length := by simp [mE, val_wordE, E.val, cntW_mb_m]
  fin_cases slot <;>
    (simp [rightCoordE, hm, subGame, Subdivision.game, Subdivision.right,
      rightBaseEquiv, rightSplitEquiv, i]; try omega)

lemma val_permCoordE {α : Type} {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    (G : Mat q) (htr : trans c G) (idxE : E α) (slot : Fin 4) (lbl : Fin q)
    (env : α → ℕ) (hidx : idxE.val (mb G) env < G.2.val.length) :
    (permCoordE q idxE slot lbl).val (mb G) env =
      ((subGame G).permutation (⟨idxE.val (mb G) env, hidx⟩, slot) lbl).val := by
  set i : Fin G.2.val.length := ⟨idxE.val (mb G) env, hidx⟩
  by_cases hs3 : slot = 3
  · subst hs3
    have hsymm : G.2.val[i.val].2.2.symm = G.2.val[i.val].2.2 :=
      perm_symm_eq_self c G.2.val[i.val].2.2 (htr G.2.val[i.val] (List.getElem_mem i.isLt))
    simp only [permCoordE, ↓reduceIte, val_wordE, val_addE, val_mulE, E.val]
    change cntW (mb G) (3 + (q + 2) * i.val + (2 + lbl.val)) = _
    rw [cntW_mb_perm G i lbl]
    change (G.2.val[i.val].2.2 lbl).val = ((subGame G).permutation (i, 3) lbl).val
    simp [subGame, Subdivision.game, Subdivision.permutation, occGame, Fin.getElem_fin, hsymm]
  · simp [permCoordE, hs3, E.val, subGame, Subdivision.game, Subdivision.permutation]

lemma ofFn_eq_map_finRange {β : Type*} {N : ℕ} (f : Fin N → β) :
    List.ofFn f = (List.finRange N).map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

lemma eval_rowW {α : Type} {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    (G : Mat q) (htr : trans c G) (t : ℕ)
    (tup : Fin t → E α × Fin 4) (env : α → ℕ)
    (hbound : ∀ j : Fin t, (tup j).1.val (mb G) env < G.2.val.length) :
    (rowW q t tup).eval (mb G) env =
      let e : Fin t → Fin G.2.val.length × Fin 4 :=
        fun j => (⟨(tup j).1.val (mb G) env, hbound j⟩, (tup j).2)
      [(prodVertexEquiv G.1 G.2.val.length t (Sum.inl ((prodGame G t).left e))).val,
       (prodVertexEquiv G.1 G.2.val.length t (Sum.inr ((prodGame G t).right e))).val] ++
      List.ofFn fun a : Fin (q ^ t) => ((prodGame G t).permutation e a).val := by
  set e : Fin t → Fin G.2.val.length × Fin 4 :=
    fun j => (⟨(tup j).1.val (mb G) env, hbound j⟩, (tup j).2)
  have hnm : (nmE : E α).val (mb G) env = G.1 + G.2.val.length := by
    simp [nmE, nE, mE, val_wordE, E.val, cntW_mb_n, cntW_mb_m]
  have hmm : (mmE : E α).val (mb G) env = G.2.val.length + G.2.val.length := by
    simp [mmE, mE, val_wordE, E.val, cntW_mb_m]
  unfold rowW
  rw [eval_catListW]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_map, W.eval]
  have hsrc : (sumFinE fun j : Fin t => mulE (leftCoordE q (tup j).1 (tup j).2) (powE nmE j.val)).val
      (mb G) env = (prodVertexEquiv G.1 G.2.val.length t (Sum.inl ((prodGame G t).left e))).val := by
    rw [val_sumFinE, prodVertexEquiv_left_val]
    apply Finset.sum_congr rfl
    intro j _
    simp only [val_mulE, val_powE, hnm, val_leftCoordE G (tup j).1 (tup j).2 env (hbound j),
      prodGame, BipartiteGame.relabel, BipartiteGame.product_left, e]
  have hdst : (addE (powE nmE t)
      (sumFinE fun j : Fin t => mulE (rightCoordE (tup j).1 (tup j).2) (powE mmE j.val))).val
      (mb G) env = (prodVertexEquiv G.1 G.2.val.length t (Sum.inr ((prodGame G t).right e))).val := by
    rw [val_addE, val_powE, hnm, val_sumFinE, prodVertexEquiv_right_val]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [val_mulE, val_powE, hmm, val_rightCoordE G (tup j).1 (tup j).2 env (hbound j),
      prodGame, BipartiteGame.relabel, BipartiteGame.product_right, e]
  rw [hsrc, hdst]
  congr 1
  rw [ofFn_eq_map_finRange]
  have hflat : ∀ (l : List (Fin (q ^ t))) (f : Fin (q ^ t) → ℕ),
      (l.flatMap fun a => [f a]) = l.map f := by
    intro l f
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hflat]
  apply List.map_congr_left
  intro a _
  rw [val_sumFinE]
  have himg : ((prodGame G t).permutation e a).val =
      ∑ j : Fin t,
        ((subGame G).permutation (e j) (finFunctionFinEquiv.symm a j)).val * q ^ j.val := by
    simp [prodGame, BipartiteGame.relabel, BipartiteGame.product]
  rw [himg]
  apply Finset.sum_congr rfl
  intro j _
  simp only [val_mulE, E.val,
    val_permCoordE c G htr (tup j).1 (tup j).2 (finFunctionFinEquiv.symm a j) env (hbound j), e]

def progW (q t : ℕ) : W Empty :=
  catListW
    [W.word (addE (powE (nmE (α := Empty)) t) (powE (mmE (α := Empty)) t)),
     W.word (.const (q ^ t)),
     W.word (powE (mulE (.const 4) (mE (α := Empty))) t),
     genLoop t (fun {_} _ tup => rowW q t tup)]

lemma sum_map_const_nat {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_one_mul, Nat.add_comm]

lemma tupleList_length {α : Type*} : ∀ (r : ℕ) (xs : List α),
    (tupleList r xs).length = xs.length ^ r
  | 0, _ => by simp [tupleList]
  | r + 1, xs => by
    rw [tupleList, List.length_flatMap]
    have hmap : List.map (fun a => (List.map (fun f => Fin.cons (α := fun _ => α) a f)
          (tupleList r xs)).length) xs =
        List.map (fun _ => xs.length ^ r) xs := by
      apply List.map_congr_left
      intro a _
      rw [List.length_map, tupleList_length r xs]
    rw [hmap, sum_map_const_nat, pow_succ']

lemma baseEdgeList_length (m : ℕ) : (baseEdgeList m).length = 4 * m := by
  rw [baseEdgeList, List.length_flatMap]
  have hmap : ((List.finRange m).map fun i => (baseSlots m i).length) =
      (List.finRange m).map (fun _ => 4) := rfl
  rw [hmap, sum_map_const_nat, List.length_finRange, Nat.mul_comm]

lemma eval_progW {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    (z : {G : Mat q // trans c G}) (t : ℕ) :
    ugWords ((progW q t).eval (mb z.val) Empty.elim) =
      Instance.bits (buildInstance z.val t) := by
  set G := z.val
  rw [Instance.bits, flatMap_unary_eq_ugWords]
  congr 1
  unfold progW
  rw [eval_catListW]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, W.eval,
    val_addE, val_powE, val_mulE, E.val]
  have hnm : (nmE : E Empty).val (mb G) Empty.elim = G.1 + G.2.val.length := by
    simp [nmE, nE, mE, val_wordE, E.val, cntW_mb_n, cntW_mb_m]
  have hmm : (mmE : E Empty).val (mb G) Empty.elim = G.2.val.length + G.2.val.length := by
    simp [mmE, mE, val_wordE, E.val, cntW_mb_m]
  have hm : (mE : E Empty).val (mb G) Empty.elim = G.2.val.length := by
    simp [mE, val_wordE, E.val, cntW_mb_m]
  rw [hnm, hmm, hm]
  have hloop := eval_genLoop G t (fun {_} _ tup => rowW q t tup)
    (fun _ e =>
      [(prodVertexEquiv G.1 G.2.val.length t (Sum.inl ((prodGame G t).left e))).val,
       (prodVertexEquiv G.1 G.2.val.length t (Sum.inr ((prodGame G t).right e))).val] ++
      List.ofFn fun a : Fin (q ^ t) => ((prodGame G t).permutation e a).val)
    (fun _ tup env _ hbound => eval_rowW c G z.property t tup env hbound)
    Empty.elim (fun a => nomatch a)
  rw [hloop]
  unfold buildInstance renderOMA
  dsimp only
  have hlen : ((tupleList t (baseEdgeList G.2.val.length)).map fun e =>
      (prodVertexEquiv G.1 G.2.val.length t (Sum.inl ((prodGame G t).left e)),
       prodVertexEquiv G.1 G.2.val.length t (Sum.inr ((prodGame G t).right e)),
       (prodGame G t).permutation e)).length = (4 * G.2.val.length) ^ t := by
    rw [List.length_map, tupleList_length, baseEdgeList_length]
  rw [hlen, List.flatMap_map]
  rfl

lemma amplify_proof : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro ε δ hε _ hδ _
  obtain ⟨t, ht, hrate⟩ := OAI.UniqueGamesTheorem.Repetition.exists_final_repetition_count hε
  obtain ⟨δ₀, hδ₀, hδbound⟩ := exists_rat_btwn hδ
  have hδq : (0 : ℚ) < δ₀ := by exact_mod_cast hδ₀
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  let d : ℚ := δ₀ / t
  have hd : 0 < d := div_pos hδq htq
  have hbud : (t : ℝ) * ((d : ℝ) / 4) ≤ δ := by
    have htr : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
    have hd_eq : (t : ℝ) * ((d : ℝ) / 4) = (δ₀ : ℝ) / 4 := by
      dsimp [d]
      push_cast
      field_simp [htr]
    linarith
  refine ⟨d, hd, fun q s hq _ c => ?_⟩
  let g : {G : Mat q // trans c G} → Instance (q ^ t) := fun z => buildInstance z.val t
  let M := ofW (progW q t) (fun z : {G : Mat q // trans c G} => mb z.val) Instance.bits g
    (fun z => eval_progW c z t)
  have hfin : FiniteStacks M.tm :=
    ofW_finite (progW q t) (fun z : {G : Mat q // trans c G} => mb z.val) Instance.bits g
      (fun z => eval_progW c z t)
  have hcomp : PolyTime (fun z : {G : Mat q // trans c G} => mb z.val) Instance.bits g :=
    ⟨M, hfin⟩
  refine ⟨q ^ t, g, hcomp, fun z => ⟨fun hyes => ?_, fun hno a => ?_⟩⟩
  · have : Nonempty (Fin (q ^ t)) := ⟨⟨0, pow_pos (by omega) t⟩⟩
    exact renderOMA_exists_fraction_ge
      (prodGame z.val t)
      (prodVertexEquiv z.val.1 z.val.2.val.length t)
      (tupleList t (baseEdgeList z.val.2.val.length))
      (tupleList_ne_nil t (baseEdgeList_ne_nil (List.length_pos_of_ne_nil z.val.2.property)))
      (tupleList_nodup t (baseEdgeList_nodup z.val.2.val.length))
      (tupleList_mem t baseEdgeList_mem)
      (prodGame_completeness hq z.val t hbud hyes)
  · exact (renderOMA_fraction_le
      (prodGame z.val t)
      (prodVertexEquiv z.val.1 z.val.2.val.length t)
      (tupleList t (baseEdgeList z.val.2.val.length))
      (tupleList_ne_nil t (baseEdgeList_ne_nil (List.length_pos_of_ne_nil z.val.2.property)))
      (tupleList_nodup t (baseEdgeList_nodup z.val.2.val.length))
      (tupleList_mem t baseEdgeList_mem)
      a).trans (prodGame_soundness hq z.val t hrate hno)

end AmplifyBridge

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 :=
  AmplifyBridge.amplify_proof
end
